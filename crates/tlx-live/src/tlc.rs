//! TLC-compatible liveness checking for behavior graphs whose nodes are
//! classes of states (fingerprints under VIEW or SYMMETRY) rather than
//! states.
//!
//! When several states share a fingerprint, TLC's verdict depends on which
//! of them it evaluates each predicate on. This module reproduces TLC's
//! algorithm (tlc2.tool.liveness: `Liveness.processLiveness`,
//! `TBPar`/`TBGraph`, `LiveCheck.TableauLiveChecker`/`LiveChecker`,
//! `LiveWorker.checkComponent`):
//!
//! - the negated property is put in disjunctive normal form; in each
//!   disjunct, the conjuncts `[]<>A` / `<>[]A` (A without temporal
//!   operators) become conditions on cycles ("possible error models"), the
//!   rest the tableau formula, translated into a particle tableau;
//! - the product of the behavior graph and the tableau is built in TLC's
//!   order: graph nodes are expanded in BFS order, from the state the
//!   search expanded (the first one found); a tableau node is consistent
//!   with a step if its state predicates hold on the *successor state* of
//!   the step; a product node created for an already expanded graph node is
//!   expanded at once from that successor state (not from the first one
//!   found); only the first edge between two product nodes is kept;
//! - cycle conditions and fairness are evaluated on the state that
//!   expanded a product node and on the steps from it.
//!
//! Without VIEW or SYMMETRY (one state per graph node) this coincides with
//! `crate::check` on the state graph.

use std::borrow::Cow;
use std::sync::Arc;

use crate::tableau::{AState, Automaton};
use crate::{Bits, Fairness, Ltl};

/// A successor of a concrete state.
#[derive(Clone, Debug)]
pub struct Succ {
    /// The graph node (fingerprint class) of the successor.
    pub node: u32,
    /// The caller's index of this successor of the expanded state (what
    /// [`Expand::expand`] and [`Conc::Succ`] refer to it by).
    pub idx: u32,
    /// State-atom bits of the successor state.
    pub bits: Bits,
    /// Action-atom bits of the step.
    pub step: Bits,
    /// The caller's label of the step (e.g. its action).
    pub label: u32,
}

/// A concrete state with its successors (the stuttering step first, as TLC).
#[derive(Clone, Debug, Default)]
pub struct Expansion {
    /// The expanded state (an id of the caller's).
    pub conc: u32,
    /// State-atom bits of the state.
    pub bits: Bits,
    pub succ: Vec<Succ>,
}

/// One call of TLC's `LiveCheck.addInitState` / `addNextState`, in order.
#[derive(Clone, Debug)]
pub enum Event {
    /// An initial state (`bits`: its state-atom bits).
    Init { node: u32, conc: u32, bits: Bits },
    /// The search expanded a state of graph node `node` (which is then done).
    Next { node: u32, exp: Expansion },
}

/// Expansion of concrete states on demand (from the spec, not the graph).
/// The product asks for successors of the states of the event it is
/// processing (and of the states it expanded on demand since), so a caller
/// streaming the events only needs to keep those states.
pub trait Expand {
    type Error;

    /// The expansion of successor `idx` of the expanded state `from`; the
    /// caller gives it an id of its own (`Expansion::conc`).
    fn expand(&mut self, from: u32, idx: u32) -> Result<Expansion, Self::Error>;
}

/// A concrete state of a counterexample, as the caller can rebuild it: one
/// of its states, or a successor of one.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Conc {
    State(u32),
    Succ { from: u32, idx: u32 },
}

/// A position of a counterexample.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct CStep {
    /// The graph node and the concrete state at this position.
    pub node: u32,
    pub conc: Conc,
    /// The label of the step leaving this position.
    pub label: u32,
}

/// A counterexample: `prefix` then `cycle` forever (the step leaving the
/// last cycle position goes back to the product node of `cycle[0]`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CLasso {
    pub prefix: Vec<CStep>,
    pub cycle: Vec<CStep>,
}

/// Check `prop` under `fairness` TLC's way on the behavior graph given by
/// `events`; `Ok(Err(lasso))` if it is violated.
pub fn check_concrete<X: Expand + ?Sized>(
    events: &[Event],
    ex: &mut X,
    prop: &Ltl,
    fairness: &[Fairness],
) -> Result<Result<(), CLasso>, X::Error> {
    let mut c = ConcreteChecker::new(std::slice::from_ref(prop), fairness);
    for ev in events {
        c.event(ev, ex);
    }
    Ok(match c.finish()? {
        Some((_, l)) => Err(l),
        None => Ok(()),
    })
}

/// TLC's checking of several properties on a behavior graph given event by
/// event (as TLC's search calls `LiveCheck`): the products of every
/// property's tableaux are built while the events stream in, so the caller
/// does not have to keep the states of the graph.
pub struct ConcreteChecker<E = String> {
    /// In order: properties, then the solutions of each.
    slots: Vec<Slot<E>>,
    pats: Pats,
}

struct Slot<E> {
    prop: usize,
    pems: Vec<Pem>,
    p: TProduct,
    /// An expansion failed while building the product.
    err: Option<E>,
}

impl<E> ConcreteChecker<E> {
    pub fn new(props: &[Ltl], fairness: &[Fairness]) -> ConcreteChecker<E> {
        let mut slots = Vec::new();
        for (prop, f) in props.iter().enumerate() {
            for sol in solutions(f, fairness) {
                let (aut, sinks) = automaton(&sol);
                let mut p = TProduct::new(Arc::new(aut), sol.tf.is_some());
                if sol.pems.iter().any(Pem::is_empty) {
                    p.sinks = sinks;
                }
                slots.push(Slot { prop, p, pems: sol.pems, err: None });
            }
        }
        ConcreteChecker { slots, pats: Pats::new() }
    }

    /// Number of per-`OrderOfSolution` slots in this checker (aligned 1-to-1
    /// with [`schedule_solution_checks`]).
    pub fn slot_count(&self) -> usize {
        self.slots.len()
    }

    /// The next event of the search across all slots (used by `check_concrete`
    /// under VIEW / SYMMETRY, where the product stays complete).
    pub fn event<X: Expand<Error = E> + ?Sized>(&mut self, ev: &Event, ex: &mut X) {
        for s in &mut self.slots {
            if s.err.is_none() {
                if let Err(e) = s.p.event(ev, ex, &mut self.pats, false) {
                    s.err = Some(e);
                }
            }
        }
    }

    /// Feed `ev` (`Event::Init`) to a single `OrderOfSolution` slot.
    pub fn init_slot<X: Expand<Error = E> + ?Sized>(&mut self, slot: usize, ev: &Event, ex: &mut X) -> Result<(), E> {
        debug_assert!(matches!(ev, Event::Init { .. }), "init_slot requires Event::Init");
        let s = &mut self.slots[slot];
        if s.err.is_none() {
            s.p.event(ev, ex, &mut self.pats, true)?;
        }
        Ok(())
    }

    /// Feed `ev` (`Event::Next`) to a single `OrderOfSolution` slot, propagating
    /// any on-demand expansion error directly and returning
    /// `Ok(Some((prop, lasso)))` immediately when this slot reaches an
    /// accepting sink with an empty PEM.
    pub fn next_slot<X: Expand<Error = E> + ?Sized>(&mut self, slot: usize, ev: &Event, ex: &mut X) -> Result<Option<(usize, CLasso)>, E> {
        debug_assert!(matches!(ev, Event::Next { .. }), "next_slot requires Event::Next");
        let s = &mut self.slots[slot];
        if s.err.is_none() {
            s.p.event(ev, ex, &mut self.pats, true)?;
        }
        if s.p.fire.is_some() {
            return Ok(Some((s.prop, s.p.fire_lasso())));
        }
        Ok(None)
    }

    /// After an event: the violation TLC reports at once, during its search,
    /// if this event completed one (the first property in order, with its
    /// counterexample: a path to a state that may stutter forever).
    ///
    /// TLC (`LiveCheck.TableauLiveChecker.addNextState`) reports a
    /// "safety-like" violation when, expanding a new product node of a state
    /// it has already expanded (the recursion of `addNextState`), the
    /// stuttering step leads to an accepting sink of the tableau (an empty
    /// particle, its only successor itself) and some error model of the
    /// solution has no condition on cycles: whatever follows, the behavior
    /// violates the property. It stops the search there. Product nodes
    /// reaching such a sink otherwise are found by the liveness check after
    /// the search.
    pub fn fired(&mut self) -> Option<(usize, CLasso)> {
        let s = self.slots.iter_mut().find(|s| s.p.fire.is_some())?;
        Some((s.prop, s.p.fire_lasso()))
    }

    /// The number of product nodes and edges built so far.
    pub fn size(&self) -> (usize, usize) {
        let (mut n, mut e) = (0, 0);
        for s in &self.slots {
            let (n1, e1) = s.p.size();
            n += n1;
            e += e1;
        }
        (n, e)
    }

    /// After the last event: the first property violated (in the order of
    /// `props`) with a counterexample, or the first expansion error, checking
    /// the properties in order as TLC (a violation of an earlier property
    /// wins over an error building the product of a later one).
    pub fn finish(self) -> Result<Option<(usize, CLasso)>, E> {
        let pats = self.pats;
        for mut s in self.slots {
            if let Some(e) = s.err {
                return Err(e);
            }
            s.p.finish();
            for pem in &s.pems {
                if let Some(l) = s.p.search(pem, &pats) {
                    return Ok(Some((s.prop, l)));
                }
            }
        }
        Ok(None)
    }
}

/// A state of a simulated behavior.
#[derive(Clone, Debug)]
pub struct TraceState {
    /// Graph node (fingerprint class) and concrete state.
    pub node: u32,
    pub conc: u32,
    /// State-atom bits of the state.
    pub bits: Bits,
    /// Action-atom bits of its stuttering step and of the step into it
    /// (from the previous state).
    pub stutter: Bits,
    pub step: Bits,
    /// The label of the step into it.
    pub label: u32,
}

/// The label of stuttering steps in counterexamples of [`check_trace`].
pub const STUTTER: u32 = u32::MAX;

/// Check `prop` under `fairness` TLC's way on one simulated behavior (TLC's
/// simulator: `LiveCheck1.checkTrace`); `Some(lasso)` if it is violated.
pub fn check_trace(trace: &[TraceState], prop: &Ltl, fairness: &[Fairness]) -> Option<CLasso> {
    if trace.is_empty() {
        return None;
    }
    for sol in solutions(prop, fairness) {
        let mut pats = Pats::new();
        let mut p = TProduct::new(Arc::new(automaton(&sol).0), sol.tf.is_some());
        p.build_trace(trace, &mut pats);
        p.finish();
        for pem in &sol.pems {
            if let Some(l) = p.search(pem, &pats) {
                return Some(l);
            }
        }
    }
    None
}

/// The automaton of a solution, and which of its states are TLC's accepting
/// sinks (`TBGraphNode.isAccepting`: an empty particle whose only successor
/// is itself; none without a tableau).
fn automaton(sol: &Solution) -> (Automaton, Vec<bool>) {
    match &sol.tf {
        Some(tf) => particle_tableau(tf),
        None => (
            Automaton {
                states: vec![AState { state_lits: Vec::new(), action_lits: Vec::new(), succ: vec![0], acc: Vec::new() }],
                init: vec![0],
                num_acc: 0,
            },
            vec![false],
        ),
    }
}

/// Whether TLC may report a violation of `prop` under `fairness` during its
/// search, before checking liveness (`LiveCheck.TableauLiveChecker`'s
/// "safety-like" violations): some disjunct of the negated property has no
/// condition on cycles and its tableau has an accepting sink. See
/// [`ConcreteChecker::fired`].
pub fn reports_early(prop: &Ltl, fairness: &[Fairness]) -> bool {
    fairness.is_empty() && has_pem_free_accepting_sink(prop)
}

mod check_trie;
mod formula;
mod par_set;
mod product;
mod schedule;
mod tableau;

pub use check_trie::{AtomMemo, LiveLimitError, StateCheckTrie};
pub use formula::{check_size, referenced_atoms, schedule_checks, tableau_initial_checks, CheckExpr, LiveChecks};
use formula::{has_pem_free_accepting_sink, solutions, Pem, Solution};
use product::{Pats, TProduct};
pub use schedule::{schedule_solution_checks, SolutionChecks, SolutionSchedule};
use tableau::particle_tableau;

#[cfg(test)]
mod tests {
    use super::formula::F;
    use super::*;

    fn st(i: u32) -> Ltl {
        Ltl::State(i)
    }

    #[test]
    fn decomposition() {
        // ¬[]<>p = <>[]¬p: one error model, no tableau.
        let s = solutions(&Ltl::Always(Box::new(Ltl::Eventually(Box::new(st(0))))), &[]);
        assert_eq!(s.len(), 1);
        assert!(s[0].tf.is_none());
        assert_eq!(s[0].pems[0].ea.len(), 1);
        // ¬<>p = []¬p: a tableau.
        let s = solutions(&Ltl::Eventually(Box::new(st(0))), &[]);
        assert!(s[0].tf.is_some() && s[0].pems.len() == 1);
        // ¬(<>[]p \/ <>[]q) = []<>¬p /\ []<>¬q.
        let s = solutions(
            &Ltl::Or(vec![
                Ltl::Eventually(Box::new(Ltl::Always(Box::new(st(0))))),
                Ltl::Eventually(Box::new(Ltl::Always(Box::new(st(1))))),
            ]),
            &[],
        );
        assert_eq!(s[0].pems[0].ae_state.len(), 2);
    }

    #[test]
    fn tableau_of_always() {
        // []¬p: one particle {[]¬p, ¬p, ()[]¬p} looping to itself.
        let (a, sinks) = particle_tableau(&F::All(Box::new(F::Lit { action: false, atom: 0, pos: false })));
        assert_eq!(a.states.len(), 1);
        assert_eq!(a.states[0].state_lits, vec![(0, false)]);
        assert_eq!(a.states[0].succ, vec![0]);
        // (Not empty: no accepting sink.)
        assert_eq!(sinks, vec![false]);
    }

    #[test]
    fn early_reports() {
        let al = |f: Ltl| Ltl::Always(Box::new(f));
        let ev = |f: Ltl| Ltl::Eventually(Box::new(f));
        let imp = |a: Ltl, b: Ltl| Ltl::Or(vec![Ltl::Not(Box::new(a)), b]);
        // [](p => []q): its negation <>(p /\ <>~q) is satisfied by a finite
        // prefix.
        let safety = al(imp(st(0), al(st(1))));
        assert!(reports_early(&safety, &[]));
        // Fairness adds cycle conditions to every disjunct.
        assert!(!reports_early(&safety, &[Fairness { strong: false, enabled: 2, taken: 0 }]));
        // <>p, []<>p, p ~> q: violated by infinite behaviors only.
        assert!(!reports_early(&ev(st(0)), &[]));
        assert!(!reports_early(&al(ev(st(0))), &[]));
        assert!(!reports_early(&al(imp(st(0), ev(st(1)))), &[]));
    }

    #[test]
    fn fast_metadata_agrees_with_solutions_on_small_formulas() {
        let base = [Ltl::True, Ltl::False, st(0), st(1), Ltl::Action(0)];
        let mut layer = base.to_vec();
        let mut all = base.to_vec();
        // Miri checks the one-layer corpus across all three fairness modes;
        // the two-layer 26,145-decomposition corpus runs natively.
        for _ in 0..if cfg!(miri) { 1 } else { 2 } {
            let mut next = Vec::new();
            for a in &layer {
                next.push(Ltl::Not(Box::new(a.clone())));
                next.push(Ltl::Always(Box::new(a.clone())));
                next.push(Ltl::Eventually(Box::new(a.clone())));
            }
            for a in &layer {
                for b in &layer {
                    next.push(Ltl::And(vec![a.clone(), b.clone()]));
                    next.push(Ltl::Or(vec![a.clone(), b.clone()]));
                }
            }
            all.extend(next.iter().cloned());
            layer = next;
        }
        let fair_cases: [&[Fairness]; 3] =
            [&[], &[Fairness { strong: false, enabled: 1, taken: 0 }], &[Fairness { strong: true, enabled: 1, taken: 0 }]];
        let want_for = |sols: &[Solution], fair: &[Fairness]| {
            let mut want_check_state: Vec<CheckExpr> = Vec::new();
            let mut want_check_action: Vec<CheckExpr> = Vec::new();
            let push_expr = |dst: &mut Vec<CheckExpr>, expr: CheckExpr| {
                if !matches!(expr, CheckExpr::Bool(_)) && !dst.contains(&expr) {
                    dst.push(expr);
                }
            };
            for f in fair {
                if f.strong {
                    push_expr(&mut want_check_state, CheckExpr::Not(Box::new(CheckExpr::State(f.enabled))));
                    push_expr(&mut want_check_action, CheckExpr::Action(f.taken));
                } else {
                    push_expr(
                        &mut want_check_action,
                        CheckExpr::Or(vec![CheckExpr::Not(Box::new(CheckExpr::State(f.enabled))), CheckExpr::Action(f.taken)]),
                    );
                }
            }
            let mut want_particles: Vec<Vec<(u32, bool)>> = Vec::new();
            let mut want_init: Vec<Vec<(u32, bool)>> = Vec::new();
            let mut ref_states: Vec<u32> = Vec::new();
            let mut ref_actions: Vec<u32> = Vec::new();
            for sol in sols {
                for pem in &sol.pems {
                    for e in &pem.ae_state {
                        push_expr(&mut want_check_state, CheckExpr::from_f(e));
                    }
                    for e in &pem.ae_action {
                        push_expr(&mut want_check_action, CheckExpr::from_f(e));
                    }
                    for e in &pem.ea {
                        let expr = CheckExpr::from_f(e);
                        let mut acts = Vec::new();
                        expr.collect_atoms(&mut Vec::new(), &mut acts);
                        if acts.is_empty() {
                            push_expr(&mut want_check_state, expr);
                        } else {
                            push_expr(&mut want_check_action, expr);
                        }
                    }
                }
                if let Some(tf) = &sol.tf {
                    let (aut, _) = particle_tableau(tf);
                    for (idx, st) in aut.states.iter().enumerate() {
                        let mut saw_false = false;
                        let mut p = Vec::new();
                        for &(atom, pos) in &st.state_lits {
                            if atom == u32::MAX {
                                saw_false = true;
                                break;
                            }
                            p.push((atom, pos));
                            ref_states.push(atom);
                        }
                        if !p.is_empty() && !want_particles.contains(&p) {
                            want_particles.push(p.clone());
                        }
                        if aut.init.contains(&(idx as u32)) && !p.is_empty() {
                            want_init.push(p.clone());
                        }
                        if !saw_false && !st.action_lits.is_empty() {
                            push_expr(&mut want_check_action, CheckExpr::from_particle_lits(&p, &st.action_lits));
                        }
                    }
                }
            }
            for e in &want_check_state {
                e.collect_atoms(&mut ref_states, &mut ref_actions);
            }
            for e in &want_check_action {
                e.collect_atoms(&mut ref_states, &mut ref_actions);
            }
            ref_states.sort_unstable();
            ref_states.dedup();
            ref_actions.sort_unstable();
            ref_actions.dedup();
            (want_check_state, want_check_action, want_particles, want_init, (ref_states, ref_actions))
        };
        // Exhaustively verify that `got` (`tableau` + `check_state` + `check_action`)
        // and the reference `solutions` + `particle_tableau` evaluate the exact
        // same state and action atoms and produce the exact same error/bitmask
        // outcome under per-state + per-step memoization across all
        // 3^(n_states + n_actions) (false / true / error) assignments.
        fn assert_schedule_equiv(
            got: &LiveChecks,
            want_state: &[CheckExpr],
            want_action: &[CheckExpr],
            want_particles: &[Vec<(u32, bool)>],
            n_states: usize,
            n_actions: usize,
            ctx: &str,
        ) {
            if got.check_state == want_state && got.check_action == want_action {
                return;
            }
            let n_total = n_states + n_actions;
            let total = 3usize.pow(n_total as u32);
            let eval_state_only = |list: &[CheckExpr], outcome: &[u8]| -> Result<(u32, u32), ()> {
                let (mut sk, mut sv) = (0u32, 0u32);
                for expr in list {
                    expr.eval(
                        &mut |a| {
                            let bit = 1u32 << a;
                            if sk & bit != 0 {
                                return Ok(sv & bit != 0);
                            }
                            match outcome[a as usize] {
                                0 => {
                                    sk |= bit;
                                    Ok(false)
                                }
                                1 => {
                                    sk |= bit;
                                    sv |= bit;
                                    Ok(true)
                                }
                                _ => Err(()),
                            }
                        },
                        &mut |_| unreachable!("action atom in check_state"),
                    )?;
                }
                Ok((sk, sv))
            };
            let eval_all = |use_got: bool, outcome: &[u8]| -> Result<(u32, u32, u32, u32), ()> {
                let (mut sk, mut sv, mut ak, mut av) = (0u32, 0u32, 0u32, 0u32);
                let mut eval_s = |a: u32| -> Result<bool, ()> {
                    let bit = 1u32 << a;
                    if sk & bit != 0 {
                        return Ok(sv & bit != 0);
                    }
                    match outcome[a as usize] {
                        0 => {
                            sk |= bit;
                            Ok(false)
                        }
                        1 => {
                            sk |= bit;
                            sv |= bit;
                            Ok(true)
                        }
                        _ => Err(()),
                    }
                };
                let mut eval_a = |a: u32| -> Result<bool, ()> {
                    let bit = 1u32 << a;
                    if ak & bit != 0 {
                        return Ok(av & bit != 0);
                    }
                    match outcome[n_states + a as usize] {
                        0 => {
                            ak |= bit;
                            Ok(false)
                        }
                        1 => {
                            ak |= bit;
                            av |= bit;
                            Ok(true)
                        }
                        _ => Err(()),
                    }
                };
                if use_got {
                    got.tableau.eval(|a, pos| Ok(eval_s(a)? == pos))?;
                    for expr in &got.check_state {
                        expr.eval(&mut eval_s, &mut eval_a)?;
                    }
                    for expr in &got.check_action {
                        expr.eval(&mut eval_s, &mut eval_a)?;
                    }
                } else {
                    for p in want_particles {
                        for &(a, pos) in p {
                            if eval_s(a)? != pos {
                                break;
                            }
                        }
                    }
                    for expr in want_state {
                        expr.eval(&mut eval_s, &mut eval_a)?;
                    }
                    for expr in want_action {
                        expr.eval(&mut eval_s, &mut eval_a)?;
                    }
                }
                Ok((sk, sv, ak, av))
            };
            for mut code in 0..total {
                let mut outcome = [0u8; 6]; // 0 = false, 1 = true, 2 = error
                for slot in outcome.iter_mut().take(n_total) {
                    *slot = (code % 3) as u8;
                    code /= 3;
                }
                assert_eq!(
                    eval_state_only(&got.check_state, &outcome),
                    eval_state_only(want_state, &outcome),
                    "{ctx} check_state failed on assignment {:?} (got={:?}, want={want_state:?})",
                    &outcome[..n_states],
                    got.check_state
                );
                assert_eq!(
                    eval_all(true, &outcome),
                    eval_all(false, &outcome),
                    "{ctx} combined schedule failed on assignment {:?} (got={:?}, want_action={want_action:?})",
                    &outcome[..n_total],
                    got.check_action
                );
            }
        }
        // Exhaustively verify that `trie` evaluates the exact same atoms and
        // produces the exact same error/bitmask outcome as evaluating every
        // reference `TBGraph` particle left-to-right under per-state memoization
        // across all 3^n (false / true / error) assignments to atoms 0..n.
        fn assert_trie_equiv(trie: &StateCheckTrie, particles: &[Vec<(u32, bool)>], n_atoms: usize, ctx: &str) {
            let total = 3usize.pow(n_atoms as u32);
            for mut code in 0..total {
                let mut outcome = [0u8; 5]; // 0 = false, 1 = true, 2 = error
                for slot in outcome.iter_mut().take(n_atoms) {
                    *slot = (code % 3) as u8;
                    code /= 3;
                }
                let eval_ref = || -> Result<(u32, u32), ()> {
                    let mut known = 0u32;
                    let mut val = 0u32;
                    for p in particles {
                        for &(atom, pos) in p {
                            let bit = 1u32 << atom;
                            let b = if known & bit != 0 {
                                val & bit != 0
                            } else {
                                match outcome[atom as usize] {
                                    0 => {
                                        known |= bit;
                                        false
                                    }
                                    1 => {
                                        known |= bit;
                                        val |= bit;
                                        true
                                    }
                                    _ => return Err(()),
                                }
                            };
                            if b != pos {
                                break;
                            }
                        }
                    }
                    Ok((known, val))
                };
                let eval_got = || -> Result<(u32, u32), ()> {
                    let mut known = 0u32;
                    let mut val = 0u32;
                    trie.eval(|atom, pos| -> Result<bool, ()> {
                        let bit = 1u32 << atom;
                        let b = if known & bit != 0 {
                            val & bit != 0
                        } else {
                            match outcome[atom as usize] {
                                0 => {
                                    known |= bit;
                                    false
                                }
                                1 => {
                                    known |= bit;
                                    val |= bit;
                                    true
                                }
                                _ => return Err(()),
                            }
                        };
                        Ok(b == pos)
                    })?;
                    Ok((known, val))
                };
                assert_eq!(eval_got(), eval_ref(), "{ctx} failed on assignment {:?}", &outcome[..n_atoms]);
            }
        }
        for f in &all {
            for fair in fair_cases {
                let sols = solutions(f, fair);
                let action_free_tfs = sols.iter().all(|s| s.tf.as_ref().is_none_or(|tf| !tf.contains_action()));
                match check_size(f, fair) {
                    Ok(()) => assert!(action_free_tfs, "check_size accepted non-PEM action formula {f:?} under {fair:?}"),
                    Err(err) => {
                        assert!(!action_free_tfs, "check_size rejected valid formula {f:?} under {fair:?}: {err}");
                        assert!(err.contains("<>[]A or []<>A"), "unexpected check_size error: {err}");
                    }
                }
                let (want_check_state, want_check_action, want_particles, want_init, want_ref) = want_for(&sols, fair);
                let got = schedule_checks([f], fair).unwrap();
                assert_schedule_equiv(
                    &got,
                    &want_check_state,
                    &want_check_action,
                    &want_particles,
                    2,
                    1,
                    &format!("schedule_checks of {f:?} under {fair:?}"),
                );
                assert_trie_equiv(&got.tableau, &want_particles, 2, &format!("schedule_checks.tableau of {f:?} under {fair:?}"));
                let got_init = tableau_initial_checks([f], fair).unwrap();
                assert_trie_equiv(&got_init, &want_init, 2, &format!("tableau_initial_checks of {f:?} under {fair:?}"));
                assert_eq!((got.referenced_states, got.referenced_actions), want_ref, "schedule_checks.referenced of {f:?} under {fair:?}");
                assert_eq!(referenced_atoms([f], fair).unwrap(), want_ref, "referenced_atoms of {f:?} under {fair:?}");

                let want_early =
                    sols.iter().any(|sol| sol.tf.is_some() && sol.pems.iter().any(Pem::is_empty) && automaton(sol).1.iter().any(|&b| b));
                assert_eq!(reports_early(f, fair), want_early, "reports_early of {f:?} under {fair:?}");

                let got_sched = schedule_solution_checks([f], fair).unwrap();
                assert_eq!(got_sched.solutions.len(), sols.len(), "schedule_solution_checks count of {f:?} under {fair:?}");
                for (si, (gs, sol)) in got_sched.solutions.iter().zip(&sols).enumerate() {
                    let (ws, wa, wp, wi, _) = want_for(std::slice::from_ref(sol), fair);
                    let as_live = LiveChecks {
                        check_state: got_sched.fair_state.iter().chain(&gs.check_state).cloned().collect(),
                        check_action: got_sched.fair_action.iter().chain(&gs.check_action).cloned().collect(),
                        tableau: gs.tableau.clone(),
                        referenced_states: Vec::new(),
                        referenced_actions: Vec::new(),
                    };
                    assert_schedule_equiv(&as_live, &ws, &wa, &wp, 2, 1, &format!("solution {si} of {f:?} under {fair:?}"));
                    assert_trie_equiv(&gs.tableau, &wp, 2, &format!("solution {si} tableau of {f:?} under {fair:?}"));
                    assert_trie_equiv(&gs.init_tableau, &wi, 2, &format!("solution {si} init_tableau of {f:?} under {fair:?}"));
                }
            }
        }
        // Negated `(<>p0 \/ <>p1) /\ (<>p2 \/ <>p3)` distributes in TLC solution
        // order: rows `(0, 2)`, `(0, 3)`, `(1, 2)`, `(1, 3)` produce first-occurrence
        // atom order `[0, 2, 3, 1]` across their tableau checks.
        let cross = Ltl::Or(vec![
            Ltl::And(vec![Ltl::Always(Box::new(Ltl::Not(Box::new(st(0))))), Ltl::Always(Box::new(Ltl::Not(Box::new(st(1)))))]),
            Ltl::And(vec![Ltl::Always(Box::new(Ltl::Not(Box::new(st(2))))), Ltl::Always(Box::new(Ltl::Not(Box::new(st(3)))))]),
        ]);
        let mut cross_atoms = Vec::new();
        schedule_checks([&cross], &[])
            .unwrap()
            .tableau
            .eval(|a, _| -> Result<bool, ()> {
                if !cross_atoms.contains(&a) {
                    cross_atoms.push(a);
                }
                Ok(true)
            })
            .unwrap();
        assert_eq!(cross_atoms, vec![0, 2, 3, 1]);

        // Deeper mixed PEM + non-PEM `[]<>[]` cases: stripping a PEM sibling
        // from a conjunction (`([]<>[]p0 /\ <>[]p1) \/ <>p2` and
        // `(<>[]p2 /\ []<>[]p0) \/ p1`) must not re-run `[]<>` disjunction
        // merging and push `p0` past `p2` / `p1`.
        let al = |x: Ltl| Ltl::Always(Box::new(x));
        let ev = |x: Ltl| Ltl::Eventually(Box::new(x));
        let nt = |x: Ltl| Ltl::Not(Box::new(x));
        let mixed_cases = [
            // Negation: `([]<>[]~p0 /\ <>[]~p1) \/ <>~p2` -> tableau atoms `[0, 2]`, PEM `[1]`.
            Ltl::And(vec![Ltl::Or(vec![ev(al(ev(st(0)))), al(ev(st(1)))]), al(st(2))]),
            // Negation: `(<>[]~p2 /\ []<>[]~p0) \/ ~p1` -> tableau atoms `[0, 1]`, PEM `[2]`.
            Ltl::And(vec![Ltl::Or(vec![al(ev(st(2))), ev(al(ev(st(0))))]), st(1)]),
            // Negation: `[]<>[]~p0 \/ (p1 /\ <>[]~p2) \/ []<>[]~p3` -> tableau `[1, 0, 3]`, PEM `[2]`.
            Ltl::And(vec![ev(al(ev(st(0)))), Ltl::Or(vec![nt(st(1)), al(ev(st(2)))]), ev(al(ev(st(3))))]),
            // Negation: `([]<>TRUE \/ []<>[]TRUE) /\ p0`. Merged `[]<>(TRUE \/ []TRUE)`
            // stays in the tableau (not re-simplified to `[]<>TRUE`), so no accepting sink.
            Ltl::Or(vec![Ltl::And(vec![ev(al(Ltl::False)), ev(al(ev(Ltl::False)))]), nt(st(0))]),
            // Negation: `<>([](p0 \/ []p1) /\ []<>p2 /\ []<>p3)` — mixed non-independent
            // disjunction with entailed `[]<>` obligations must preserve `p0`/`p1` guards
            // before `p2`/`p3` across all static `TBGraph` nodes.
            nt(ev(Ltl::And(vec![al(Ltl::Or(vec![st(0), al(st(1))])), al(ev(st(2))), al(ev(st(3)))]))),
            // Negation: `<>([](p0 \/ []p1) /\ []<>p2 /\ []<>~p2)` — complementary `[]<>`
            // bodies prevent `all_consistent` factoring and must match full `TBGraph`.
            nt(ev(Ltl::And(vec![al(Ltl::Or(vec![st(0), al(st(1))])), al(ev(st(2))), al(ev(nt(st(2))))]))),
            // Negation: `<>([](p0 \/ []p1) /\ <>p2 /\ <>p3)` — unentailed `<>` obligations
            // with non-independent `Or` must match full `TBGraph`.
            nt(ev(Ltl::And(vec![al(Ltl::Or(vec![st(0), al(st(1))])), ev(st(2)), ev(st(3))]))),
            // Negation: `(<>p2 /\ (p0 \/ p1) /\ <>p3) \/ ((p0 \/ p1) /\ <>p2 /\ <>p3)` —
            // factored `ps2` must cover concrete `ps1` in `merge_factored` / `seen_pars`.
            nt(Ltl::Or(vec![
                Ltl::And(vec![ev(st(2)), Ltl::Or(vec![st(0), st(1)]), ev(st(3))]),
                Ltl::And(vec![Ltl::Or(vec![st(0), st(1)]), ev(st(2)), ev(st(3))]),
            ])),
            // Negation: `p0 /\ (p1 \/ <>p2) /\ (p3 \/ <>p2)` -> disjoint step-0 vs
            // step->=1 pure-alpha prefix (`b_0 = [p0]`, `b_1 = []`) with initial-only
            // literals `p1` (must stay guarded by `p0`!).
            nt(Ltl::And(vec![st(0), Ltl::Or(vec![st(1), ev(st(2))]), Ltl::Or(vec![st(3), ev(st(3))])])),
            // Same with strictly disjoint components `st(0) /\ (st(1) \/ <>st(2)) /\ (st(3) \/ <>st(4))`
            // (tested below with 5 atoms; 4-atom version uses `st(0) /\ []<>st(1) /\ (st(2) \/ <>st(3))`).
            nt(Ltl::And(vec![st(0), al(ev(st(1))), Ltl::Or(vec![st(2), ev(st(3))])])),
            // Negation: `[]([]p0 \/ <>p1) /\ <>p2 /\ []~p3` — component `C_0` precedes
            // pure-alpha `B = []~p3` and spawns `[]p0` at step 1; `~p3` must still guard `p0`.
            nt(Ltl::And(vec![al(Ltl::Or(vec![al(st(0)), ev(st(1))])), ev(st(2)), al(nt(st(3)))])),
            // Same wrapped in outer `<>` (negated leads-to shape).
            nt(ev(Ltl::And(vec![al(Ltl::Or(vec![al(st(0)), ev(st(1))])), ev(st(2)), al(nt(st(3)))]))),
            // Negation: `<>([](p0 /\ []p1) /\ <>[]p2 /\ <>p3)` — nested `All(And(..))`
            // allows `[]p2` to interleave between `p1` and `p0` at step 1 (`[p1, p2, p0]`).
            nt(ev(Ltl::And(vec![al(Ltl::And(vec![st(0), al(st(1))])), ev(al(st(2))), ev(st(3))]))),
            // Negation: `<>([][]p0 /\ <>[]p1 /\ <>p2)` — nested `All(All(..))` similarly
            // defers `p0` past `p1` at step 1.
            nt(ev(Ltl::And(vec![al(al(st(0))), ev(al(st(1))), ev(st(2))]))),
        ];
        // Miri validates the one-layer corpus and the first fairness mode of
        // the mixed cases; the full three fairness modes and all layers run
        // natively so the interpreter stays within the sanitizer timeout.
        let mixed_fairs: &[&[Fairness]] = if cfg!(miri) { &fair_cases[..1] } else { &fair_cases[..] };
        for (idx, mf) in mixed_cases.iter().enumerate() {
            for &fair in mixed_fairs {
                let sols = solutions(mf, fair);
                let (want_check_state, want_check_action, want_particles, want_init, want_ref) = want_for(&sols, fair);
                let got = schedule_checks([mf], fair).unwrap();
                assert_schedule_equiv(
                    &got,
                    &want_check_state,
                    &want_check_action,
                    &want_particles,
                    4,
                    1,
                    &format!("mixed case {idx} under {fair:?}"),
                );
                assert_trie_equiv(&got.tableau, &want_particles, 4, &format!("mixed case {idx} tableau under {fair:?}"));
                let got_init = tableau_initial_checks([mf], fair).unwrap();
                assert_trie_equiv(&got_init, &want_init, 4, &format!("mixed case {idx} init checks under {fair:?}"));
                assert_eq!(referenced_atoms([mf], fair).unwrap(), want_ref, "mixed case {idx} referenced under {fair:?}");
                let want_early =
                    sols.iter().any(|sol| sol.tf.is_some() && sol.pems.iter().any(Pem::is_empty) && automaton(sol).1.iter().any(|&b| b));
                assert_eq!(reports_early(mf, fair), want_early, "mixed case {idx} reports_early under {fair:?}");
                let got_sched = schedule_solution_checks([mf], fair).unwrap();
                assert_eq!(got_sched.solutions.len(), sols.len(), "mixed case {idx} solution count under {fair:?}");
                for (si, (gs, sol)) in got_sched.solutions.iter().zip(&sols).enumerate() {
                    let (ws, wa, wp, wi, _) = want_for(std::slice::from_ref(sol), fair);
                    let as_live = LiveChecks {
                        check_state: got_sched.fair_state.iter().chain(&gs.check_state).cloned().collect(),
                        check_action: got_sched.fair_action.iter().chain(&gs.check_action).cloned().collect(),
                        tableau: gs.tableau.clone(),
                        referenced_states: Vec::new(),
                        referenced_actions: Vec::new(),
                    };
                    assert_schedule_equiv(&as_live, &ws, &wa, &wp, 4, 1, &format!("mixed case {idx} sol {si} under {fair:?}"));
                    assert_trie_equiv(&gs.tableau, &wp, 4, &format!("mixed case {idx} sol {si} tableau under {fair:?}"));
                    assert_trie_equiv(&gs.init_tableau, &wi, 4, &format!("mixed case {idx} sol {si} init_tableau under {fair:?}"));
                }
            }
        }
        // 5-atom balanced-tree BFS order regressions: factoring must preserve the
        // original 5-term tree's alpha BFS depth order rather than rebalancing the
        // filtered `pure_alpha` subset (`[]p0 /\ <>p1 /\ <>p2 /\ <>p3 /\ p4` puts
        // `p0` before `p4`, whereas `p4 /\ <>p1 /\ <>p2 /\ <>p3 /\ []p0` puts `p4` first).
        let five_atom_cases = [
            nt(ev(Ltl::And(vec![al(st(0)), ev(st(1)), ev(st(2)), ev(st(3)), st(4)]))),
            nt(ev(Ltl::And(vec![st(4), ev(st(1)), ev(st(2)), ev(st(3)), al(st(0))]))),
            nt(Ltl::And(vec![al(st(0)), ev(st(1)), ev(st(2)), ev(st(3)), st(4)])),
            nt(ev(Ltl::And(vec![al(st(0)), al(st(4)), ev(st(1)), ev(st(2)), ev(st(3))]))),
        ];
        for (idx, mf) in five_atom_cases.iter().enumerate() {
            let sols = solutions(mf, &[]);
            let (want_check_state, want_check_action, want_particles, want_init, want_ref) = want_for(&sols, &[]);
            let got = schedule_checks([mf], &[]).unwrap();
            assert_eq!(got.check_state, want_check_state, "5-atom case {idx} check_state");
            assert_eq!(got.check_action, want_check_action, "5-atom case {idx} check_action");
            assert_trie_equiv(&got.tableau, &want_particles, 5, &format!("5-atom case {idx} tableau"));
            let got_init = tableau_initial_checks([mf], &[]).unwrap();
            assert_trie_equiv(&got_init, &want_init, 5, &format!("5-atom case {idx} init checks"));
            assert_eq!(referenced_atoms([mf], &[]).unwrap(), want_ref, "5-atom case {idx} referenced");
            let want_early =
                sols.iter().any(|sol| sol.tf.is_some() && sol.pems.iter().any(Pem::is_empty) && automaton(sol).1.iter().any(|&b| b));
            assert_eq!(reports_early(mf, &[]), want_early, "5-atom case {idx} reports_early");
        }
        assert_eq!(schedule_checks([&mixed_cases[0]], &[]).unwrap().check_state, vec![CheckExpr::Not(Box::new(CheckExpr::State(1)))]);
        assert_eq!(schedule_checks([&mixed_cases[1]], &[]).unwrap().check_state, vec![CheckExpr::Not(Box::new(CheckExpr::State(2)))]);
        assert!(!reports_early(&mixed_cases[3], &[]));
        // Wide flat disjunction (100,000 copies of `[]p0`, negated to one flat
        // conjunction) must not overflow the call stack.
        // Miri's interpreter cannot afford the 100,000-entry disjunction; the
        // same merge path runs on a shorter one.
        let wide = Ltl::Or(vec![al(st(0)); if cfg!(miri) { 100 } else { 100_000 }]);
        assert!(check_size(&wide, &[]).is_ok());
        assert_eq!(schedule_checks([&wide], &[]).unwrap().tableau, StateCheckTrie::from_particles([[(0, false)]]));
        assert_eq!(crate::branches([&wide]), 1);
        // DNF overflow (> i32::MAX disjuncts) is still rejected without allocating.
        let huge_sf: Vec<Fairness> = (0..32).map(|i| Fairness { strong: true, enabled: i, taken: i }).collect();
        assert!(check_size(&Ltl::Eventually(Box::new(st(0))), &huge_sf).is_err());
    }

    #[test]
    fn concrete_checker_preserves_typed_error_in_property_order() {
        #[derive(Debug, PartialEq, Eq)]
        enum ErrKind {
            First,
            Second,
        }
        struct PerSlotErr(usize);
        impl Expand for PerSlotErr {
            type Error = ErrKind;
            fn expand(&mut self, _from: u32, _idx: u32) -> Result<Expansion, ErrKind> {
                self.0 += 1;
                Err(if self.0 == 1 { ErrKind::First } else { ErrKind::Second })
            }
        }
        let p = Ltl::Always(Box::new(Ltl::Or(vec![st(0), Ltl::Always(Box::new(st(0)))])));
        let q = Ltl::Eventually(Box::new(Ltl::Always(Box::new(Ltl::Or(vec![st(1), Ltl::Eventually(Box::new(st(0)))])))));
        let mut checker: ConcreteChecker<ErrKind> = ConcreteChecker::new(&[p, q], &[]);
        let mut ex = PerSlotErr(0);
        let b0 = Bits::from_words(&[1]);
        let b1 = Bits::from_words(&[0]);
        checker.event(&Event::Init { node: 0, conc: 0, bits: b0.clone() }, &mut ex);
        checker.event(
            &Event::Next {
                node: 0,
                exp: Expansion {
                    conc: 0,
                    bits: b0.clone(),
                    succ: vec![
                        Succ { node: 0, idx: 0, bits: b0.clone(), step: Bits::new(), label: 0 },
                        Succ { node: 1, idx: 1, bits: b1.clone(), step: Bits::new(), label: 1 },
                    ],
                },
            },
            &mut ex,
        );
        checker.event(
            &Event::Next {
                node: 1,
                exp: Expansion {
                    conc: 1,
                    bits: b1.clone(),
                    succ: vec![
                        Succ { node: 1, idx: 0, bits: b1.clone(), step: Bits::new(), label: 0 },
                        Succ { node: 0, idx: 1, bits: b0, step: Bits::new(), label: 1 },
                    ],
                },
            },
            &mut ex,
        );
        assert_eq!(ex.0, 2, "both property slots should trigger on-demand expansion");
        assert_eq!(checker.finish(), Err(ErrKind::First));
    }

    #[test]
    fn check_trace_evaluates_state_predicates_on_own_state() {
        let ev_al = |f: Ltl| Ltl::Eventually(Box::new(Ltl::Always(Box::new(f))));
        let state = |node: u32, conc: u32, sbits: u64, step: u64| TraceState {
            node,
            conc,
            bits: Bits::from_u64(sbits),
            stutter: Bits::new(),
            step: Bits::from_u64(step),
            label: node,
        };
        // Atom layout: state 0 = P, state 1 = Q, state 2 = ENABLED Step; action 0 = Step.
        let wf = [Fairness { strong: false, enabled: 2, taken: 0 }];
        let sf = [Fairness { strong: true, enabled: 2, taken: 0 }];

        // 0 -> 1 -> 2, settling in state 2 where P holds and Step is disabled.
        let settles_ok = [state(0, 0, 0b100, 0), state(1, 1, 0b100, 1), state(2, 2, 0b001, 1)];
        assert!(check_trace(&settles_ok, &ev_al(st(0)), &wf).is_none(), "<>[]P holds when stuttering in P");
        assert!(check_trace(&settles_ok, &ev_al(st(0)), &sf).is_none(), "<>[]P holds under SF too");

        // Without fairness, stuttering at state 1 (where ~P holds) violates
        // <>[]P — must NOT blame state 2 where P holds.
        let no_fair = check_trace(&settles_ok, &ev_al(st(0)), &[]).expect("stuttering at ~P violates <>[]P");
        assert_eq!(no_fair.cycle.len(), 1);
        assert_eq!(no_fair.cycle[0].node, 1);
        assert_eq!(no_fair.cycle[0].conc, Conc::State(1));

        // Two-state trace 0 -> 1 where P holds in 1 (LZS2 shape): without
        // fairness, violates <>[]P by stuttering at state 0, not state 1.
        let two_step = [state(0, 0, 0b100, 0), state(1, 1, 0b001, 1)];
        let no_fair2 = check_trace(&two_step, &ev_al(st(0)), &[]).expect("stuttering at 0 violates <>[]P");
        assert!(no_fair2.prefix.is_empty());
        assert_eq!(no_fair2.cycle.len(), 1);
        assert_eq!(no_fair2.cycle[0].node, 0);
        assert_eq!(no_fair2.cycle[0].conc, Conc::State(0));

        // 0 -> 1 -> 2, leaving P at state 2 where Step is disabled: violates <>[]P.
        let settles_bad = [state(0, 0, 0b101, 0), state(1, 1, 0b101, 1), state(2, 2, 0b000, 1)];
        let bad = check_trace(&settles_bad, &ev_al(st(0)), &wf).expect("stuttering at ~P violates <>[]P");
        assert_eq!(bad.cycle.len(), 1);
        assert_eq!(bad.cycle[0].node, 2);
        assert_eq!(bad.cycle[0].conc, Conc::State(2));

        // Multiple ae_state conjuncts: <>[]P \/ <>[]Q (negation: []<>~P /\ []<>~Q).
        let prop_or = Ltl::Or(vec![ev_al(st(0)), ev_al(st(1))]);
        let settles_q = [state(0, 0, 0b100, 0), state(1, 1, 0b100, 1), state(2, 2, 0b010, 1)];
        assert!(check_trace(&settles_q, &prop_or, &wf).is_none(), "terminal Q satisfies <>[]P \\/ <>[]Q");
        assert!(check_trace(&settles_bad, &prop_or, &wf).is_some(), "terminal ~(P \\/ Q) violates <>[]P \\/ <>[]Q");

        // Cyclic trace 0 -> 1 -> 0 where P holds only in 0: violates <>[]P under WF.
        let cyclic = [state(0, 0, 0b101, 0), state(1, 1, 0b100, 1), state(0, 2, 0b101, 1)];
        let cyc = check_trace(&cyclic, &ev_al(st(0)), &wf).expect("alternating 0 <-> 1 violates <>[]P");
        let cyc_nodes: Vec<u32> = cyc.cycle.iter().map(|s| s.node).collect();
        assert!(cyc_nodes.contains(&0) && cyc_nodes.contains(&1), "unexpected cycle {cyc:?}");
    }
}
