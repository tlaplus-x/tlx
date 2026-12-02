//! LTL (without Next) to generalized Büchi automaton, GPVW-style.
//!
//! The formula is put in negation normal form and interned. Each automaton
//! state is the result of expanding a set of obligations for the current
//! position into literals that must hold now plus obligations for the next
//! position (`<>p = p \/ X<>p`, `[]p = p /\ X[]p`). One acceptance set per
//! `<>p` subformula: states where `<>p` was not pending or `p` was chosen.

use std::collections::{BTreeSet, HashMap};

use crate::search::Within;
use crate::Ltl;

type Id = u32;

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
enum Node {
    True,
    False,
    /// Literal over a state atom (`action = false`) or action atom.
    Lit {
        action: bool,
        atom: u32,
        pos: bool,
    },
    And(Vec<Id>),
    Or(Vec<Id>),
    Always(Id),
    Eventually(Id),
}

/// Consult the caller's memory guard every this many tableau interning or
/// partial-expansion steps.
const TABLEAU_CHECK_EVERY: usize = 64;

struct TableauGuard<'a, 'b> {
    within: &'a mut Within<'b>,
    ticks: usize,
}

impl TableauGuard<'_, '_> {
    fn check_now(&mut self) -> Result<(), ()> {
        if !(self.within)(0, 0, 0) {
            return Err(());
        }
        Ok(())
    }

    fn tick(&mut self) -> Result<(), ()> {
        self.ticks += 1;
        if self.ticks.is_multiple_of(TABLEAU_CHECK_EVERY) {
            return self.check_now();
        }
        Ok(())
    }
}

#[derive(Default)]
struct Interner {
    nodes: tlx_base::hash::Interner<Node, Node, std::collections::hash_map::RandomState>,
}

impl Interner {
    fn intern(&mut self, n: Node, guard: &mut TableauGuard<'_, '_>) -> Result<Id, ()> {
        guard.tick()?;
        Ok(self.nodes.intern(n))
    }

    /// Interns `f` (negated if `neg`) in negation normal form.
    fn nnf(&mut self, f: &Ltl, neg: bool, guard: &mut TableauGuard<'_, '_>) -> Result<Id, ()> {
        match f {
            Ltl::True | Ltl::False => {
                let t = matches!(f, Ltl::True) != neg;
                self.intern(if t { Node::True } else { Node::False }, guard)
            }
            Ltl::State(a) => self.intern(Node::Lit { action: false, atom: *a, pos: !neg }, guard),
            Ltl::Action(a) => self.intern(Node::Lit { action: true, atom: *a, pos: !neg }, guard),
            Ltl::Not(g) => self.nnf(g, !neg, guard),
            Ltl::And(gs) | Ltl::Or(gs) => {
                let conj = matches!(f, Ltl::And(_)) != neg;
                let ids: Vec<Id> = gs.iter().map(|g| self.nnf(g, neg, guard)).collect::<Result<_, _>>()?;
                self.junction(conj, ids, guard)
            }
            Ltl::Always(g) | Ltl::Eventually(g) => {
                let always = matches!(f, Ltl::Always(_)) != neg;
                let inner = self.nnf(g, neg, guard)?;
                match self.nodes[inner as usize] {
                    Node::True | Node::False => Ok(inner),
                    _ if always => self.intern(Node::Always(inner), guard),
                    _ => self.intern(Node::Eventually(inner), guard),
                }
            }
        }
    }

    /// A flattened, simplified conjunction (`conj`) or disjunction.
    fn junction(&mut self, conj: bool, ids: Vec<Id>, guard: &mut TableauGuard<'_, '_>) -> Result<Id, ()> {
        let (unit, zero) = if conj { (Node::True, Node::False) } else { (Node::False, Node::True) };
        let mut flat = BTreeSet::new();
        for id in ids {
            match &self.nodes[id as usize] {
                n if *n == unit => {}
                n if *n == zero => return self.intern(zero, guard),
                Node::And(cs) if conj => flat.extend(cs.iter().copied()),
                Node::Or(cs) if !conj => flat.extend(cs.iter().copied()),
                _ => {
                    flat.insert(id);
                }
            }
            guard.tick()?;
        }
        let cs: Vec<Id> = flat.into_iter().collect();
        match cs.len() {
            0 => self.intern(unit, guard),
            1 => Ok(cs[0]),
            _ if conj => self.intern(Node::And(cs), guard),
            _ => self.intern(Node::Or(cs), guard),
        }
    }
}

/// One automaton state.
#[derive(Debug)]
pub(crate) struct AState {
    /// `(atom, polarity)` literals over state atoms, checked at the current state.
    pub state_lits: Vec<(u32, bool)>,
    /// `(atom, polarity)` literals over action atoms, checked on the edge
    /// leaving the current position.
    pub action_lits: Vec<(u32, bool)>,
    pub succ: Vec<u32>,
    /// Membership in each acceptance set.
    pub acc: Vec<bool>,
}

/// A generalized Büchi automaton over positions of a behavior.
#[derive(Debug)]
pub(crate) struct Automaton {
    pub states: Vec<AState>,
    pub init: Vec<u32>,
    pub num_acc: usize,
}

/// A partially expanded tableau node.
#[derive(Clone, Default)]
struct Partial {
    old: BTreeSet<Id>,
    lits: BTreeSet<(bool, u32, bool)>,
    next: BTreeSet<Id>,
}

type Key = (BTreeSet<(bool, u32, bool)>, BTreeSet<Id>, Vec<bool>);

struct Builder<'a> {
    nodes: &'a [Node],
    /// `(<>p, p)` pairs, one per acceptance set.
    evs: Vec<(Id, Id)>,
    states: Vec<AState>,
    next_of: Vec<BTreeSet<Id>>,
    by_key: HashMap<Key, u32>,
    by_obligations: HashMap<BTreeSet<Id>, Vec<u32>>,
}

impl Builder<'_> {
    fn expand(&self, mut todo: Vec<Id>, mut p: Partial, out: &mut Vec<Partial>, guard: &mut TableauGuard<'_, '_>) -> Result<(), ()> {
        while let Some(f) = todo.pop() {
            guard.tick()?;
            if !p.old.insert(f) {
                continue;
            }
            match &self.nodes[f as usize] {
                Node::True => {}
                Node::False => return Ok(()),
                &Node::Lit { action, atom, pos } => {
                    if p.lits.contains(&(action, atom, !pos)) {
                        return Ok(());
                    }
                    p.lits.insert((action, atom, pos));
                }
                Node::And(cs) => todo.extend(cs.iter().copied()),
                Node::Or(cs) => {
                    for &c in cs {
                        let mut t = todo.clone();
                        t.push(c);
                        self.expand(t, p.clone(), out, guard)?;
                    }
                    return Ok(());
                }
                &Node::Always(g) => {
                    todo.push(g);
                    p.next.insert(f);
                }
                &Node::Eventually(g) => {
                    let mut t = todo.clone();
                    t.push(g);
                    self.expand(t, p.clone(), out, guard)?;
                    p.next.insert(f);
                }
            }
        }
        out.push(p);
        guard.tick()
    }

    /// The automaton states for the obligation set `obl`, created on demand.
    fn states_for(&mut self, obl: BTreeSet<Id>, guard: &mut TableauGuard<'_, '_>) -> Result<Vec<u32>, ()> {
        if let Some(v) = self.by_obligations.get(&obl) {
            guard.tick()?;
            return Ok(v.clone());
        }
        let mut parts = Vec::new();
        self.expand(obl.iter().copied().collect(), Partial::default(), &mut parts, guard)?;
        let mut ids = Vec::new();
        for mut p in parts {
            guard.tick()?;
            let acc: Vec<bool> = self.evs.iter().map(|&(ev, g)| !p.old.contains(&ev) || p.old.contains(&g)).collect();
            // `Always(h)` in `next` expands `h` at the next position too, so a
            // separate `h` in `next` is redundant (`[]<>g` otherwise forks `2^k`
            // equivalent obligation sets `{[]<>g}` vs `{[]<>g, <>g}`).
            let subsumed: Vec<Id> = p
                .next
                .iter()
                .filter_map(|&id| match self.nodes[id as usize] {
                    Node::Always(h) if p.next.contains(&h) => Some(h),
                    _ => None,
                })
                .collect();
            for h in subsumed {
                p.next.remove(&h);
            }
            let key = (p.lits, p.next, acc);
            let id = match self.by_key.get(&key) {
                Some(&id) => id,
                None => {
                    let id = self.states.len() as u32;
                    let (lits, next, acc) = key.clone();
                    let mut st = AState { state_lits: Vec::new(), action_lits: Vec::new(), succ: Vec::new(), acc };
                    for (action, atom, pos) in lits {
                        if action {
                            st.action_lits.push((atom, pos));
                        } else {
                            st.state_lits.push((atom, pos));
                        }
                    }
                    self.states.push(st);
                    self.next_of.push(next);
                    self.by_key.insert(key, id);
                    id
                }
            };
            if !ids.contains(&id) {
                ids.push(id);
            }
        }
        self.by_obligations.insert(obl, ids.clone());
        Ok(ids)
    }
}

impl Automaton {
    /// An automaton accepting exactly the behaviors violating `prop`.
    #[cfg(test)]
    pub(crate) fn for_negation(prop: &Ltl) -> Automaton {
        Self::for_negation_within(prop, &mut |_, _, _| true).unwrap()
    }

    pub(crate) fn universal() -> Self {
        Self { states: vec![AState { state_lits: vec![], action_lits: vec![], succ: vec![0], acc: vec![] }], init: vec![0], num_acc: 0 }
    }

    pub(crate) fn for_negation_within(prop: &Ltl, within: &mut Within<'_>) -> Result<Automaton, ()> {
        let mut guard = TableauGuard { within, ticks: 0 };
        guard.check_now()?;
        let mut it = Interner::default();
        let root = it.nnf(prop, true, &mut guard)?;
        let evs = it
            .nodes
            .iter()
            .enumerate()
            .filter_map(|(i, n)| match *n {
                Node::Eventually(g) => Some((i as Id, g)),
                _ => None,
            })
            .collect();
        let mut b = Builder {
            nodes: &it.nodes,
            evs,
            states: Vec::new(),
            next_of: Vec::new(),
            by_key: HashMap::new(),
            by_obligations: HashMap::new(),
        };
        let init = b.states_for(BTreeSet::from([root]), &mut guard)?;
        let mut done = 0;
        while done < b.states.len() {
            let succ = b.states_for(b.next_of[done].clone(), &mut guard)?;
            b.states[done].succ = succ;
            done += 1;
        }
        guard.check_now()?;
        Ok(Automaton { states: b.states, init, num_acc: b.evs.len() })
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn trivial_properties() {
        // ¬True has no runs.
        let a = Automaton::for_negation(&Ltl::True);
        assert!(a.init.is_empty());
        // ¬[]p = <>¬p: one acceptance set.
        let a = Automaton::for_negation(&Ltl::Always(Box::new(Ltl::State(0))));
        assert_eq!(a.num_acc, 1);
        assert!(!a.init.is_empty());
        // ¬(<>[]p0 \/ <>[]p1 \/ <>[]p2) = []<>¬p0 /\ []<>¬p1 /\ []<>¬p2:
        // next-obligation subsumption expands one obligation set (2^3 = 8
        // states, one per acceptance combination, instead of 2 * 2^3 = 16).
        let prop = Ltl::Or((0..3).map(|i| Ltl::Eventually(Box::new(Ltl::Always(Box::new(Ltl::State(i)))))).collect());
        let a = Automaton::for_negation(&prop);
        assert_eq!(a.states.len(), 8);
    }
}
