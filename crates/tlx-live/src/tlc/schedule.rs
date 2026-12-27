//! Per-`OrderOfSolution` check schedules aligned 1-to-1 with
//! [`super::ConcreteChecker`] slots for TLC `LiveCheck.addInitState` /
//! `addNextState` replay (`LiveErrors`).

use tlx_base::hash::{FxMap, FxSet};

use super::check_trie::{CheckBudget, LiveLimitError, StateCheckTrie, TrieBuilder, MAX_CHECK_ACTION_BYTES, MAX_CHECK_TRIE_NODES};
use super::formula::{collect_fairness_checks, merge_ae_or, pem_body, ActionCheckSink, CheckExpr, F};
use crate::{Fairness, Ltl};

/// Per-`OrderOfSolution` check schedule aligned 1-to-1 with the slots of
/// [`super::ConcreteChecker::new`].
///
/// The common specification fairness checks are stored once on the enclosing
/// [`SolutionSchedule`] (`fair_state` / `fair_action`), so each slot stores
/// only its own additional non-fairness PEM and tableau-action checks
/// (`O(F + sum(|sol_i|))` memory instead of `O(S * F)`).
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct SolutionChecks {
    /// Prefix-shared state-predicate checks for the initial `TBGraph` nodes
    /// (`0..initNodeCnt`) of this solution's tableau (empty if `tf.is_none()`).
    pub init_tableau: StateCheckTrie,
    /// Prefix-shared state-predicate checks for all reachable `TBGraph` nodes
    /// of this solution's tableau (empty if `tf.is_none()`).
    pub tableau: StateCheckTrie,
    /// Solution-specific `OrderOfSolution.checkState` expressions evaluated
    /// after [`SolutionSchedule::fair_state`], deduplicated in TLC order.
    pub check_state: Vec<CheckExpr>,
    /// Solution-specific `OrderOfSolution.checkAction` expressions (PEM and
    /// guarded tableau-particle action literals) evaluated after
    /// [`SolutionSchedule::fair_action`], deduplicated in TLC order.
    pub check_action: Vec<CheckExpr>,
}

impl SolutionChecks {
    /// Remap every stored state- and action-atom index in place via bijective
    /// maps.
    pub fn remap_atoms(&mut self, state_map: &[u32], action_map: &[u32]) {
        self.init_tableau.remap_atoms(state_map);
        self.tableau.remap_atoms(state_map);
        for expr in &mut self.check_state {
            expr.remap_atoms(state_map, action_map);
        }
        for expr in &mut self.check_action {
            expr.remap_atoms(state_map, action_map);
        }
    }

    /// Whether every stored state- and action-atom index is strictly in bounds.
    pub fn all_atoms_lt(&self, n_states: usize, n_actions: usize) -> bool {
        self.init_tableau.all_atoms_lt(n_states)
            && self.tableau.all_atoms_lt(n_states)
            && self.check_state.iter().all(|e| e.all_atoms_lt(n_states, n_actions))
            && self.check_action.iter().all(|e| e.all_atoms_lt(n_states, n_actions))
    }
}

/// Complete per-`OrderOfSolution` replay schedule aligned 1-to-1 with
/// [`super::ConcreteChecker::new`], sharing the specification's fairness
/// `checkState` and `checkAction` prefixes once across all slots (`CODE-15`).
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct SolutionSchedule {
    /// Shared fairness `checkState` prefix evaluated first on every slot
    /// (`SF`: `~enabled`), deduplicated in TLC order.
    pub fair_state: Vec<CheckExpr>,
    /// Shared fairness `checkAction` prefix evaluated first on every slot
    /// (`WF`: `~enabled \/ taken`, `SF`: `taken`), deduplicated in TLC order.
    pub fair_action: Vec<CheckExpr>,
    /// One entry per `OrderOfSolution` slot in `ConcreteChecker::new` order.
    pub solutions: Vec<SolutionChecks>,
}

impl SolutionSchedule {
    /// Remap every stored state- and action-atom index in place via bijective
    /// maps.
    pub fn remap_atoms(&mut self, state_map: &[u32], action_map: &[u32]) {
        for expr in &mut self.fair_state {
            expr.remap_atoms(state_map, action_map);
        }
        for expr in &mut self.fair_action {
            expr.remap_atoms(state_map, action_map);
        }
        for sol in &mut self.solutions {
            sol.remap_atoms(state_map, action_map);
        }
    }

    /// Whether every stored state- and action-atom index is strictly in bounds.
    pub fn all_atoms_lt(&self, n_states: usize, n_actions: usize) -> bool {
        self.fair_state.iter().all(|e| e.all_atoms_lt(n_states, n_actions))
            && self.fair_action.iter().all(|e| e.all_atoms_lt(n_states, n_actions))
            && self.solutions.iter().all(|s| s.all_atoms_lt(n_states, n_actions))
    }
}

/// Propositional spine of a simplified, `merge_ae_or`-normalized formula with
/// pure-PEM subtrees collapsed so distributing `And` over `Or` never expands
/// `2^k` pure-PEM combinations while preserving the exact first-occurrence
/// order of distinct tableau formulas (`tf`) and each solution's PEM checks.
enum Collapsed<'a> {
    PurePem(Vec<(&'a F, bool)>),
    Leaf(&'a F),
    And(Vec<Collapsed<'a>>),
    Or(Vec<Collapsed<'a>>),
}

impl<'a> Collapsed<'a> {
    fn from_f(f: &'a F) -> Self {
        if let Some((body, is_action)) = pem_body(f) {
            return Collapsed::PurePem(vec![(body, is_action)]);
        }
        match f {
            F::And(xs) => {
                let mut children = Vec::with_capacity(xs.len());
                let mut all_pem = true;
                for x in xs {
                    match Self::from_f(x) {
                        Collapsed::And(ys) => {
                            for y in ys {
                                if !matches!(y, Collapsed::PurePem(_)) {
                                    all_pem = false;
                                }
                                children.push(y);
                            }
                        }
                        y => {
                            if !matches!(y, Collapsed::PurePem(_)) {
                                all_pem = false;
                            }
                            children.push(y);
                        }
                    }
                }
                if all_pem {
                    let mut pems = Vec::new();
                    for c in children {
                        if let Collapsed::PurePem(ps) = c {
                            pems.extend(ps);
                        }
                    }
                    Collapsed::PurePem(pems)
                } else {
                    Collapsed::And(children)
                }
            }
            F::Or(xs) => {
                let mut children: Vec<Collapsed<'a>> = Vec::with_capacity(xs.len());
                let mut all_pem = true;
                let mut push_or = |c: Collapsed<'a>| match (children.last_mut(), c) {
                    (Some(Collapsed::PurePem(prev)), Collapsed::PurePem(ps)) => prev.extend(ps),
                    (_, c) => {
                        if !matches!(c, Collapsed::PurePem(_)) {
                            all_pem = false;
                        }
                        children.push(c);
                    }
                };
                for x in xs {
                    match Self::from_f(x) {
                        Collapsed::Or(ys) => ys.into_iter().for_each(&mut push_or),
                        y => push_or(y),
                    }
                }
                if all_pem {
                    match children.pop() {
                        Some(p @ Collapsed::PurePem(_)) => p,
                        _ => Collapsed::PurePem(Vec::new()),
                    }
                } else {
                    Collapsed::Or(children)
                }
            }
            _ => Collapsed::Leaf(f),
        }
    }
}

fn classify_collapsed<'a, 'b>(c: &'b Collapsed<'a>) -> crate::normal::Node<'b, Collapsed<'a>> {
    match c {
        Collapsed::And(xs) => crate::normal::Node::And(xs),
        Collapsed::Or(xs) => crate::normal::Node::Or(xs),
        Collapsed::Leaf(_) | Collapsed::PurePem(_) => crate::normal::Node::Leaf,
    }
}

struct SolEntry<'a> {
    tf_row: Vec<&'a F>,
    pems: Vec<(&'a F, bool)>,
}

/// Compute per-`OrderOfSolution` check schedules aligned 1-to-1 with the slots
/// of [`super::ConcreteChecker::new`], sharing the specification's fairness
/// prefix once across all slots and enforcing cumulative trie-node,
/// working-memory, and retained per-slot expression storage limits (`CODE-15`).
pub fn schedule_solution_checks<'a>(
    props: impl IntoIterator<Item = &'a Ltl>,
    fairness: &[Fairness],
) -> Result<SolutionSchedule, LiveLimitError> {
    let mut solutions = Vec::new();
    let mut trie_nodes_left = MAX_CHECK_TRIE_NODES;
    let mut retained_bytes_left = MAX_CHECK_ACTION_BYTES;

    let (fair_state, fair_seen_state, fair_action, fair_seen_action) = {
        let mut check_state = Vec::new();
        let mut seen_state = FxSet::default();
        let mut check_action = Vec::new();
        let mut seen_action = FxSet::default();
        let mut push_state = |expr: CheckExpr| {
            if !matches!(expr, CheckExpr::Bool(_)) && seen_state.insert(expr.clone()) {
                check_state.push(expr);
            }
        };
        let mut action_sink = ActionCheckSink::with_limit(&mut check_action, &mut seen_action, 0);
        collect_fairness_checks(fairness, &mut push_state, &mut action_sink);
        (check_state, seen_state, check_action, seen_action)
    };

    for prop in props {
        let g = F::nnf(prop, true).simplify();
        if g == F::Bool(false) {
            continue;
        }
        if g == F::Bool(true) {
            // Both `fairness.is_empty()` (`tf = Some(Bool(true))`) and
            // `!fairness.is_empty()` (`tf = None`, shared fairness prefix) have
            // one slot with no additional per-slot checks.
            solutions.push(SolutionChecks::default());
            continue;
        }
        let m = merge_ae_or(g);
        let collapsed = Collapsed::from_f(&m);
        let mut budget = CheckBudget::default();
        let mut sol_idx: FxMap<Vec<&F>, usize> = FxMap::default();
        let mut entries: Vec<SolEntry<'_>> = Vec::new();
        let mut tfs_buf: Vec<&F> = Vec::new();
        let mut pems_buf: Vec<(&F, bool)> = Vec::new();
        let mut limit_err: Option<LiveLimitError> = None;
        crate::normal::each_cartesian_row(&collapsed, classify_collapsed, &mut |row| {
            if let Err(err) = budget.step() {
                limit_err = Some(err);
                return false;
            }
            tfs_buf.clear();
            pems_buf.clear();
            for leaf in row {
                match leaf {
                    Collapsed::Leaf(f) => tfs_buf.push(f),
                    Collapsed::PurePem(ps) => pems_buf.extend_from_slice(ps),
                    Collapsed::And(_) | Collapsed::Or(_) => unreachable!("each_cartesian_row only yields leaves"),
                }
            }
            let res = if let Some(&idx) = sol_idx.get(&tfs_buf) {
                budget.charge_bytes(pems_buf.len().saturating_mul(std::mem::size_of::<(&F, bool)>())).map(|()| {
                    entries[idx].pems.extend_from_slice(&pems_buf);
                })
            } else {
                let bytes = tfs_buf
                    .len()
                    .saturating_mul(2)
                    .saturating_mul(std::mem::size_of::<&F>())
                    .saturating_add(pems_buf.len().saturating_mul(std::mem::size_of::<(&F, bool)>()))
                    .saturating_add(std::mem::size_of::<SolEntry<'_>>());
                budget.charge_bytes(bytes).map(|()| {
                    let key = tfs_buf.clone();
                    let idx = entries.len();
                    sol_idx.insert(key.clone(), idx);
                    entries.push(SolEntry { tf_row: key, pems: pems_buf.clone() });
                })
            };
            if let Err(err) = res {
                limit_err = Some(err);
                return false;
            }
            true
        });
        if let Some(err) = limit_err {
            return Err(err);
        }

        for entry in entries {
            let mut check_state = Vec::new();
            let mut seen_state = FxSet::default();
            let mut check_action = Vec::new();
            let mut seen_action = FxSet::default();
            let mut action_sink =
                ActionCheckSink::with_limit_and_seen(&mut check_action, &mut seen_action, &fair_seen_action, retained_bytes_left);
            for (body, is_action) in entry.pems {
                let expr = CheckExpr::from_f(body);
                if is_action {
                    action_sink.push_tableau(expr)?;
                } else if !matches!(expr, CheckExpr::Bool(_)) && !fair_seen_state.contains(&expr) && !seen_state.contains(&expr) {
                    action_sink.charge_bytes(expr.retained_bytes().saturating_mul(2))?;
                    seen_state.insert(expr.clone());
                    check_state.push(expr);
                }
            }
            let (init_tableau, tableau) = if entry.tf_row.is_empty() {
                (StateCheckTrie::default(), StateCheckTrie::default())
            } else {
                let mut init_builder = TrieBuilder::with_limit(trie_nodes_left);
                super::tableau::collect_initial_row_checks(&entry.tf_row, &mut init_builder, &mut budget)?;
                trie_nodes_left = trie_nodes_left.saturating_sub(init_builder.len());

                let mut full_builder = TrieBuilder::with_limit(trie_nodes_left);
                super::tableau::collect_row_checks(&entry.tf_row, &mut full_builder, &mut action_sink, &mut budget)?;
                trie_nodes_left = trie_nodes_left.saturating_sub(full_builder.len());

                (init_builder.finish(), full_builder.finish())
            };
            retained_bytes_left = action_sink.retained_bytes_left();
            solutions.push(SolutionChecks { init_tableau, tableau, check_state, check_action });
        }
    }
    Ok(SolutionSchedule { fair_state, fair_action, solutions })
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::tlc::ConcreteChecker;

    fn st(i: u32) -> Ltl {
        Ltl::State(i)
    }

    fn al(f: Ltl) -> Ltl {
        Ltl::Always(Box::new(f))
    }

    fn ev(f: Ltl) -> Ltl {
        Ltl::Eventually(Box::new(f))
    }

    fn not(f: Ltl) -> Ltl {
        Ltl::Not(Box::new(f))
    }

    #[test]
    fn solution_checks_align_with_concrete_checker_and_remap_atoms() {
        // `IF x = 1 THEN <>p1 ELSE FALSE` == `(p0 /\ <>p1) \/ (~p0 /\ FALSE)`.
        let prop = Ltl::Or(vec![Ltl::And(vec![st(0), ev(st(1))]), Ltl::And(vec![not(st(0)), Ltl::False])]);
        let checker: ConcreteChecker<()> = ConcreteChecker::new(std::slice::from_ref(&prop), &[]);
        let mut sched = schedule_solution_checks([&prop], &[]).unwrap();
        assert_eq!(sched.solutions.len(), 2);
        assert_eq!(sched.solutions.len(), checker.slot_count());
        assert!(sched.fair_state.is_empty() && sched.fair_action.is_empty());
        assert_eq!(sched.solutions[0].init_tableau, StateCheckTrie::from_particles([[(0, false)]]));
        assert_eq!(sched.solutions[0].tableau, StateCheckTrie::from_particles([[(0, false)]]));
        assert!(sched.solutions[0].check_state.is_empty() && sched.solutions[0].check_action.is_empty());
        assert_eq!(sched.solutions[1].init_tableau, StateCheckTrie::from_particles([[(1, false)]]));
        assert_eq!(sched.solutions[1].tableau, StateCheckTrie::from_particles([[(1, false)]]));
        assert!(sched.solutions[1].check_state.is_empty() && sched.solutions[1].check_action.is_empty());

        // Remap state atoms `(0 -> 1, 1 -> 0)` and verify bounds check.
        sched.remap_atoms(&[1, 0], &[]);
        assert!(sched.all_atoms_lt(2, 0));
        assert!(!sched.solutions[0].all_atoms_lt(1, 0));
        assert!(sched.solutions[1].all_atoms_lt(1, 0));
        assert!(!sched.solutions[1].all_atoms_lt(0, 0));
        assert_eq!(sched.solutions[0].tableau, StateCheckTrie::from_particles([[(1, false)]]));
        assert_eq!(sched.solutions[1].tableau, StateCheckTrie::from_particles([[(0, false)]]));
    }

    #[test]
    fn solution_checks_collapse_pure_pem_explosions_and_share_fairness_prefix() {
        let many_sf: Vec<Fairness> = (0..24).map(|i| Fairness { strong: true, enabled: i, taken: i }).collect();
        let sf_sched = schedule_solution_checks([&ev(st(0))], &many_sf).unwrap();
        assert_eq!(sf_sched.solutions.len(), 1);
        assert_eq!(sf_sched.fair_state.len(), 24);
        assert_eq!(sf_sched.fair_action.len(), 24);
        assert!(sf_sched.solutions[0].check_state.is_empty());
        assert!(sf_sched.solutions[0].check_action.is_empty());
        assert_eq!(sf_sched.solutions[0].tableau, StateCheckTrie::from_particles([[(0, false)]]));

        let pem_conj = Ltl::Or((0..20).map(|i| Ltl::And(vec![al(ev(st(2 * i))), ev(al(st(2 * i + 1)))])).collect());
        let pem_sched = schedule_solution_checks([&pem_conj], &[]).unwrap();
        assert_eq!(pem_sched.solutions.len(), 1);
        assert_eq!(pem_sched.solutions[0].check_state.len(), 40);
        assert!(pem_sched.solutions[0].tableau.is_empty());
        assert!(pem_sched.solutions[0].init_tableau.is_empty());

        // Many-slot x many-fairness (`N = 1000` WF constraints x `N = 1000` slots):
        // fairness checks are stored once on `SolutionSchedule`, keeping per-slot
        // `check_state` and `check_action` empty (`O(N)` total, not `O(N^2)`).
        let n = if cfg!(miri) { 64u32 } else { 1_000u32 };
        let many_wf: Vec<Fairness> = (0..n).map(|i| Fairness { strong: false, enabled: i, taken: i }).collect();
        let many_slots = Ltl::And((0..n).map(|i| ev(st(n + i))).collect());
        let sched = schedule_solution_checks([&many_slots], &many_wf).unwrap();
        assert_eq!(sched.fair_action.len(), n as usize);
        assert_eq!(sched.solutions.len(), n as usize);
        assert!(sched.solutions.iter().all(|s| s.check_state.is_empty() && s.check_action.is_empty()));
        assert!(sched.all_atoms_lt(2 * n as usize, n as usize));
    }

    #[test]
    fn solution_checks_respect_multi_property_and_tautology_slots() {
        let p_true = Ltl::True;
        let p_false = Ltl::False;
        let p_ev = ev(st(0));
        let props = [p_true, p_false, p_ev];
        let wf = [Fairness { strong: false, enabled: 1, taken: 0 }];

        let sched_no_fair = schedule_solution_checks(&props, &[]).unwrap();
        let checker_no_fair: ConcreteChecker<()> = ConcreteChecker::new(&props, &[]);
        assert_eq!(sched_no_fair.solutions.len(), checker_no_fair.slot_count());
        assert_eq!(sched_no_fair.solutions.len(), 2); // True -> 0 slots, False -> 1 slot, <>p0 -> 1 slot.

        let sched_wf = schedule_solution_checks(&props, &wf).unwrap();
        let checker_wf: ConcreteChecker<()> = ConcreteChecker::new(&props, &wf);
        assert_eq!(sched_wf.solutions.len(), checker_wf.slot_count());
        assert_eq!(sched_wf.solutions.len(), 2);
        assert_eq!(sched_wf.fair_action.len(), 1);
        assert!(sched_wf.solutions[0].check_action.is_empty());
        assert!(sched_wf.solutions[0].tableau.is_empty());
        assert!(sched_wf.solutions[1].check_action.is_empty());
        assert_eq!(sched_wf.solutions[1].tableau, StateCheckTrie::from_particles([[(0, false)]]));
    }
}
