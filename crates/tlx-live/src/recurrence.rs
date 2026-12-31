//! The negation of a property as a disjunction of checks, as TLC splits it
//! (its `OrderOfSolution`s with their `[]<>` and `<>[]` conditions): each
//! disjunct is a conjunction of recurrence conditions (`[]<>x`: `x` at some
//! position of the cycle), persistence conditions (`<>[]x`: `x` at every
//! position of the cycle) and a rest, which needs a tableau. The conditions
//! need no tableau states: a conjunction of `k` of them in a tableau has up
//! to 2^k states (e.g. the `<>[][A]_v` assumptions of a specification, one
//! per process). Bodies `x` are propositional and may mix state and action
//! atoms, evaluated at the same position (a state and the step leaving it).
//!
//! Suffix-invariant ("tail") subformulas — `[]<>` and `<>[]` obligations and
//! boolean combinations of them — hold at a position of a behavior iff they
//! hold at position 0, so `<>(P /\ T)` is equivalent to `(<>P) /\ T` and
//! `[](P \/ T)` to `([]P) \/ T`. Hoisting them out of `<>` and `[]` turns
//! nested patterns such as `[]( \E k : S_k => <>[]R_k )` (whose negation is
//! `<>( /\ (S_k /\ []<>~R_k) )`, as in `bcastFolklore`'s `ReliableChan`) into
//! top-level cycle conditions plus a two-state reachability automaton instead
//! of an exponential GPVW tableau. Propositional `[]<>A \/ []<>B` disjuncts
//! merge into `[]<>(A \/ B)` as in TLC's `toDNF`.

use crate::tlc::{CheckBudget, PemExpr, PemLeaf, F};
use crate::{Bits, CsrView, Exhausted, Ltl};

#[derive(Clone, Debug)]
pub(crate) struct Condition(Ltl);

impl Condition {
    pub fn holds(&self, state: &Bits, step: &Bits) -> bool {
        fn eval(f: &Ltl, state: &Bits, step: &Bits) -> bool {
            match f {
                Ltl::True => true,
                Ltl::False => false,
                Ltl::State(i) => state.get(*i),
                Ltl::Action(i) => step.get(*i),
                Ltl::Not(x) => !eval(x, state, step),
                Ltl::And(xs) => xs.iter().all(|x| eval(x, state, step)),
                Ltl::Or(xs) => xs.iter().any(|x| eval(x, state, step)),
                Ltl::Always(_) | Ltl::Eventually(_) => unreachable!("propositional condition"),
            }
        }
        eval(&self.0, state, step)
    }
}

/// One disjunct of the negation of a property (see the module doc).
#[derive(Debug, Default)]
pub(crate) struct Disjunct {
    pub recur: Vec<Condition>,
    pub persist: Vec<Condition>,
    /// Compact pure-PEM cycle-condition tree when DNF exceeded `MAX_DISJUNCTS`
    /// and pure-PEM subtrees were kept unexpanded instead of falling to `rest`.
    pub pem: Option<PemExpr>,
    /// The other conjuncts, if any: their conjunction (not negated).
    pub rest: Option<Ltl>,
}

/// The most disjuncts materialized up front; a negation with more collapses
/// pure-PEM subtrees into compact [`PemExpr`]s and, when mixed `Or`s still
/// exceed this bound, streams collapsed rows lazily under a work budget so
/// pure PEMs never re-enter GPVW tableau construction.
pub(crate) const MAX_DISJUNCTS: usize = 64;

/// Step cost charged per streamed collapsed row so adversarial unprunable
/// mixed disjunctions stop promptly with [`Exhausted::Limit`].
const STREAM_ROW_STEP_COST: usize = 256;

/// Plan produced by [`split_negation_plan`] for recorded-graph checking.
pub(crate) enum NegationPlan {
    /// Materialized disjuncts (`<= MAX_DISJUNCTS`), either normal DNF,
    /// collapsed DNF, or top-level conjunction when no `Or` mixes a `PurePem`.
    List(Vec<Disjunct>),
    /// Collapsed spine whose `Or`s mix `PurePem` and non-PEM subtrees and
    /// whose collapsed DNF exceeds `MAX_DISJUNCTS`. Pruned against the graph
    /// and streamed lazily in bounded batches so `PurePem`s never enter `rest`.
    Stream(CollapsedNode),
}

/// Split `prop`'s negation into a materialized disjunct list or a streamable
/// collapsed tree (see [`NegationPlan`]).
pub(crate) fn split_negation_plan(prop: &Ltl) -> NegationPlan {
    let simplified = crate::tlc::simplify_negated(prop);
    let neg = hoist_f(&simplified);
    if let Some(conjunctions) = bounded_dnf(&neg, MAX_DISJUNCTS, &classify_ltl) {
        return NegationPlan::List(conjunctions.into_iter().map(|c| disjunct(&c)).collect());
    }
    let collapsed = CollapsedNode::from_ltl(&neg);
    if let Some(disjuncts) = collapsed.try_materialize() {
        return NegationPlan::List(disjuncts);
    }
    if collapsed.has_pem_under_or() {
        return NegationPlan::Stream(collapsed);
    }
    let mut top = Vec::new();
    collapsed_conjuncts(&collapsed, &mut top);
    NegationPlan::List(vec![disjunct_from_top_level(&top)])
}

/// Test helper returning materialized disjuncts (only for tests whose negation
/// fits `NegationPlan::List`).
#[cfg(test)]
pub(crate) fn split_negation(prop: &Ltl) -> Vec<Disjunct> {
    match split_negation_plan(prop) {
        NegationPlan::List(v) => v,
        NegationPlan::Stream(_) => panic!("expected NegationPlan::List in split_negation test"),
    }
}

fn propositional(f: &Ltl) -> bool {
    match f {
        Ltl::Always(_) | Ltl::Eventually(_) => false,
        Ltl::Not(x) => propositional(x),
        Ltl::And(xs) | Ltl::Or(xs) => xs.iter().all(propositional),
        _ => true,
    }
}

/// Whether `f` is suffix-invariant: its truth at any position of an infinite
/// behavior equals its truth at position 0.
fn is_tail(f: &Ltl) -> bool {
    match f {
        Ltl::True | Ltl::False => true,
        Ltl::Always(x) => matches!(&**x, Ltl::Eventually(_)) || is_tail(x),
        Ltl::Eventually(x) => matches!(&**x, Ltl::Always(_)) || is_tail(x),
        Ltl::Not(x) => is_tail(x),
        Ltl::And(xs) | Ltl::Or(xs) => xs.iter().all(is_tail),
        Ltl::State(_) | Ltl::Action(_) => false,
    }
}

/// Propositional body `x` if `f` is `[]<>x`.
fn ae_prop_body(f: &Ltl) -> Option<&Ltl> {
    match f {
        Ltl::Always(x) => match &**x {
            Ltl::Eventually(y) if propositional(y) => Some(y),
            _ => None,
        },
        _ => None,
    }
}

fn make_and(xs: Vec<Ltl>) -> Ltl {
    let mut flat = Vec::new();
    for x in xs {
        match x {
            Ltl::True => {}
            Ltl::False => return Ltl::False,
            Ltl::And(ys) => flat.extend(ys),
            y => flat.push(y),
        }
    }
    match flat.len() {
        0 => Ltl::True,
        1 => flat.pop().unwrap(),
        _ => Ltl::And(flat),
    }
}

fn make_or(xs: Vec<Ltl>) -> Ltl {
    let (mut flat, mut ae, mut ae_pos) = (Vec::new(), Vec::new(), None);
    let mut add = |x: Ltl| match x {
        Ltl::False => {}
        Ltl::True => flat.push(Ltl::True),
        y => match ae_prop_body(&y) {
            Some(b) => {
                if ae_pos.is_none() {
                    ae_pos = Some(flat.len());
                    flat.push(Ltl::False);
                }
                ae.push(b.clone());
            }
            None => flat.push(y),
        },
    };
    for x in xs {
        match x {
            Ltl::Or(ys) => ys.into_iter().for_each(&mut add),
            y => add(y),
        }
    }
    if flat.iter().any(|x| matches!(x, Ltl::True)) {
        return Ltl::True;
    }
    if let Some(pos) = ae_pos {
        let body = if ae.len() == 1 { ae.pop().unwrap() } else { Ltl::Or(ae) };
        flat[pos] = Ltl::Always(Box::new(Ltl::Eventually(Box::new(body))));
    }
    match flat.len() {
        0 => Ltl::False,
        1 => flat.pop().unwrap(),
        _ => Ltl::Or(flat),
    }
}

fn make_eventually(inner: Ltl) -> Ltl {
    if is_tail(&inner) {
        return inner;
    }
    match inner {
        Ltl::Eventually(y) => Ltl::Eventually(y),
        Ltl::And(xs) if xs.iter().any(is_tail) => {
            let (tails, rest): (Vec<_>, Vec<_>) = xs.into_iter().partition(is_tail);
            let mut out = Vec::with_capacity(tails.len() + 1);
            if !rest.is_empty() {
                out.push(make_eventually(make_and(rest)));
            }
            out.extend(tails);
            make_and(out)
        }
        Ltl::Or(xs) if xs.iter().any(|x| is_tail(x) || matches!(x, Ltl::And(ys) if ys.iter().any(is_tail))) => {
            let (mut hoisted, mut plain) = (Vec::new(), Vec::new());
            for x in xs {
                if is_tail(&x) || matches!(&x, Ltl::And(ys) if ys.iter().any(is_tail)) {
                    hoisted.push(make_eventually(x));
                } else {
                    plain.push(x);
                }
            }
            if !plain.is_empty() {
                hoisted.push(Ltl::Eventually(Box::new(make_or(plain))));
            }
            make_or(hoisted)
        }
        y => Ltl::Eventually(Box::new(y)),
    }
}

fn make_always(inner: Ltl) -> Ltl {
    if is_tail(&inner) {
        return inner;
    }
    match inner {
        Ltl::Always(y) => Ltl::Always(y),
        Ltl::Or(xs) if xs.iter().any(is_tail) => {
            let (tails, rest): (Vec<_>, Vec<_>) = xs.into_iter().partition(is_tail);
            let mut out = Vec::with_capacity(tails.len() + 1);
            if !rest.is_empty() {
                out.push(make_always(make_or(rest)));
            }
            out.extend(tails);
            make_or(out)
        }
        Ltl::And(xs) if xs.iter().any(|x| is_tail(x) || matches!(x, Ltl::Or(ys) if ys.iter().any(is_tail))) => {
            let (mut hoisted, mut plain) = (Vec::new(), Vec::new());
            for x in xs {
                if is_tail(&x) || matches!(&x, Ltl::Or(ys) if ys.iter().any(is_tail)) {
                    hoisted.push(make_always(x));
                } else {
                    plain.push(x);
                }
            }
            if !plain.is_empty() {
                hoisted.push(Ltl::Always(Box::new(make_and(plain))));
            }
            make_and(hoisted)
        }
        y => Ltl::Always(Box::new(y)),
    }
}

/// Convert a shared `tlc::simplify_negated` formula (`F`) into `Ltl` while
/// hoisting suffix-invariant subformulas out of `[]` and `<>` and merging
/// propositional `[]<>` disjunctions.
fn hoist_f(f: &crate::tlc::F) -> Ltl {
    use crate::tlc::F;
    match f {
        F::Bool(true) => Ltl::True,
        F::Bool(false) => Ltl::False,
        &F::Lit { action, atom, pos } => {
            let lit = if action { Ltl::Action(atom) } else { Ltl::State(atom) };
            if pos {
                lit
            } else {
                Ltl::Not(Box::new(lit))
            }
        }
        F::And(xs) => make_and(xs.iter().map(hoist_f).collect()),
        F::Or(xs) => make_or(xs.iter().map(hoist_f).collect()),
        F::All(x) => make_always(hoist_f(x)),
        F::Even(x) => make_eventually(hoist_f(x)),
    }
}

/// Bounded disjunctive normal form of `f` over leaves classified by `classify`,
/// returning `None` as soon as any intermediate or final result exceeds
/// `limit` disjuncts (each a list of conjuncts; no disjunct: FALSE, an empty
/// one: TRUE).
fn bounded_dnf<'a, T>(f: &'a T, limit: usize, classify: &impl Fn(&'a T) -> crate::normal::Node<'a, T>) -> Option<Vec<Vec<&'a T>>> {
    use crate::normal::Node;
    match classify(f) {
        Node::And(xs) => {
            let mut out = vec![Vec::new()];
            for x in xs {
                let d = bounded_dnf(x, limit, classify)?;
                if out.len().saturating_mul(d.len()) > limit {
                    return None;
                }
                out = out.iter().flat_map(|a| d.iter().map(move |b| a.iter().chain(b).copied().collect())).collect();
            }
            Some(out)
        }
        Node::Or(xs) => {
            let mut out = Vec::new();
            for x in xs {
                out.extend(bounded_dnf(x, limit, classify)?);
                if out.len() > limit {
                    return None;
                }
            }
            Some(out)
        }
        Node::Leaf => Some(vec![vec![f]]),
    }
}

fn classify_ltl(f: &Ltl) -> crate::normal::Node<'_, Ltl> {
    use crate::normal::Node;
    match f {
        Ltl::True => Node::And(&[]),
        Ltl::False => Node::Or(&[]),
        Ltl::And(xs) => Node::And(xs),
        Ltl::Or(xs) => Node::Or(xs),
        _ => Node::Leaf,
    }
}

fn classify_collapsed(c: &CollapsedNode) -> crate::normal::Node<'_, CollapsedNode> {
    use crate::normal::Node;
    match c {
        CollapsedNode::False => Node::Or(&[]),
        CollapsedNode::And(xs) => Node::And(xs),
        CollapsedNode::Or(xs) => Node::Or(xs),
        CollapsedNode::PurePem(_) | CollapsedNode::Leaf(_) => Node::Leaf,
    }
}

/// Propositional spine of a hoisted `Ltl` negation with maximal pure-PEM
/// subtrees collapsed into compact [`PemExpr`] trees so recorded-graph
/// checking never falls back to an exponential GPVW tableau for pure cycle
/// conditions when DNF exceeds `MAX_DISJUNCTS`.
pub(crate) enum CollapsedNode {
    False,
    PurePem(PemExpr),
    Leaf(Ltl),
    And(Vec<CollapsedNode>),
    Or(Vec<CollapsedNode>),
}

impl CollapsedNode {
    fn from_ltl(f: &Ltl) -> Self {
        if matches!(f, Ltl::False) {
            return CollapsedNode::False;
        }
        if let Some(pem) = leaf_pem_expr(f) {
            return CollapsedNode::PurePem(pem);
        }
        match f {
            Ltl::And(xs) => Self::from_and_children(xs.iter().map(Self::from_ltl)),
            Ltl::Or(xs) => Self::from_or_children(xs.iter().map(Self::from_ltl)),
            _ => CollapsedNode::Leaf(f.clone()),
        }
    }

    fn from_and_children(iter: impl IntoIterator<Item = Self>) -> Self {
        let mut children: Vec<CollapsedNode> = Vec::new();
        let mut pems: Vec<PemExpr> = Vec::new();
        for c in iter {
            match c {
                CollapsedNode::False => return CollapsedNode::False,
                CollapsedNode::And(ys) => {
                    for y in ys {
                        match y {
                            CollapsedNode::False => return CollapsedNode::False,
                            CollapsedNode::PurePem(p) => {
                                if p != PemExpr::True {
                                    pems.push(p);
                                }
                            }
                            other => children.push(other),
                        }
                    }
                }
                CollapsedNode::PurePem(p) => {
                    if p != PemExpr::True {
                        pems.push(p);
                    }
                }
                other => children.push(other),
            }
        }
        if !pems.is_empty() {
            children.push(CollapsedNode::PurePem(PemExpr::from_and(pems)));
        }
        match children.len() {
            0 => CollapsedNode::PurePem(PemExpr::True),
            1 => children.pop().expect("single child"),
            _ => CollapsedNode::And(children),
        }
    }

    fn from_or_children(iter: impl IntoIterator<Item = Self>) -> Self {
        let mut children: Vec<CollapsedNode> = Vec::new();
        let mut pem_slot: Option<usize> = None;
        let mut push_or = |c: CollapsedNode| -> bool {
            match c {
                CollapsedNode::False => {}
                CollapsedNode::PurePem(PemExpr::True) => return true,
                CollapsedNode::PurePem(next) => {
                    if let Some(idx) = pem_slot {
                        let CollapsedNode::PurePem(prev) = &mut children[idx] else {
                            unreachable!();
                        };
                        prev.push_or(next);
                    } else {
                        pem_slot = Some(children.len());
                        children.push(CollapsedNode::PurePem(next));
                    }
                }
                other => children.push(other),
            }
            false
        };
        for c in iter {
            match c {
                CollapsedNode::Or(ys) => {
                    for y in ys {
                        if push_or(y) {
                            return CollapsedNode::PurePem(PemExpr::True);
                        }
                    }
                }
                other => {
                    if push_or(other) {
                        return CollapsedNode::PurePem(PemExpr::True);
                    }
                }
            }
        }
        match children.len() {
            0 => CollapsedNode::False,
            1 => children.pop().expect("single child"),
            _ => CollapsedNode::Or(children),
        }
    }

    fn contains_pem(&self) -> bool {
        match self {
            CollapsedNode::PurePem(_) => true,
            CollapsedNode::False | CollapsedNode::Leaf(_) => false,
            CollapsedNode::And(xs) | CollapsedNode::Or(xs) => xs.iter().any(Self::contains_pem),
        }
    }

    fn has_pem_under_or(&self) -> bool {
        match self {
            CollapsedNode::False | CollapsedNode::PurePem(_) | CollapsedNode::Leaf(_) => false,
            CollapsedNode::And(xs) => xs.iter().any(Self::has_pem_under_or),
            CollapsedNode::Or(xs) => xs.iter().any(Self::contains_pem),
        }
    }

    /// Soundly prune state-propositional leaves provably unsatisfiable on `g`,
    /// collapsing dead `Or` branches before streaming.
    pub(crate) fn prune_for_graph(self, g: &CsrView<'_>) -> Self {
        match self {
            CollapsedNode::False | CollapsedNode::PurePem(_) => self,
            CollapsedNode::Leaf(f) => {
                if leaf_unsatisfiable_on_graph(&f, g) {
                    CollapsedNode::False
                } else {
                    CollapsedNode::Leaf(f)
                }
            }
            CollapsedNode::And(xs) => Self::from_and_children(xs.into_iter().map(|x| x.prune_for_graph(g))),
            CollapsedNode::Or(xs) => Self::from_or_children(xs.into_iter().map(|x| x.prune_for_graph(g))),
        }
    }

    /// Materialize all DNF rows if the collapsed tree produces at most
    /// `MAX_DISJUNCTS` rows; returns `None` when streaming is required.
    pub(crate) fn try_materialize(&self) -> Option<Vec<Disjunct>> {
        if matches!(self, CollapsedNode::False) {
            return Some(Vec::new());
        }
        let rows = bounded_dnf(self, MAX_DISJUNCTS, &classify_collapsed)?;
        Some(rows.into_iter().map(|row| disjunct_from_collapsed(&row)).collect())
    }

    /// Reconstruct `Ltl` for a subtree guaranteed to contain no `PurePem`s.
    fn non_pem_to_ltl(&self) -> Ltl {
        match self {
            CollapsedNode::False => Ltl::False,
            CollapsedNode::Leaf(f) => f.clone(),
            CollapsedNode::And(xs) => Ltl::And(xs.iter().map(Self::non_pem_to_ltl).collect()),
            CollapsedNode::Or(xs) => Ltl::Or(xs.iter().map(Self::non_pem_to_ltl).collect()),
            CollapsedNode::PurePem(_) => unreachable!("non_pem_to_ltl called on PurePem"),
        }
    }
}

fn state_propositional(f: &Ltl) -> bool {
    match f {
        Ltl::True | Ltl::False | Ltl::State(_) => true,
        Ltl::Action(_) | Ltl::Always(_) | Ltl::Eventually(_) => false,
        Ltl::Not(x) => state_propositional(x),
        Ltl::And(xs) | Ltl::Or(xs) => xs.iter().all(state_propositional),
    }
}

fn eval_state_prop(f: &Ltl, state: &Bits) -> bool {
    match f {
        Ltl::True => true,
        Ltl::False => false,
        Ltl::State(i) => state.get(*i),
        Ltl::Not(x) => !eval_state_prop(x, state),
        Ltl::And(xs) => xs.iter().all(|x| eval_state_prop(x, state)),
        Ltl::Or(xs) => xs.iter().any(|x| eval_state_prop(x, state)),
        Ltl::Action(_) | Ltl::Always(_) | Ltl::Eventually(_) => unreachable!("state_propositional"),
    }
}

/// Sound check: returns `true` only when `f` cannot hold on any behavior of `g`.
fn leaf_unsatisfiable_on_graph(f: &Ltl, g: &CsrView<'_>) -> bool {
    const MAX_INIT_SCAN: usize = 256;
    const MAX_PAT_SCAN: usize = 1024;
    match f {
        Ltl::False => true,
        _ if state_propositional(f) => g.init().len() <= MAX_INIT_SCAN && g.init().iter().all(|&s0| !eval_state_prop(f, g.state_bits(s0))),
        Ltl::Always(inner) if state_propositional(inner) => {
            g.init().len() <= MAX_INIT_SCAN && g.init().iter().all(|&s0| !eval_state_prop(inner, g.state_bits(s0)))
        }
        Ltl::Eventually(inner) if state_propositional(inner) => {
            g.state_pats().len() <= MAX_PAT_SCAN && g.state_pats().iter().all(|b| !eval_state_prop(inner, b))
        }
        _ => false,
    }
}

fn leaf_pem_expr(f: &Ltl) -> Option<PemExpr> {
    match f {
        Ltl::True => Some(PemExpr::True),
        Ltl::Always(y) => match &**y {
            Ltl::Eventually(x) if propositional(x) => {
                let body = F::nnf(x, false);
                let leaf = if body.contains_action() { PemLeaf::AeAction(body) } else { PemLeaf::AeState(body) };
                Some(PemExpr::Leaf(leaf))
            }
            _ => None,
        },
        Ltl::Eventually(y) => match &**y {
            Ltl::Always(x) if propositional(x) => Some(PemExpr::Leaf(PemLeaf::Ea(F::nnf(x, false)))),
            _ => None,
        },
        _ => None,
    }
}

fn collapsed_conjuncts<'a>(c: &'a CollapsedNode, out: &mut Vec<&'a CollapsedNode>) {
    match c {
        CollapsedNode::And(xs) => xs.iter().for_each(|x| collapsed_conjuncts(x, out)),
        _ => out.push(c),
    }
}

fn disjunct_from_parts(pems: &[&PemExpr], rest_nodes: &[&Ltl]) -> Disjunct {
    let mut d = Disjunct::default();
    if !pems.is_empty() {
        let combined = PemExpr::from_and(pems.iter().map(|&p| p.clone()).collect());
        if combined != PemExpr::True {
            d.pem = Some(combined);
        }
    }
    let mut rest: Vec<Ltl> = rest_nodes.iter().map(|&f| f.clone()).collect();
    d.rest = match rest.len() {
        0 => None,
        1 => rest.pop(),
        _ => Some(Ltl::And(rest)),
    };
    d
}

fn disjunct_from_collapsed(row: &[&CollapsedNode]) -> Disjunct {
    let mut pems = Vec::new();
    let mut rest = Vec::new();
    for &item in row {
        match item {
            CollapsedNode::PurePem(pem) => pems.push(pem),
            CollapsedNode::Leaf(f) => rest.push(f),
            CollapsedNode::False | CollapsedNode::And(_) | CollapsedNode::Or(_) => {
                unreachable!("collapsed DNF row contains only leaves and PurePems")
            }
        }
    }
    disjunct_from_parts(&pems, &rest)
}

fn disjunct_from_top_level(row: &[&CollapsedNode]) -> Disjunct {
    let mut d = Disjunct::default();
    let mut pems = Vec::new();
    let mut rest = Vec::new();
    for &item in row {
        match item {
            CollapsedNode::PurePem(pem) => pems.push(pem.clone()),
            other => rest.push(other.non_pem_to_ltl()),
        }
    }
    if !pems.is_empty() {
        let combined = PemExpr::from_and(pems);
        if combined != PemExpr::True {
            d.pem = Some(combined);
        }
    }
    d.rest = match rest.len() {
        0 => None,
        1 => rest.pop(),
        _ => Some(Ltl::And(rest)),
    };
    d
}

enum StreamUndo<'a> {
    Push,
    Pop(&'a CollapsedNode),
}

struct StreamFrame<'a> {
    items: &'a [CollapsedNode],
    next_idx: usize,
    saved_undo_len: usize,
    saved_pems_len: usize,
    saved_leaves_len: usize,
}

/// Iterative lazy DNF row streamer over a [`CollapsedNode`], holding `O(|node|)`
/// state and keeping every `PurePem` strictly separated from `Disjunct::rest`.
pub(crate) struct CollapsedRowIter<'a> {
    pending: Vec<&'a CollapsedNode>,
    undo: Vec<StreamUndo<'a>>,
    row_pems: Vec<&'a PemExpr>,
    row_leaves: Vec<&'a Ltl>,
    frames: Vec<StreamFrame<'a>>,
    need_backtrack: bool,
    done: bool,
}

impl<'a> CollapsedRowIter<'a> {
    pub(crate) fn new(root: &'a CollapsedNode) -> Self {
        Self {
            pending: vec![root],
            undo: Vec::new(),
            row_pems: Vec::new(),
            row_leaves: Vec::new(),
            frames: Vec::new(),
            need_backtrack: false,
            done: false,
        }
    }

    fn backtrack(&mut self) -> bool {
        while let Some(frame) = self.frames.last_mut() {
            while self.undo.len() > frame.saved_undo_len {
                match self.undo.pop().expect("undo entry") {
                    StreamUndo::Push => {
                        self.pending.pop();
                    }
                    StreamUndo::Pop(node) => {
                        self.pending.push(node);
                    }
                }
            }
            self.row_pems.truncate(frame.saved_pems_len);
            self.row_leaves.truncate(frame.saved_leaves_len);
            if frame.next_idx < frame.items.len() {
                let next = &frame.items[frame.next_idx];
                frame.next_idx += 1;
                self.pending.push(next);
                self.undo.push(StreamUndo::Push);
                return true;
            }
            self.frames.pop();
        }
        self.done = true;
        false
    }

    fn next_row(&mut self, budget: &mut CheckBudget) -> Result<Option<Disjunct>, Exhausted> {
        if self.done {
            return Ok(None);
        }
        if self.need_backtrack {
            self.need_backtrack = false;
            if !self.backtrack() {
                return Ok(None);
            }
        }
        while let Some(node) = self.pending.pop() {
            self.undo.push(StreamUndo::Pop(node));
            budget.charge_steps(1).map_err(|_| Exhausted::Limit)?;
            match node {
                CollapsedNode::False => {
                    if !self.backtrack() {
                        return Ok(None);
                    }
                }
                CollapsedNode::PurePem(pem) => self.row_pems.push(pem),
                CollapsedNode::Leaf(f) => self.row_leaves.push(f),
                CollapsedNode::And(xs) => {
                    for x in xs.iter().rev() {
                        self.pending.push(x);
                        self.undo.push(StreamUndo::Push);
                    }
                }
                CollapsedNode::Or(xs) => match xs.as_slice() {
                    [] => {
                        if !self.backtrack() {
                            return Ok(None);
                        }
                    }
                    [only] => {
                        self.pending.push(only);
                        self.undo.push(StreamUndo::Push);
                    }
                    many => {
                        self.frames.push(StreamFrame {
                            items: many,
                            next_idx: 1,
                            saved_undo_len: self.undo.len(),
                            saved_pems_len: self.row_pems.len(),
                            saved_leaves_len: self.row_leaves.len(),
                        });
                        self.pending.push(&many[0]);
                        self.undo.push(StreamUndo::Push);
                    }
                },
            }
        }
        budget.charge_steps(STREAM_ROW_STEP_COST).map_err(|_| Exhausted::Limit)?;
        self.need_backtrack = true;
        Ok(Some(disjunct_from_parts(&self.row_pems, &self.row_leaves)))
    }

    /// Collect up to `max_rows` disjuncts in exact left-to-right order,
    /// returning `(rows, hit_limit)` so any prefix collected before hitting
    /// the budget can still be searched for an earlier counterexample.
    pub(crate) fn next_batch(&mut self, max_rows: usize, budget: &mut CheckBudget) -> (Vec<Disjunct>, bool) {
        let mut out = Vec::with_capacity(max_rows);
        while out.len() < max_rows {
            match self.next_row(budget) {
                Ok(Some(d)) => out.push(d),
                Ok(None) => return (out, false),
                Err(_) => return (out, true),
            }
        }
        (out, false)
    }
}

/// The conditions and the rest of the conjunction `c`.
fn disjunct(c: &[&Ltl]) -> Disjunct {
    let mut d = Disjunct::default();
    let mut rest = Vec::new();
    for &f in c {
        match condition(f) {
            Some((true, cond)) => d.recur.push(cond),
            Some((false, cond)) => d.persist.push(cond),
            None => rest.push(f.clone()),
        }
    }
    d.rest = match rest.len() {
        0 => None,
        1 => rest.pop(),
        _ => Some(Ltl::And(rest)),
    };
    d
}

/// `f` (in NNF) as a recurrence (`(true, x)` for `[]<>x`) or persistence
/// condition (`(false, x)` for `<>[]x`), if `x` is propositional.
fn condition(f: &Ltl) -> Option<(bool, Condition)> {
    match f {
        Ltl::Always(y) => match &**y {
            Ltl::Eventually(x) if propositional(x) => Some((true, Condition((**x).clone()))),
            _ => None,
        },
        Ltl::Eventually(y) => match &**y {
            Ltl::Always(x) if propositional(x) => Some((false, Condition((**x).clone()))),
            _ => None,
        },
        _ => None,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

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
    fn conditions_and_rest() {
        // ¬(<>[]a /\ <>[]b => []<>c) = <>[]a /\ <>[]b /\ <>[]¬c.
        let prop = Ltl::Or(vec![not(Ltl::And(vec![ev(al(st(0))), ev(al(st(1)))])), al(ev(st(2)))]);
        let d = split_negation(&prop);
        assert_eq!(d.len(), 1);
        assert_eq!((d[0].recur.len(), d[0].persist.len()), (0, 3));
        assert!(d[0].rest.is_none());
        let (s, e) = (Bits::from_u64(0b011), Bits::new());
        assert!(d[0].persist[0].holds(&s, &e) && d[0].persist[1].holds(&s, &e) && d[0].persist[2].holds(&s, &e));
        // ¬([]<>a \/ (b ~> c)) = <>[]¬a /\ <>(b /\ []¬c): a persistence and
        // a rest; ¬(<>[]a /\ <>b) = []<>¬a \/ []¬b: two disjuncts.
        let leads = al(Ltl::Or(vec![not(st(1)), ev(st(2))]));
        let prop = Ltl::Or(vec![al(ev(st(0))), leads]);
        let d = split_negation(&prop);
        assert_eq!(d.len(), 1);
        assert_eq!((d[0].recur.len(), d[0].persist.len()), (0, 1));
        assert!(d[0].rest.is_some());
        let prop = Ltl::And(vec![ev(al(st(0))), ev(st(1))]);
        let d = split_negation(&prop);
        assert_eq!(d.len(), 2);
        assert_eq!((d[0].recur.len(), d[0].persist.len(), d[0].rest.is_none()), (1, 0, true));
        assert_eq!((d[1].recur.len(), d[1].persist.len(), d[1].rest.is_some()), (0, 0, true));
        // ¬TRUE: no disjunct; ¬FALSE: one without conditions or rest.
        assert!(split_negation(&Ltl::True).is_empty());
        let d = split_negation(&Ltl::False);
        assert!(d.len() == 1 && d[0].recur.is_empty() && d[0].persist.is_empty() && d[0].rest.is_none());
    }

    #[test]
    fn too_many_disjuncts_are_not_distributed() {
        // The negation of a disjunction of 7 conjunctions of two is a
        // conjunction of 7 disjunctions of two: 2^7 disjuncts if
        // distributed; one disjunct of 7 conjuncts instead.
        let prop = Ltl::Or((0..7).map(|i| Ltl::And(vec![ev(st(2 * i)), ev(st(2 * i + 1))])).collect());
        let d = split_negation(&prop);
        assert_eq!(d.len(), 1);
        assert!(d[0].rest.is_some());
    }

    #[test]
    fn tail_conditions_hoist_out_of_eventually_and_merge_in_or() {
        // `[]( \E k \in 0..7 : s_k => <>[]r_k )` (`bcastFolklore` ReliableChan):
        // negation `<>( /\ (s_k /\ []<>~r_k) )` hoists all 8 `[]<>~r_k` to top-level
        // recurrence conditions, leaving only `<>(s_0 /\ ... /\ s_7)` in `rest`.
        let prop = al(Ltl::Or((0..8).map(|k| Ltl::Or(vec![not(st(2 * k)), ev(al(st(2 * k + 1)))])).collect()));
        let d = split_negation(&prop);
        assert_eq!(d.len(), 1);
        assert_eq!((d[0].recur.len(), d[0].persist.len()), (8, 0));
        assert_eq!(d[0].rest, Some(ev(Ltl::And((0..8).map(|k| st(2 * k)).collect()))));

        // `\E k \in 0..11 : (<>[]a_k /\ <>[]b_k)`: negation is a 12-way conjunction
        // of `([]<>~a_k \/ []<>~b_k)`, each merged to `[]<>(~a_k \/ ~b_k)` so it
        // produces 1 disjunct of 12 recurrence conditions and no tableau.
        let prop = Ltl::Or((0..12).map(|k| Ltl::And(vec![ev(al(st(2 * k))), ev(al(st(2 * k + 1)))])).collect());
        let d = split_negation(&prop);
        assert_eq!(d.len(), 1);
        assert_eq!(d[0].recur.len(), 12);
        assert!(d[0].rest.is_none());
    }

    #[test]
    fn boxed_weak_fairness_is_tableau_free_persistence() {
        let wf = crate::Fairness { strong: false, enabled: 0, taken: 0 }.to_ltl();
        for prop in [wf.clone(), al(wf.clone()), al(al(wf))] {
            let d = split_negation(&prop);
            assert_eq!(d.len(), 1);
            assert!(d[0].recur.is_empty());
            assert_eq!(d[0].persist.len(), 1);
            assert!(d[0].rest.is_none());
            // Negated WF body holds iff `enabled /\ ~taken`.
            assert!(d[0].persist[0].holds(&Bits::from_u64(1), &Bits::from_u64(0)));
            assert!(!d[0].persist[0].holds(&Bits::from_u64(1), &Bits::from_u64(1)));
            assert!(!d[0].persist[0].holds(&Bits::from_u64(0), &Bits::from_u64(0)));
        }
    }

    #[test]
    fn grouped_distributive_dual_matches_distributed_tableau_and_lasso() {
        use crate::{check_lasso_csr_stats, CheckStats, Csr, Graph};

        for k in [5u32, 6, 7] {
            let all_bits = Bits::from_u64((1u64 << k) - 1);
            let none = Bits::new();
            // Two-state toggle graph with stuttering loops; action bits hold only on stutters.
            let g = Graph {
                init: vec![0],
                state_bits: vec![none.clone(), none.clone()],
                edges: vec![vec![(1, none.clone()), (0, all_bits.clone())], vec![(0, none.clone()), (1, all_bits.clone())]],
            };
            let csr = Csr::from_graph(&g);

            // `<>(\E i \in 0..k : [][A_i]_x)` vs `\E i \in 0..k : <>[][A_i]_x`.
            let grouped_dual = ev(Ltl::Or((0..k).map(|i| al(Ltl::Action(i))).collect()));
            let dist_dual = Ltl::Or((0..k).map(|i| ev(al(Ltl::Action(i)))).collect());
            let d_grouped = split_negation(&grouped_dual);
            assert_eq!(d_grouped.len(), 1);
            assert_eq!(d_grouped[0].recur.len(), k as usize);
            assert!(d_grouped[0].persist.is_empty());
            assert!(d_grouped[0].rest.is_none());

            let mut st_grouped = CheckStats::default();
            let mut st_dist = CheckStats::default();
            let res_grouped = check_lasso_csr_stats(&csr, &grouped_dual, &[], 1, &mut |_, e, _| e <= 8, &mut st_grouped)
                .expect("grouped dual must stay within bounded product budget");
            let res_dist = check_lasso_csr_stats(&csr, &dist_dual, &[], 1, &mut |_, e, _| e <= 8, &mut st_dist)
                .expect("distributed dual must stay within bounded product budget");
            assert!(res_grouped.is_err(), "toggle cycle without stutter violates <>(\\E i : [][A_i]_x)");
            assert_eq!(res_grouped, res_dist);
            assert_eq!(st_grouped.tableau_states, 1);
            assert_eq!(st_grouped.tableau_states, st_dist.tableau_states);
            assert_eq!(st_grouped.product_edges, st_dist.product_edges);

            // `[](\A i \in 0..k : <><<A_i>>_x)` vs `\A i \in 0..k : []<><<A_i>>_x`
            // (action bits false on non-stutter toggle cycle, true on stutters).
            let grouped_box = al(Ltl::And((0..k).map(|i| ev(Ltl::Action(i))).collect()));
            let dist_box = Ltl::And((0..k).map(|i| al(ev(Ltl::Action(i)))).collect());
            let d_box = split_negation(&grouped_box);
            assert_eq!(d_box.len(), k as usize);
            assert!(d_box.iter().all(|d| d.recur.is_empty() && d.persist.len() == 1 && d.rest.is_none()));

            let mut st_box_g = CheckStats::default();
            let mut st_box_d = CheckStats::default();
            let res_box_g = check_lasso_csr_stats(&csr, &grouped_box, &[], 1, &mut |_, e, _| e <= 8, &mut st_box_g)
                .expect("grouped [](\\A : <>A) must stay within bounded product budget");
            let res_box_d = check_lasso_csr_stats(&csr, &dist_box, &[], 1, &mut |_, e, _| e <= 8, &mut st_box_d)
                .expect("distributed \\A : []<>A must stay within bounded product budget");
            assert!(res_box_g.is_err());
            assert_eq!(res_box_g, res_box_d);
            assert_eq!(st_box_g.tableau_states, st_box_d.tableau_states);
            assert_eq!(st_box_g.product_edges, st_box_d.product_edges);
        }
    }

    #[test]
    fn recorded_compact_pem_checks_wf24_hold_and_viol_with_separate_fairness() {
        use crate::{check_lasso_csr_stats, CheckStats, Csr, Fairness, Graph};

        for &k in if cfg!(miri) { &[7u32][..] } else { &[7u32, 24][..] } {
            let wf = |i: u32| Fairness { strong: false, enabled: i, taken: i }.to_ltl();
            let prop = Ltl::Or((0..k).map(|i| al(Ltl::And(vec![wf(2 * i), wf(2 * i + 1)]))).collect());
            let d = split_negation(&prop);
            assert_eq!(d.len(), 1, "k={k} must collapse into 1 compact disjunct");
            assert!(d[0].rest.is_none(), "k={k} must not send pure PEMs to GPVW tableau");
            assert!(d[0].pem.is_some(), "k={k} must carry compact PemExpr");

            // Two-state toggle graph with stutters.
            // Even atoms (2*i) = A(i): enabled in state 0, taken on 0 -> 1.
            // Odd atoms (2*i+1) = B(i): enabled in state 1, taken on 1 -> 0.
            // Atom `next_atom = 2*k`: Next enabled in both states, taken on 0->1 and 1->0 (not stutters).
            let next_atom = 2 * k;
            let mut even_mask = 0u64;
            let mut odd_mask = 0u64;
            for i in 0..k {
                even_mask |= 1u64 << (2 * i);
                odd_mask |= 1u64 << (2 * i + 1);
            }
            let next_bit = 1u64 << next_atom;
            let s0_bits = Bits::from_u64(even_mask | next_bit);
            let s1_bits = Bits::from_u64(odd_mask | next_bit);
            let e01_bits = Bits::from_u64(even_mask | next_bit);
            let e10_bits = Bits::from_u64(odd_mask | next_bit);
            let none = Bits::new();
            let g = Graph {
                init: vec![0],
                state_bits: vec![s0_bits, s1_bits],
                edges: vec![vec![(1, e01_bits), (0, none.clone())], vec![(0, e10_bits), (1, none)]],
            };
            let csr = Csr::from_graph(&g);

            // 1. SpecViol (no fairness): stuttering at state 0 violates Prop within tight guard cap.
            let mut calls = 0usize;
            let mut st_viol = CheckStats::default();
            let res_viol = check_lasso_csr_stats(
                &csr,
                &prop,
                &[],
                1,
                &mut |_, e, _| {
                    calls += 1;
                    calls <= 32 && e <= 8
                },
                &mut st_viol,
            )
            .expect("recorded SpecViol must stay within tight guard cap");
            assert!(res_viol.is_err(), "k={k} SpecViol must report violation");
            assert_eq!(st_viol.tableau_states, 1);
            assert_eq!(st_viol.product_edges, 4);

            // 2. SpecHold (separate WF(Next)): rules out stuttering, leaving only 0 <-> 1 where all WFs hold.
            let fair = [Fairness { strong: false, enabled: next_atom, taken: next_atom }];
            let mut hold_calls = 0usize;
            let mut st_hold = CheckStats::default();
            let res_hold = check_lasso_csr_stats(
                &csr,
                &prop,
                &fair,
                1,
                &mut |_, e, _| {
                    hold_calls += 1;
                    hold_calls <= 32 && e <= 8
                },
                &mut st_hold,
            )
            .expect("recorded SpecHold must stay within tight guard cap");
            assert_eq!(res_hold, Ok(()), "k={k} SpecHold with separate WF(Next) must hold");
            assert_eq!(st_hold.tableau_states, 1);
            assert_eq!(st_hold.product_edges, 4);
        }
    }

    #[test]
    fn mixed_fallback_preserves_all_disjuncts_across_threshold() {
        use crate::{check_lasso_csr_stats, eval_lasso, CheckStats, Csr, Fairness, Graph};

        // Two-state toggle graph with stutters, no fairness:
        // state atom 0: x \in {0,1} (always true)
        // state atom 1: ENABLED FALSE (always false) -> WF_x(FALSE) holds everywhere
        // state atom 2: ENABLED Next (always true); action atom 0: <<Next>>_x (true on 0->1, 1->0; false on stutter)
        // On initial stuttering loop (state 0 -> state 0), WF_x(Next) is the SOLE failing obligation.
        let s_bits = Bits::from_u64((1 << 0) | (1 << 2));
        let next_act = Bits::from_u64(1 << 0);
        let stutter_act = Bits::new();
        let g_toggle = Graph {
            init: vec![0],
            state_bits: vec![s_bits.clone(), s_bits.clone()],
            edges: vec![vec![(1, next_act.clone()), (0, stutter_act.clone())], vec![(0, next_act), (1, stutter_act.clone())]],
        };
        let csr_toggle = Csr::from_graph(&g_toggle);

        let wf_false = Fairness { strong: false, enabled: 1, taken: 1 }.to_ltl();
        let wf_next = Fairness { strong: false, enabled: 2, taken: 0 }.to_ltl();
        let inv_true = st(0);

        // Miri tests below-threshold (`k = 3`, 8 rows) and above-threshold (`k = 7`, streamed)
        // to stay fast; native runs exact boundary `[6, 7]` (64 vs 128 rows).
        let ks: &[usize] = if cfg!(miri) { &[3, 7] } else { &[6, 7] };

        for &k in ks {
            for failing_pos in 0..3 {
                let mut terms = vec![wf_false.clone(), inv_true.clone()];
                terms.insert(failing_pos, wf_next.clone());
                let group = al(Ltl::And(terms));
                let prop = Ltl::Or(vec![group; k]);

                // Verify the initial stuttering loop truly violates `prop`.
                assert!(
                    !eval_lasso(&prop, std::slice::from_ref(&s_bits), std::slice::from_ref(&stutter_act), 0),
                    "k={k}, failing_pos={failing_pos}: stuttering loop must violate action-containing prop"
                );
                let mut st_stats = CheckStats::default();
                let res = check_lasso_csr_stats(&csr_toggle, &prop, &[], 1, &mut |_, _, _| true, &mut st_stats)
                    .expect("toggle mixed fallback must stay within budget");
                let lasso = res.expect_err(&format!("k={k}, failing_pos={failing_pos}: mixed fallback must not drop failing WF disjunct"));
                let states: Vec<&Bits> = lasso.prefix.iter().chain(&lasso.cycle).map(|&(s, _)| &g_toggle.state_bits[s as usize]).collect();
                let steps: Vec<&Bits> =
                    lasso.prefix.iter().chain(&lasso.cycle).map(|&(s, e)| &g_toggle.edges[s as usize][e as usize].1).collect();
                assert!(!eval_lasso(&prop, &states, &steps, lasso.prefix.len()));
            }
        }

        // Action-free counterpart on a 1-state stuttering graph:
        // state atom 0 = true, state atom 1 = false.
        let one_bits = Bits::from_u64(1 << 0);
        let g_one = Graph { init: vec![0], state_bits: vec![one_bits.clone()], edges: vec![vec![(0, stutter_act.clone())]] };
        let csr_one = Csr::from_graph(&g_one);

        let pem_hold = al(ev(st(0)));
        let pem_fail = al(ev(st(1)));
        let non_pem_hold = st(0);

        for &k in ks {
            for failing_pos in 0..3 {
                let mut terms = vec![pem_hold.clone(), non_pem_hold.clone()];
                terms.insert(failing_pos, pem_fail.clone());
                let group = al(Ltl::And(terms));
                let prop = Ltl::Or(vec![group; k]);

                assert!(
                    !eval_lasso(&prop, std::slice::from_ref(&one_bits), std::slice::from_ref(&stutter_act), 0),
                    "k={k}, failing_pos={failing_pos}: 1-state loop must violate action-free prop"
                );
                let mut st_stats = CheckStats::default();
                let res = check_lasso_csr_stats(&csr_one, &prop, &[], 1, &mut |_, _, _| true, &mut st_stats)
                    .expect("action-free mixed fallback must stay within budget");
                assert!(res.is_err(), "k={k}, failing_pos={failing_pos}: action-free mixed fallback must not drop failing disjunct");
            }
        }
    }
}
