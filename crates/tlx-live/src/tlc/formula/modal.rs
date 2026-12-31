//! Negation normal form, boolean/idempotent simplification, and linear-time
//! distributive modal normalization for TLC liveness formulas (`F`).
//!
//! Applies the valid temporal identities `[](P /\ Q) = []P /\ []Q` (`All(And)`)
//! and `<>(P \/ Q) = <>P \/ <>Q` (`Even(Or)`) only when an action-containing
//! non-propositional group would otherwise be rejected by `check_action_forms`
//! and every resulting obligation is supported (action-free or a PEM cycle
//! check after existing `[][]`/`<><>` idempotence). Pure propositional cycle
//! bodies (`WF_v(A)`, `~WF_v(A)`, `[]<>A`, `<>[]A`) and action-free formulas
//! stay intact, and `All(Or)` / `Even(And)` are never distributed.
//!
//! Simplification runs in two linear passes (`O(|F|)` total visits even on
//! deeply nested chains like `G_k = [](G_{k-1} /\ WF_k)`): Pass 1 folds
//! boolean constants, collapses idempotent modalities, and computes per-node
//! [`Summary`] flags bottom-up without flattening nested junction vectors;
//! Pass 2 flattens junctions and pushes eligible `All`/`Even` wrappers down
//! into a single flat output vector top-down, visiting each node once.

use super::{ACTION_LEVEL, F, STATE_LEVEL, TEMPORAL_LEVEL};
use crate::Ltl;

/// Zero-overhead visit counter hook (`NoopVisit` in release, `usize` in tests)
/// used to assert `O(|F|)` node visits on nested distributive chains.
trait Visit {
    fn tick(&mut self);
}

struct NoopVisit;

impl Visit for NoopVisit {
    #[inline]
    fn tick(&mut self) {}
}

/// Bottom-up per-node summary computed in `O(|F|)` during Pass 1 of
/// [`F::simplify`] so distributive eligibility is decided in `O(1)` without
/// subtree rescans.
#[derive(Clone, Copy, Debug)]
struct Summary {
    /// Highest level in this node (`0`, `STATE_LEVEL`, `ACTION_LEVEL`, or `TEMPORAL_LEVEL`).
    level: u8,
    /// Whether this node contains any action literal (`F::contains_action`).
    has_action: bool,
    /// Whether this node is `F::All(body)` with `body.level() < TEMPORAL_LEVEL`.
    is_prop_all: bool,
    /// Whether this node is `F::Even(body)` with `body.level() < TEMPORAL_LEVEL`.
    is_prop_even: bool,
    /// Whether wrapping this node in `F::All` (with `[][] -> []` idempotence)
    /// produces a supported formula (action-free, an `All(Even(prop))` PEM,
    /// or an `And` of such nodes).
    all_supported: bool,
    /// Whether wrapping this node in `F::Even` (with `<><> -> <>` idempotence)
    /// produces a supported formula (action-free, an `Even(All(prop))` PEM,
    /// or an `Or` of such nodes).
    even_supported: bool,
}

impl Summary {
    const BOOL: Self =
        Self { level: 0, has_action: false, is_prop_all: false, is_prop_even: false, all_supported: true, even_supported: true };

    const fn lit(action: bool) -> Self {
        Self {
            level: if action { ACTION_LEVEL } else { STATE_LEVEL },
            has_action: action,
            is_prop_all: false,
            is_prop_even: false,
            all_supported: !action,
            even_supported: !action,
        }
    }
}

/// Intermediate tree produced by Pass 1 before Pass 2 flattens junctions and
/// emits distributed `All`/`Even` groups in one linear top-down pass.
enum Folded {
    Bool(bool),
    Lit { action: bool, atom: u32, pos: bool },
    And(Vec<Folded>),
    Or(Vec<Folded>),
    All { inner: Box<Folded>, distribute: bool },
    Even { inner: Box<Folded>, distribute: bool },
}

/// Append the NNF translation of `f` (under polarity `neg`) directly into
/// `out`, flattening nested junctions of kind `conj` in linear time.
fn nnf_into_junction(f: &Ltl, neg: bool, conj: bool, out: &mut Vec<F>) {
    match f {
        Ltl::Not(g) => nnf_into_junction(g, !neg, conj, out),
        Ltl::And(gs) if neg != conj => {
            for g in gs {
                nnf_into_junction(g, neg, conj, out);
            }
        }
        Ltl::Or(gs) if neg == conj => {
            for g in gs {
                nnf_into_junction(g, neg, conj, out);
            }
        }
        _ => out.push(F::nnf(f, neg)),
    }
}

fn fold_junction(conj: bool, xs: Vec<F>, visits: &mut impl Visit) -> (Folded, Summary) {
    let mut out = Vec::with_capacity(xs.len());
    let mut level = 0u8;
    let mut has_action = false;
    let mut all_supported = true;
    let mut even_supported = true;
    let mut first_summary = None;

    for x in xs {
        let (y, ys) = fold_summary(x, visits);
        match y {
            Folded::Bool(b) if b != conj => return (Folded::Bool(b), Summary::BOOL),
            Folded::Bool(_) => {}
            y => {
                if first_summary.is_none() {
                    first_summary = Some(ys);
                }
                level = level.max(ys.level);
                has_action |= ys.has_action;
                all_supported &= ys.all_supported;
                even_supported &= ys.even_supported;
                out.push(y);
            }
        }
    }

    match out.len() {
        0 => (Folded::Bool(conj), Summary::BOOL),
        1 => (out.pop().unwrap(), first_summary.expect("single surviving junction child")),
        _ => {
            let summary = Summary {
                level,
                has_action,
                is_prop_all: false,
                is_prop_even: false,
                all_supported: if conj { all_supported } else { !has_action },
                even_supported: if conj { !has_action } else { even_supported },
            };
            (if conj { Folded::And(out) } else { Folded::Or(out) }, summary)
        }
    }
}

fn fold_summary(f: F, visits: &mut impl Visit) -> (Folded, Summary) {
    visits.tick();
    match f {
        F::Bool(b) => (Folded::Bool(b), Summary::BOOL),
        F::Lit { action, atom, pos } => (Folded::Lit { action, atom, pos }, Summary::lit(action)),
        F::And(xs) => fold_junction(true, xs, visits),
        F::Or(xs) => fold_junction(false, xs, visits),
        F::All(x) => {
            let (y, ys) = fold_summary(*x, visits);
            match y {
                Folded::All { .. } => (y, ys),
                Folded::And(_) if ys.has_action && ys.level == TEMPORAL_LEVEL && ys.all_supported => {
                    let summary = Summary {
                        level: TEMPORAL_LEVEL,
                        has_action: true,
                        is_prop_all: false,
                        is_prop_even: false,
                        all_supported: true,
                        even_supported: false,
                    };
                    (Folded::All { inner: Box::new(y), distribute: true }, summary)
                }
                other => {
                    let summary = Summary {
                        level: TEMPORAL_LEVEL,
                        has_action: ys.has_action,
                        is_prop_all: ys.level < TEMPORAL_LEVEL,
                        is_prop_even: false,
                        all_supported: !ys.has_action || ys.is_prop_even,
                        even_supported: !ys.has_action || ys.level < TEMPORAL_LEVEL,
                    };
                    (Folded::All { inner: Box::new(other), distribute: false }, summary)
                }
            }
        }
        F::Even(x) => {
            let (y, ys) = fold_summary(*x, visits);
            match y {
                Folded::Even { .. } => (y, ys),
                Folded::Or(_) if ys.has_action && ys.level == TEMPORAL_LEVEL && ys.even_supported => {
                    let summary = Summary {
                        level: TEMPORAL_LEVEL,
                        has_action: true,
                        is_prop_all: false,
                        is_prop_even: false,
                        all_supported: false,
                        even_supported: true,
                    };
                    (Folded::Even { inner: Box::new(y), distribute: true }, summary)
                }
                other => {
                    let summary = Summary {
                        level: TEMPORAL_LEVEL,
                        has_action: ys.has_action,
                        is_prop_all: false,
                        is_prop_even: ys.level < TEMPORAL_LEVEL,
                        all_supported: !ys.has_action || ys.level < TEMPORAL_LEVEL,
                        even_supported: !ys.has_action || ys.is_prop_all,
                    };
                    (Folded::Even { inner: Box::new(other), distribute: false }, summary)
                }
            }
        }
    }
}

fn emit_and(node: Folded, wrap_all: bool, out: &mut Vec<F>, visits: &mut impl Visit) {
    match node {
        Folded::And(xs) => {
            visits.tick();
            for x in xs {
                emit_and(x, wrap_all, out, visits);
            }
        }
        Folded::All { inner, distribute: true } => {
            visits.tick();
            emit_and(*inner, true, out, visits);
        }
        Folded::All { inner, distribute: false } => {
            visits.tick();
            out.push(F::All(Box::new(emit(*inner, visits))));
        }
        other => {
            let f = emit(other, visits);
            if wrap_all {
                out.push(F::All(Box::new(f)));
            } else {
                out.push(f);
            }
        }
    }
}

fn emit_or(node: Folded, wrap_even: bool, out: &mut Vec<F>, visits: &mut impl Visit) {
    match node {
        Folded::Or(xs) => {
            visits.tick();
            for x in xs {
                emit_or(x, wrap_even, out, visits);
            }
        }
        Folded::Even { inner, distribute: true } => {
            visits.tick();
            emit_or(*inner, true, out, visits);
        }
        Folded::Even { inner, distribute: false } => {
            visits.tick();
            out.push(F::Even(Box::new(emit(*inner, visits))));
        }
        other => {
            let f = emit(other, visits);
            if wrap_even {
                out.push(F::Even(Box::new(f)));
            } else {
                out.push(f);
            }
        }
    }
}

fn emit(node: Folded, visits: &mut impl Visit) -> F {
    visits.tick();
    match node {
        Folded::Bool(b) => F::Bool(b),
        Folded::Lit { action, atom, pos } => F::Lit { action, atom, pos },
        Folded::And(xs) => {
            let mut out = Vec::with_capacity(xs.len());
            for x in xs {
                emit_and(x, false, &mut out, visits);
            }
            debug_assert!(out.len() >= 2, "simplified F::And must have at least two conjuncts");
            F::And(out)
        }
        Folded::Or(xs) => {
            let mut out = Vec::with_capacity(xs.len());
            for x in xs {
                emit_or(x, false, &mut out, visits);
            }
            debug_assert!(out.len() >= 2, "simplified F::Or must have at least two disjuncts");
            F::Or(out)
        }
        Folded::All { inner, distribute: true } => {
            let mut out = Vec::new();
            emit_and(*inner, true, &mut out, visits);
            debug_assert!(out.len() >= 2, "distributed All(And) must have at least two conjuncts");
            F::And(out)
        }
        Folded::All { inner, distribute: false } => F::All(Box::new(emit(*inner, visits))),
        Folded::Even { inner, distribute: true } => {
            let mut out = Vec::new();
            emit_or(*inner, true, &mut out, visits);
            debug_assert!(out.len() >= 2, "distributed Even(Or) must have at least two disjuncts");
            F::Or(out)
        }
        Folded::Even { inner, distribute: false } => F::Even(Box::new(emit(*inner, visits))),
    }
}

fn simplify_inner(f: F, visits: &mut impl Visit) -> (F, Summary) {
    let (folded, summary) = fold_summary(f, visits);
    (emit(folded, visits), summary)
}

impl F {
    /// Negation normal form of `f` (negated if `neg`): TLC's `pushNeg`.
    pub(crate) fn nnf(f: &Ltl, neg: bool) -> F {
        match f {
            Ltl::True => F::Bool(!neg),
            Ltl::False => F::Bool(neg),
            Ltl::State(a) => F::Lit { action: false, atom: *a, pos: !neg },
            Ltl::Action(a) => F::Lit { action: true, atom: *a, pos: !neg },
            Ltl::Not(g) => F::nnf(g, !neg),
            Ltl::And(gs) => {
                let conj = !neg;
                let mut out = Vec::with_capacity(gs.len());
                for g in gs {
                    nnf_into_junction(g, neg, conj, &mut out);
                }
                if conj {
                    F::And(out)
                } else {
                    F::Or(out)
                }
            }
            Ltl::Or(gs) => {
                let conj = neg;
                let mut out = Vec::with_capacity(gs.len());
                for g in gs {
                    nnf_into_junction(g, neg, conj, &mut out);
                }
                if conj {
                    F::And(out)
                } else {
                    F::Or(out)
                }
            }
            Ltl::Always(g) => {
                let b = Box::new(F::nnf(g, neg));
                if neg {
                    F::Even(b)
                } else {
                    F::All(b)
                }
            }
            Ltl::Eventually(g) => {
                let b = Box::new(F::nnf(g, neg));
                if neg {
                    F::All(b)
                } else {
                    F::Even(b)
                }
            }
        }
    }

    /// TLC's `simplify` plus targeted linear-time distributive modal
    /// normalization: flattens and folds boolean constants in `And` / `Or`
    /// (`LNConj.simplify` / `LNDisj.simplify`, where empty `And` is `TRUE` and
    /// empty `Or` is `FALSE`), collapses idempotent `[][]` / `<><>`, and
    /// distributes action-containing non-propositional `All(And(..))` /
    /// `Even(Or(..))` groups when every resulting obligation is supported.
    pub(in crate::tlc) fn simplify(self) -> F {
        simplify_inner(self, &mut NoopVisit).0
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::tlc::formula::{check_action_forms, is_pem};

    impl Visit for usize {
        fn tick(&mut self) {
            *self += 1;
        }
    }

    fn count_nodes(f: &F) -> usize {
        match f {
            F::Bool(_) | F::Lit { .. } => 1,
            F::All(x) | F::Even(x) => 1 + count_nodes(x),
            F::And(xs) | F::Or(xs) => 1 + xs.iter().map(count_nodes).sum::<usize>(),
        }
    }

    fn assert_summary_exact(f: &F, s: Summary) {
        assert_eq!(s.level, f.level(), "level mismatch for {f:?}");
        assert_eq!(s.has_action, f.contains_action(), "has_action mismatch for {f:?}");
        let want_prop_all = matches!(f, F::All(b) if b.level() < TEMPORAL_LEVEL);
        let want_prop_even = matches!(f, F::Even(b) if b.level() < TEMPORAL_LEVEL);
        assert_eq!(s.is_prop_all, want_prop_all, "is_prop_all mismatch for {f:?}");
        assert_eq!(s.is_prop_even, want_prop_even, "is_prop_even mismatch for {f:?}");

        // Wrapping `f` in `All` (with idempotence) and distributing across `And`:
        let wrap_all = |x: &F| match x {
            F::All(_) => x.clone(),
            other => F::All(Box::new(other.clone())),
        };
        let want_all = match f {
            F::And(xs) => xs.iter().all(|c| {
                let w = wrap_all(c);
                !w.contains_action() || is_pem(&w)
            }),
            other => {
                let w = wrap_all(other);
                check_action_forms(&w).is_ok()
            }
        };
        assert_eq!(s.all_supported, want_all, "all_supported mismatch for {f:?}");

        let wrap_even = |x: &F| match x {
            F::Even(_) => x.clone(),
            other => F::Even(Box::new(other.clone())),
        };
        let want_even = match f {
            F::Or(xs) => xs.iter().all(|c| {
                let w = wrap_even(c);
                !w.contains_action() || is_pem(&w)
            }),
            other => {
                let w = wrap_even(other);
                check_action_forms(&w).is_ok()
            }
        };
        assert_eq!(s.even_supported, want_even, "even_supported mismatch for {f:?}");
    }

    #[test]
    fn summary_invariants_hold_exhaustively_on_small_formulas() {
        let base = [
            Ltl::True,
            Ltl::False,
            Ltl::State(0),
            Ltl::Action(0),
            crate::Fairness { strong: false, enabled: 0, taken: 0 }.to_ltl(),
            crate::Fairness { strong: true, enabled: 0, taken: 0 }.to_ltl(),
            Ltl::And(Vec::new()),
            Ltl::Or(Vec::new()),
        ];
        let mut all = base.to_vec();
        let mut layer = base.to_vec();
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
        for f in &all {
            for neg in [false, true] {
                let mut visits = 0usize;
                let nnf = F::nnf(f, neg);
                let n = count_nodes(&nnf);
                let (simp, sum) = simplify_inner(nnf, &mut visits);
                assert!(visits <= 2 * n, "expected <= 2 * {n} visits, got {visits} for {f:?}");
                assert_summary_exact(&simp, sum);
            }
        }
    }

    #[test]
    fn nested_distributive_chains_visit_nodes_linearly() {
        let wf = |i: u32| crate::Fairness { strong: false, enabled: i, taken: i }.to_ltl();
        let box_act = |i: u32| Ltl::Always(Box::new(Ltl::Action(i)));
        let k = if cfg!(miri) { 32u32 } else { 256u32 };

        for left_nested in [true, false] {
            // `G1 == [](WF(0) /\ WF(1))`, `G_{i} == [](G_{i-1} /\ WF(i))` (and right-nested dual).
            let mut wf_chain = wf(0);
            for i in 1..k {
                let pair = if left_nested { vec![wf_chain, wf(i)] } else { vec![wf(i), wf_chain] };
                wf_chain = Ltl::Always(Box::new(Ltl::And(pair)));
            }
            let nnf = F::nnf(&wf_chain, true);
            let nodes = count_nodes(&nnf);
            let mut visits = 0usize;
            let (simp, _) = simplify_inner(nnf, &mut visits);
            assert!(visits <= 2 * nodes, "nested [](.. /\\ WF) (left={left_nested}) visited {visits} nodes for input size {nodes}");
            match &simp {
                F::Or(xs) => assert_eq!(xs.len(), k as usize),
                other => panic!("expected flat Or of {k} negated WFs, got {other:?}"),
            }

            // Dual: `H1 == <>([][A(0)]_x \/ [][A(1)]_x)`, `H_{i} == <>(H_{i-1} \/ [][A(i)]_x)`.
            let mut dual_chain = box_act(0);
            for i in 1..k {
                let pair = if left_nested { vec![dual_chain, box_act(i)] } else { vec![box_act(i), dual_chain] };
                dual_chain = Ltl::Eventually(Box::new(Ltl::Or(pair)));
            }
            let nnf = F::nnf(&dual_chain, true);
            let nodes = count_nodes(&nnf);
            let mut visits = 0usize;
            let (simp, _) = simplify_inner(nnf, &mut visits);
            assert!(visits <= 2 * nodes, "nested <>(.. \\/ [][]A) (left={left_nested}) visited {visits} nodes for input size {nodes}");
            match &simp {
                F::And(xs) => assert_eq!(xs.len(), k as usize),
                other => panic!("expected flat And of {k} []<>~A obligations, got {other:?}"),
            }
        }
    }
}
