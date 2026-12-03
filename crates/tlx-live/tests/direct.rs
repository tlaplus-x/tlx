//! Differential and edge-case tests of the direct single-state product search
//! against the reference `Product::build` path (`check_lasso_csr_stats` versus
//! `check_lasso_csr_stats_reference`).

mod common;

use std::sync::Arc;

use common::*;
use tlx_live::{
    check_lasso_csr_stats, check_lasso_csr_stats_reference, Bits, CheckStats, Csr, Fairness, Graph, Ids, Lasso, Ltl, SliceBuf, Stutter,
};
use tlx_testkit::XorShift64Star as Rng;

/// `(violated, stats, counterexample)` of one run of either path.
type Run = (bool, CheckStats, Option<Lasso>);

fn run(c: &Csr, prop: &Ltl, fair: &[Fairness], threads: usize, direct: bool) -> Run {
    let mut st = CheckStats::default();
    let within = &mut |_, _, _| true;
    let r = if direct {
        check_lasso_csr_stats(c, prop, fair, threads, within, &mut st)
    } else {
        check_lasso_csr_stats_reference(c, prop, fair, threads, within, &mut st)
    }
    .expect("no memory limit");
    match r {
        Ok(()) => (false, st, None),
        Err(l) => (true, st, Some(l)),
    }
}

/// Both paths agree on the verdict and the product shape, and the direct
/// counterexample (with one and with four workers) is a valid fair violation
/// of `g`.
fn agrees(g: &Graph, c: &Csr, prop: &Ltl, fair: &[Fairness], label: &str) {
    let (violated, st, l) = run(c, prop, fair, 1, true);
    let (want, ref_st, _) = run(c, prop, fair, 1, false);
    assert_eq!(violated, want, "{label}: verdict");
    assert_eq!(
        (st.product_nodes, st.product_edges, st.parts, st.tableau_states, st.waiting_states),
        (ref_st.product_nodes, ref_st.product_edges, ref_st.parts, ref_st.tableau_states, ref_st.waiting_states),
        "{label}: product shape"
    );
    if let Some(l) = &l {
        assert!(lasso_error(g, prop, fair, l).is_none(), "{label}: invalid counterexample {l:?}\n{prop:?}\n{fair:?}");
    }
    let (parallel, _, pl) = run(c, prop, fair, 4, true);
    assert_eq!(parallel, violated, "{label}: four workers");
    assert_eq!(pl, l, "{label}: the result does not depend on the worker count");
}

fn mapped(c: &Csr) -> Csr {
    let tgt = c.tgt.as_slice().to_vec();
    let edge_pat: Vec<u8> = (0..c.edge_pat.len()).map(|i| c.edge_pat.get(i) as u8).collect();
    let state_pat: Vec<u8> = (0..c.state_pat.len()).map(|i| c.state_pat.get(i) as u8).collect();
    Csr {
        init: c.init.clone(),
        off: c.off.clone(),
        tgt: SliceBuf::mapped(Arc::new(tgt)),
        edge_pat: Ids::U8(SliceBuf::mapped(Arc::new(edge_pat))),
        state_pat: Ids::U8(SliceBuf::mapped(Arc::new(state_pat))),
        state_pats: c.state_pats.clone(),
        action_pats: c.action_pats.clone(),
        stutter: c.stutter,
    }
}

fn intern(pats: &mut Vec<Bits>, b: &Bits) -> u32 {
    match pats.iter().position(|p| p == b) {
        Some(i) => i as u32,
        None => {
            pats.push(b.clone());
            pats.len() as u32 - 1
        }
    }
}

/// The CSR of `g` with the trailing stuttering self-loop of every state below
/// `sinks` kept implicit (states `>= sinks` are partial-search sinks without
/// one).
fn implicit_csr(g: &Graph, sinks: u32) -> Csr {
    let mut c = Csr { init: g.init.clone(), ..Csr::default() };
    c.off.push(0);
    let mut pat = None;
    for (s, es) in g.edges.iter().enumerate() {
        let implicit = (s as u32) < sinks;
        let explicit = if implicit { es.len() - 1 } else { es.len() };
        if implicit {
            let (t, bits) = &es[explicit];
            assert_eq!(*t, s as u32, "a trailing stuttering self-loop");
            let id = intern(&mut c.action_pats, bits);
            assert_eq!(*pat.get_or_insert(id), id, "one implicit stuttering pattern");
        }
        let sp = intern(&mut c.state_pats, &g.state_bits[s]);
        c.state_pat.push(sp);
        for (t, bits) in &es[..explicit] {
            c.tgt.push(*t);
            let ep = intern(&mut c.action_pats, bits);
            c.edge_pat.push(ep);
        }
        c.off.push(c.tgt.len());
    }
    c.stutter = Stutter::Implicit { nodes: sinks, pat: pat.expect("some implicit stuttering step") };
    c
}

#[test]
fn random_graphs_match_the_reference_product() {
    let mut r = Rng::new(0x0ddc_0ffe_e1ec_7a11);
    let cases = if cfg!(miri) { 40 } else { 2000 };
    let (mut violations, mut direct_parts) = (0, 0);
    for case in 0..cases {
        let g = random_graph(&mut r);
        let prop = random_formula(&mut r, 3);
        let fair = random_fairness(&mut r);
        let c = Csr::from_graph(&g);
        let label = format!("case {case}\n{g:?}\n{prop:?}\n{fair:?}");
        agrees(&g, &c, &prop, &fair, &label);
        agrees(&g, &mapped(&c), &prop, &fair, &format!("mapped {label}"));
        let (violated, st, _) = run(&c, &prop, &fair, 1, true);
        direct_parts += usize::from(st.tableau_states == st.parts && st.waiting_states == 0);
        violations += usize::from(violated);
    }
    eprintln!("{cases} random graphs, {violations} violations, {direct_parts} with direct single-state parts");
    assert!(violations > cases / 10 && violations < cases * 9 / 10);
    assert!(direct_parts > cases / 10, "the random matrix must reach the direct path");
}

/// A behavior graph with a reachable part where `P` recurs on every fair
/// behavior, plus an unreachable `P`-free cycle that is fair on its own.
///
/// State atoms: 0 = `P`, 1 = `ENABLED A`, 2 = `ENABLED B`, 3 = `ENABLED C`,
/// 4 = `Q`. Action atoms: 0 = `A`, 1 = `B`, 2 = `C`.
fn keyed_graph() -> Graph {
    Graph {
        init: vec![0],
        state_bits: vec![
            Bits::from_u64(0b000110), // 0: ENABLED A, ENABLED B
            Bits::from_u64(0b000001), // 1: P
            Bits::from_u64(0b001000), // 2: ENABLED C
            Bits::from_u64(0b000001), // 3: P
            Bits::from_u64(0b010010), // 4: Q (unreachable), ENABLED A
            Bits::from_u64(0b000010), // 5: ENABLED A
        ],
        edges: vec![
            vec![(1, Bits::from_u64(0b001)), (2, Bits::from_u64(0b010)), (0, Bits::new())],
            vec![(0, Bits::from_u64(0b001)), (1, Bits::new())],
            vec![(3, Bits::from_u64(0b100)), (2, Bits::new())],
            vec![(3, Bits::new())],
            vec![(5, Bits::from_u64(0b001)), (4, Bits::new())],
            vec![(4, Bits::from_u64(0b001)), (5, Bits::new())],
        ],
    }
}

#[test]
fn handcrafted_formulas_match_the_reference_product() {
    let g = keyed_graph();
    let fair = [wf(1, 0), wf(3, 2)]; // ENABLED A / taken A and ENABLED C / taken C.
    let strong = [sf(1, 0), sf(3, 2)];
    let p = st(0);
    let q = st(4);
    let formulas: Vec<(&str, Ltl, bool)> = vec![
        ("<>P", eventually(p.clone()), false),
        ("[]<>P (unreachable P-free cycle)", always(eventually(p.clone())), false),
        ("<>[]P", eventually(always(p.clone())), true),
        ("[]<>P /\\ <>[]P", and(vec![always(eventually(p.clone())), eventually(always(p.clone()))]), true),
        ("[]<>P \\/ <>[]P", or(vec![always(eventually(p.clone())), eventually(always(p.clone()))]), false),
        ("<>Q (unreachable)", eventually(q.clone()), true),
        ("[]~Q (only unreachable)", always(not(q.clone())), false),
        ("[](P => <>Q)", leads_to(p.clone(), q.clone()), true),
        ("[](P => <>P)", leads_to(p.clone(), p.clone()), false),
        ("[]<>~P", always(eventually(not(p.clone()))), true),
    ];
    let heap = Csr::from_graph(&g);
    let file_backed = mapped(&heap);
    for (label, prop, violated) in formulas {
        agrees(&g, &heap, &prop, &fair, label);
        assert_eq!(run(&heap, &prop, &fair, 1, true).0, violated, "{label}");
        agrees(&g, &file_backed, &prop, &fair, &format!("mapped {label}"));
        agrees(&g, &heap, &prop, &strong, &format!("strong {label}"));
    }
    // Without fairness, stuttering at 0 violates `[]<>P`.
    let no_fair = always(eventually(p));
    assert!(run(&heap, &no_fair, &[], 1, true).0, "stuttering at 0");
    assert!(run(&heap, &no_fair, &[], 1, false).0);
}

#[test]
fn implicit_stutter_and_partial_search_sinks_match_explicit_csrs() {
    // A chain `0 -> 1 -> 2 -> 3 -> 4` whose last state is an unexpanded
    // partial-search sink. State atom 0 = `P` (never set), 1 = `ENABLED A`
    // (states 0..3); action atom 0 = `A` (the forward steps). `WF(A)` excludes
    // stuttering forever anywhere before the sink, and the sink has no step,
    // so the graph has no fair infinite behavior and `<>P` holds.
    let mut g = Graph {
        init: vec![0],
        state_bits: (0..5).map(|s| Bits::from_u64(if s < 4 { 0b10 } else { 0 })).collect(),
        edges: (0..4u32).map(|s| vec![(s + 1, Bits::from_u64(1)), (s, Bits::new())]).collect(),
    };
    g.edges.push(Vec::new());
    let explicit = Csr::from_graph(&g);
    let implicit = implicit_csr(&g, 4);
    assert!(matches!(implicit.stutter, Stutter::Implicit { nodes: 4, .. }));
    assert_eq!(implicit.degree(4), 0, "the partial-search sink has no implicit stutter");
    let fair = [wf(1, 0)];
    let prop = eventually(st(0));
    agrees(&g, &explicit, &prop, &fair, "explicit partial sink");
    agrees(&g, &implicit, &prop, &fair, "implicit partial sink");
    agrees(&g, &mapped(&implicit), &prop, &fair, "mapped implicit partial sink");
    assert!(!run(&explicit, &prop, &fair, 1, true).0, "no fair infinite behavior reaches the sink");

    // With a stuttering step at the last state, the behavior that reaches it
    // and stutters there is fair and violates `<>P`.
    let mut closed = g.clone();
    closed.edges[4].push((4, Bits::new()));
    let opened = Csr::from_graph(&closed);
    let opened_implicit = implicit_csr(&closed, 5);
    assert!(matches!(opened_implicit.stutter, Stutter::Implicit { nodes: 5, .. }));
    let (violated, _, lasso) = run(&opened, &prop, &fair, 1, true);
    assert!(violated, "stuttering at the last state away from state 0");
    assert!(lasso_error(&closed, &prop, &fair, lasso.as_ref().expect("a counterexample")).is_none());
    agrees(&closed, &opened, &prop, &fair, "explicit closed sink");
    agrees(&closed, &opened_implicit, &prop, &fair, "implicit closed sink");
}
