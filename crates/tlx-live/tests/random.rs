//! Randomized cross-check of `check_lasso` against brute-force lasso enumeration.

use crate::common::*;
use tlx_live::{check_lasso, Bits, Graph, Ltl};

use tlx_testkit::XorShift64Star as Rng;

// Brute-force lasso enumeration is exponential in the bound and takes over
// an hour under Miri even with a handful of cases. `hand.rs` runs the same
// `check_lasso` vs brute-force cross-check exhaustively on small graphs, and
// the two algorithm-agreement tests below still run under Miri.
#[cfg_attr(miri, ignore)]
#[test]
fn agrees_with_brute_force() {
    let mut r = Rng::new(0x9e37_79b9_7f4a_7c15);
    let cases = 5000;
    let (mut violations, mut beyond_bound) = (0, 0);
    for case in 0..cases {
        let g = random_graph(&mut r);
        let prop = random_formula(&mut r, 3);
        let fair = random_fairness(&mut r);
        let got = check_lasso(&g, &prop, &fair).expect("random case stays within budget");
        let brute = brute_force(&g, &prop, &fair, 7);
        match (&got, &brute) {
            (Ok(()), None) => {}
            (Err(l), _) => {
                if let Some(e) = lasso_error(&g, &prop, &fair, l) {
                    panic!("case {case}: invalid counterexample {l:?}: {e}\n{g:?}\n{prop:?}\n{fair:?}");
                }
                violations += 1;
                if brute.is_none() {
                    beyond_bound += 1;
                }
            }
            (Ok(()), Some(l)) => {
                panic!("case {case}: missed violation {l:?}\n{g:?}\n{prop:?}\n{fair:?}");
            }
        }
    }
    eprintln!("{cases} cases, {violations} violations ({beyond_bound} beyond brute-force bound)");
    assert!(violations > cases / 10 && violations < cases * 9 / 10);
}

/// TLC's algorithm (`check_concrete`) on a graph with one state per node
/// (no VIEW/SYMMETRY) agrees with `check_lasso`.
#[test]
fn tlc_algorithm_agrees_without_view() {
    use tlx_live::{check_concrete, Conc, Event, Expand, Expansion, Lasso, Succ};
    struct Ex<'a>(&'a Graph);
    impl Expand for Ex<'_> {
        type Error = String;
        fn expand(&mut self, from: u32, idx: u32) -> Result<Expansion, String> {
            Ok(expansion(self.0, self.0.edges[from as usize][idx as usize].0))
        }
    }
    fn expansion(g: &Graph, s: u32) -> Expansion {
        let succ = g.edges[s as usize]
            .iter()
            .enumerate()
            .map(|(i, (t, b))| Succ { node: *t, idx: i as u32, bits: g.state_bits[*t as usize].clone(), step: b.clone(), label: i as u32 })
            .collect();
        Expansion { conc: s, bits: g.state_bits[s as usize].clone(), succ }
    }
    let mut r = Rng::new(0x2545_f491_4f6c_dd1d);
    let cases = if cfg!(miri) { 40 } else { 5000 };
    let mut violations = 0;
    for case in 0..cases {
        let mut g = random_graph(&mut r);
        // TLC keeps one of parallel steps; in a state graph they have the
        // same action bits anyway.
        for es in &mut g.edges {
            let mut seen = Vec::new();
            es.retain(|(t, _)| {
                let new = !seen.contains(t);
                seen.push(*t);
                new
            });
        }
        let prop = random_formula(&mut r, 3);
        let fair = random_fairness(&mut r);
        // The events of a BFS from the initial states.
        let mut events: Vec<Event> = Vec::new();
        let mut order: Vec<u32> = Vec::new();
        for &s in &g.init {
            if !order.contains(&s) {
                order.push(s);
                events.push(Event::Init { node: s, conc: s, bits: g.state_bits[s as usize].clone() });
            }
        }
        let mut i = 0;
        while i < order.len() {
            let s = order[i];
            for (t, _) in &g.edges[s as usize] {
                if !order.contains(t) {
                    order.push(*t);
                }
            }
            events.push(Event::Next { node: s, exp: expansion(&g, s) });
            i += 1;
        }
        let want = check_lasso(&g, &prop, &fair).expect("random case stays within budget");
        let got = check_concrete(&events, &mut Ex(&g), &prop, &fair).expect("no expansion errors");
        match (&want, &got) {
            (Ok(()), Ok(())) => {}
            (Err(_), Err(l)) => {
                violations += 1;
                // The concrete state of each position is the node's state.
                for s in l.prefix.iter().chain(&l.cycle) {
                    let conc = match s.conc {
                        Conc::State(c) => c,
                        Conc::Succ { from, idx } => g.edges[from as usize][idx as usize].0,
                    };
                    assert_eq!(conc, s.node, "case {case}: concrete state of {s:?}");
                }
                let l = Lasso {
                    prefix: l.prefix.iter().map(|s| (s.node, s.label)).collect(),
                    cycle: l.cycle.iter().map(|s| (s.node, s.label)).collect(),
                };
                if let Some(e) = lasso_error(&g, &prop, &fair, &l) {
                    panic!("case {case}: invalid counterexample {l:?}: {e}\n{g:?}\n{prop:?}\n{fair:?}");
                }
            }
            _ => panic!("case {case}: check_lasso {want:?}, TLC algorithm {got:?}\n{g:?}\n{prop:?}\n{fair:?}"),
        }
    }
    eprintln!("{cases} cases, {violations} violations");
    assert!(violations > cases / 10 && violations < cases * 9 / 10);
}

/// The CSR form of a graph with its states renumbered and its bits interned
/// (as the graph recorded during the search, whose states are numbered by
/// the worker that expanded them) gives the same verdict and a valid
/// counterexample, renumbered. Renumbering can change which valid lasso the
/// direct single-state search reports (its Tarjan roots are graph states in
/// id order), so the strict "same counterexample under renumbering" check
/// runs on the reference `Product::build` path, whose product nodes are in
/// BFS order.
#[test]
fn csr_relabeled_agrees() {
    use tlx_live::{check_lasso_csr, check_lasso_csr_stats_reference, CheckStats, Csr, Lasso};
    let mut r = Rng::new(0x2545_f491_4f6c_dd1d);
    let intern = |pats: &mut Vec<Bits>, b: &Bits| -> u32 {
        let key = format!("{b:?}");
        match pats.iter().position(|p| format!("{p:?}") == key) {
            Some(i) => i as u32,
            None => {
                pats.push(b.clone());
                pats.len() as u32 - 1
            }
        }
    };
    let cases = if cfg!(miri) { 40 } else { 3000 };
    let mut violations = 0;
    for case in 0..cases {
        let g = random_graph(&mut r);
        let prop = random_formula(&mut r, 3);
        let fair = random_fairness(&mut r);
        let n = g.edges.len();
        // A random permutation: state s becomes perm[s].
        let mut perm: Vec<u32> = (0..n as u32).collect();
        for i in (1..n).rev() {
            perm.swap(i, r.below(i as u64 + 1) as usize);
        }
        let mut inv = vec![0usize; n];
        for (s, &p) in perm.iter().enumerate() {
            inv[p as usize] = s;
        }
        let back = |v: Vec<(u32, u32)>| -> Vec<(u32, u32)> { v.into_iter().map(|(s, e)| (inv[s as usize] as u32, e)).collect() };
        let mut c = Csr { init: g.init.iter().map(|&s| perm[s as usize]).collect(), ..Csr::default() };
        c.off.push(0);
        for &s in &inv {
            let sp = intern(&mut c.state_pats, &g.state_bits[s]);
            c.state_pat.push(sp);
            for (t, b) in &g.edges[s] {
                c.tgt.push(perm[*t as usize]);
                let ep = intern(&mut c.action_pats, b);
                c.edge_pat.push(ep);
            }
            c.off.push(c.tgt.len());
        }
        let reference = |csr: &Csr| {
            let mut st = CheckStats::default();
            check_lasso_csr_stats_reference(csr, &prop, &fair, 1, &mut |_, _, _| true, &mut st).expect("no memory limit")
        };
        let want = check_lasso(&g, &prop, &fair).expect("random case stays within budget");
        // The reference product keeps the exact counterexample under relabeling.
        let ref_plain = reference(&Csr::from_graph(&g));
        assert_eq!(ref_plain.is_err(), want.is_err(), "case {case}: reference verdict\n{g:?}\n{prop:?}\n{fair:?}");
        let ref_relabeled = reference(&c).map_err(|l| Lasso { prefix: back(l.prefix), cycle: back(l.cycle) });
        assert_eq!(ref_relabeled, ref_plain, "case {case}: reference product under relabeling\n{g:?}\n{prop:?}\n{fair:?}");
        // Without renumbering, the direct search agrees exactly.
        let direct_plain = check_lasso_csr(&Csr::from_graph(&g), &prop, &fair).expect("random case stays within budget");
        assert_eq!(direct_plain, want, "case {case}: from_graph");
        // Renumbering only changes which valid counterexample the direct
        // search reports.
        let got = check_lasso_csr(&c, &prop, &fair)
            .expect("random case stays within budget")
            .map_err(|l| Lasso { prefix: back(l.prefix), cycle: back(l.cycle) });
        assert_eq!(got.is_err(), want.is_err(), "case {case}: relabeled verdict\n{g:?}\n{prop:?}\n{fair:?}");
        if let Err(l) = &got {
            assert!(lasso_error(&g, &prop, &fair, l).is_none(), "case {case}: invalid relabeled counterexample {l:?}");
        }
        violations += usize::from(want.is_err());

        // When every state shares one stuttering pattern at its trailing edge,
        // `Stutter::Implicit` must give the same verdict (and, like the
        // reference product, the exact same lasso under renumbering).
        let mut g_tail = g.clone();
        let common_stut = g_tail.edges[0][0].1.clone();
        for (s, es) in g_tail.edges.iter_mut().enumerate() {
            es.remove(0);
            es.push((s as u32, common_stut.clone()));
        }
        let mut ci = Csr { init: g_tail.init.iter().map(|&s| perm[s as usize]).collect(), ..Csr::default() };
        ci.off.push(0);
        let stut_pat = intern(&mut ci.action_pats, &common_stut);
        for &s in &inv {
            let sp = intern(&mut ci.state_pats, &g_tail.state_bits[s]);
            ci.state_pat.push(sp);
            let explicit_len = g_tail.edges[s].len() - 1;
            for (t, b) in &g_tail.edges[s][..explicit_len] {
                ci.tgt.push(perm[*t as usize]);
                let ep = intern(&mut ci.action_pats, b);
                ci.edge_pat.push(ep);
            }
            ci.off.push(ci.tgt.len());
        }
        ci.stutter = tlx_live::Stutter::Implicit { nodes: n as u32, pat: stut_pat };
        let want_tail = check_lasso(&g_tail, &prop, &fair).expect("random case stays within budget");
        let ref_tail_plain = reference(&Csr::from_graph(&g_tail));
        assert_eq!(ref_tail_plain.is_err(), want_tail.is_err(), "case {case}: implicit stutter reference verdict");
        let ref_tail = reference(&ci).map_err(|l| Lasso { prefix: back(l.prefix), cycle: back(l.cycle) });
        assert_eq!(ref_tail, ref_tail_plain, "case {case}: reference product with implicit stutter\n{g_tail:?}\n{prop:?}\n{fair:?}");
        let got_tail = check_lasso_csr(&ci, &prop, &fair)
            .expect("random case stays within budget")
            .map_err(|l| Lasso { prefix: back(l.prefix), cycle: back(l.cycle) });
        assert_eq!(got_tail.is_err(), want_tail.is_err(), "case {case}: implicit stutter verdict\n{g_tail:?}\n{prop:?}\n{fair:?}");
        if let Err(l) = &got_tail {
            assert!(lasso_error(&g_tail, &prop, &fair, l).is_none(), "case {case}: invalid implicit-stutter counterexample {l:?}");
        }
    }
    assert!(violations > cases / 10);
}

/// Exercise recurrence conjunctions deliberately (rare in a generic formula
/// generator): mixed state/action bodies, constants, and both fairness kinds.
#[cfg_attr(miri, ignore)]
#[test]
fn recurrence_conjunctions_agree_with_lasso_enumeration() {
    let mut r = Rng::new(0xa129_f21d_326b_e503);
    for case in 0..500 {
        let g = random_graph(&mut r);
        let fair = random_fairness(&mut r);
        let bodies = vec![and(vec![st(0), not(act(0))]), or(vec![not(st(1)), act(1)]), if case % 5 == 0 { Ltl::True } else { st(2) }];
        let prop = not(and(bodies.into_iter().map(|b| always(eventually(b))).collect()));
        match check_lasso(&g, &prop, &fair).expect("random case stays within budget") {
            Err(l) => assert!(lasso_error(&g, &prop, &fair, &l).is_none(), "case {case}: {l:?}"),
            Ok(()) => assert!(brute_force(&g, &prop, &fair, 7).is_none(), "case {case}: missed violation"),
        }
    }
}

/// Conjunctions of properties: their negations have independent parts,
/// which several threads check at once with the same result as one, and
/// a valid counterexample.
#[test]
fn parts_on_threads_agree() {
    use tlx_live::{check_lasso_csr_stats, CheckStats, Csr};
    let mut r = Rng::new(0x5851_f42d_4c95_7f2d);
    let cases = if cfg!(miri) { 20 } else { 2000 };
    let (mut violations, mut parted) = (0, 0);
    for case in 0..cases {
        let g = random_graph(&mut r);
        let prop = and((0..3).map(|_| random_formula(&mut r, 3)).collect());
        let fair = random_fairness(&mut r);
        let c = Csr::from_graph(&g);
        let run = |threads| {
            let mut st = CheckStats::default();
            let l = check_lasso_csr_stats(&c, &prop, &fair, threads, &mut |_, _, _| true, &mut st).expect("no memory limit");
            (l, st.parts)
        };
        let (one, parts) = run(1);
        let (three, _) = run(3);
        assert_eq!(one, three, "case {case}\n{g:?}\n{prop:?}\n{fair:?}");
        parted += usize::from(parts > 1);
        if let Err(l) = &one {
            if let Some(e) = lasso_error(&g, &prop, &fair, l) {
                panic!("case {case}: invalid counterexample {l:?}: {e}\n{g:?}\n{prop:?}\n{fair:?}");
            }
            violations += 1;
        }
    }
    eprintln!("{cases} cases, {violations} violations, {parted} with several parts");
    assert!(parted > cases / 10 && violations > cases / 10);
}

/// `check_trace` on a simulated behavior (without VIEW/SYMMETRY) agrees on
/// verdict with `check_lasso` and brute-force lasso enumeration on the induced
/// behavior graph, and every returned counterexample is a valid fair violating
/// lasso whose concrete state indices match the trace.
#[test]
fn trace_product_agrees_with_lasso_and_brute_force() {
    use tlx_live::{check_trace, Conc, Lasso, TraceState};
    const STUTTER: u32 = u32::MAX;
    let mut r = Rng::new(0x7c3e_81a9_5d4b_2f01);
    let cases = if cfg!(miri) { 40 } else { 5000 };
    let (mut violations, mut with_revisit, mut with_branch_after_revisit) = (0, 0, 0);
    for case in 0..cases {
        let mut g = random_graph(&mut r);
        // Add extra non-stuttering edges on multi-state graphs so random walks
        // frequently revisit earlier states and branch afterward (`A -> B -> A -> C`).
        let n = g.edges.len() as u32;
        if n > 1 {
            for (s, es) in g.edges.iter_mut().enumerate() {
                for _ in 0..=r.below(2) {
                    let mut t = r.below(u64::from(n - 1)) as u32;
                    if t >= s as u32 {
                        t += 1;
                    }
                    es.push((t, Bits::from_u64(r.below(1 << ACTION_ATOMS))));
                }
            }
        }
        // Without VIEW/SYMMETRY, action predicates depend only on `(s, t)`:
        // keep one edge per target (index 0 stays the stuttering self-loop).
        for es in &mut g.edges {
            let mut seen = Vec::new();
            es.retain(|(t, _)| {
                let new = !seen.contains(t);
                seen.push(*t);
                new
            });
        }
        let prop = random_formula(&mut r, 3);
        let fair = random_fairness(&mut r);

        let target_len = 1 + r.below(12) as usize;
        let mut node_map: Vec<Option<u32>> = vec![None; g.edges.len()];
        let mut cur = g.init[0];
        let mut cur_u = 0u32;
        node_map[cur as usize] = Some(0);
        let mut g_trace = Graph {
            init: vec![0],
            state_bits: vec![g.state_bits[cur as usize].clone()],
            edges: vec![vec![(0, g.edges[cur as usize][0].1.clone())]],
        };
        let mut trace = vec![TraceState {
            node: 0,
            conc: 0,
            bits: g.state_bits[cur as usize].clone(),
            stutter: g.edges[cur as usize][0].1.clone(),
            step: Bits::new(),
            label: STUTTER,
        }];
        let mut revisited = false;
        let mut branched_after_revisit = false;
        for pos in 1..target_len {
            let non_stut = &g.edges[cur as usize][1..];
            if non_stut.is_empty() {
                break;
            }
            let revisit_idxs: Vec<usize> = non_stut.iter().enumerate().filter_map(|(i, (t, _))| node_map[*t as usize].map(|_| i)).collect();
            let choice = if !revisit_idxs.is_empty() && r.chance(1, 2) {
                revisit_idxs[r.below(revisit_idxs.len() as u64) as usize]
            } else {
                r.below(non_stut.len() as u64) as usize
            };
            let (next_orig, step_bits) = &non_stut[choice];
            let next_u = match node_map[*next_orig as usize] {
                Some(u) => {
                    revisited = true;
                    u
                }
                None => {
                    if revisited {
                        branched_after_revisit = true;
                    }
                    let u = g_trace.state_bits.len() as u32;
                    node_map[*next_orig as usize] = Some(u);
                    g_trace.state_bits.push(g.state_bits[*next_orig as usize].clone());
                    g_trace.edges.push(vec![(u, g.edges[*next_orig as usize][0].1.clone())]);
                    u
                }
            };
            let edge_idx = match g_trace.edges[cur_u as usize].iter().position(|(t, _)| *t == next_u) {
                Some(i) => i as u32,
                None => {
                    let i = g_trace.edges[cur_u as usize].len() as u32;
                    g_trace.edges[cur_u as usize].push((next_u, step_bits.clone()));
                    i
                }
            };
            trace.push(TraceState {
                node: next_u,
                conc: pos as u32,
                bits: g.state_bits[*next_orig as usize].clone(),
                stutter: g.edges[*next_orig as usize][0].1.clone(),
                step: step_bits.clone(),
                label: edge_idx,
            });
            cur = *next_orig;
            cur_u = next_u;
        }
        with_revisit += usize::from(revisited);
        with_branch_after_revisit += usize::from(branched_after_revisit);

        let want = check_lasso(&g_trace, &prop, &fair).expect("random trace stays within budget");
        let got = check_trace(&trace, &prop, &fair).expect("random trace stays within budget");
        match (&want, &got) {
            (Ok(()), None) => {
                if !cfg!(miri) {
                    if let Some(l) = brute_force(&g_trace, &prop, &fair, 7) {
                        panic!("case {case}: missed violation {l:?}\ntrace={trace:?}\ng_trace={g_trace:?}\n{prop:?}\n{fair:?}");
                    }
                }
            }
            (Err(_), Some(cl)) => {
                violations += 1;
                let map_step = |s: &tlx_live::CStep| -> (u32, u32) {
                    let Conc::State(idx) = s.conc else {
                        panic!("case {case}: expected Conc::State, got {:?}", s.conc);
                    };
                    let ts = trace.get(idx as usize).unwrap_or_else(|| panic!("case {case}: out-of-range conc {idx}"));
                    assert_eq!(ts.node, s.node, "case {case}: concrete state {idx} has node {}, expected {}", ts.node, s.node);
                    let edge = if s.label == STUTTER { 0 } else { s.label };
                    (s.node, edge)
                };
                let mapped = Lasso { prefix: cl.prefix.iter().map(map_step).collect(), cycle: cl.cycle.iter().map(map_step).collect() };
                if let Some(e) = lasso_error(&g_trace, &prop, &fair, &mapped) {
                    panic!(
                        "case {case}: invalid trace counterexample {cl:?} -> {mapped:?}: {e}\ntrace={trace:?}\ng_trace={g_trace:?}\n{prop:?}\n{fair:?}"
                    );
                }
            }
            _ => panic!("case {case}: check_lasso {want:?}, check_trace {got:?}\ntrace={trace:?}\ng_trace={g_trace:?}\n{prop:?}\n{fair:?}"),
        }
    }
    eprintln!("{cases} cases, {violations} violations, {with_revisit} revisits, {with_branch_after_revisit} branch-after-revisit");
    assert!(violations > cases / 10 && violations < cases * 9 / 10);
    assert!(with_revisit > cases / 4);
    if !cfg!(miri) {
        assert!(with_branch_after_revisit > cases / 20);
    }
}
