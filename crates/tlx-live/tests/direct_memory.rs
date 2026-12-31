//! The direct single-state search reads a file-backed CSR in place, so it
//! makes no `Product` copies of the retained edges: its peak allocation is the
//! reachability bitset plus the graph-sized SCC search arrays, and it fits a
//! live-heap budget of that size that `Product::build` exceeds (HARNESS-11).
//!
//! This module installs a `GlobalAlloc` wrapper that records the live-heap
//! high-water mark synchronously on every allocation, reallocation and
//! deallocation while `measure` is active on the calling thread (gated by a
//! `const`-initialized thread-local flag so concurrent tests in the shared
//! `integration` binary do not perturb the measurement), so the peak covers
//! the whole single-threaded call (including `Search`'s arrays and Tarjan's
//! node list) and is reproducible without a sampling thread.

use std::alloc::{GlobalAlloc, Layout, System};
use std::cell::Cell;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::{Arc, Mutex};

use tlx_live::{
    check_lasso_csr_stats, check_lasso_csr_stats_reference, check_size, eval_lasso, schedule_checks, schedule_solution_checks, Bits,
    CheckStats, ConcreteChecker, ConcreteError, Csr, Event, Exhausted, Expand, Expansion, Fairness, Graph, Ids, Lasso, Ltl, Offsets,
    SliceBuf, Stutter, Succ,
};

/// The live heap and its high-water mark, recorded by [`PeakAlloc`] while
/// `MEASURING` is enabled on the calling thread.
static LIVE: AtomicUsize = AtomicUsize::new(0);
static PEAK: AtomicUsize = AtomicUsize::new(0);
static MEASURE_LOCK: Mutex<()> = Mutex::new(());

thread_local! {
    /// Zero-allocation `const` TLS flag gating `PeakAlloc` accounting to the
    /// thread currently inside `measure` (`CODE-12`).
    static MEASURING: Cell<bool> = const { Cell::new(false) };
}

struct PeakAlloc;

#[inline]
fn is_measuring() -> bool {
    MEASURING.try_with(Cell::get).unwrap_or(false)
}

#[inline]
fn grew(bytes: usize) {
    if is_measuring() {
        let live = LIVE.fetch_add(bytes, Ordering::Relaxed).saturating_add(bytes);
        PEAK.fetch_max(live, Ordering::Relaxed);
    }
}

#[inline]
fn shrank(bytes: usize) {
    if is_measuring() {
        let _ = LIVE.fetch_update(Ordering::Relaxed, Ordering::Relaxed, |v| Some(v.saturating_sub(bytes)));
    }
}

// SAFETY: every method delegates to `System` with the caller's original
// pointer and layout and only updates two atomics between the delegation, so
// the inner allocator's contract is unchanged; the accounting itself allocates
// nothing and cannot panic.
unsafe impl GlobalAlloc for PeakAlloc {
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        // SAFETY: `layout` is the caller's valid layout for the inner allocator.
        let ptr = unsafe { System.alloc(layout) };
        if !ptr.is_null() {
            grew(layout.size());
        }
        ptr
    }

    unsafe fn alloc_zeroed(&self, layout: Layout) -> *mut u8 {
        // SAFETY: `layout` is the caller's valid layout for the inner allocator.
        let ptr = unsafe { System.alloc_zeroed(layout) };
        if !ptr.is_null() {
            grew(layout.size());
        }
        ptr
    }

    unsafe fn dealloc(&self, ptr: *mut u8, layout: Layout) {
        shrank(layout.size());
        // SAFETY: the caller's deallocation contract gives a pointer returned by
        // this allocator for `layout`; it is not used afterwards.
        unsafe { System.dealloc(ptr, layout) };
    }

    unsafe fn realloc(&self, ptr: *mut u8, layout: Layout, new_size: usize) -> *mut u8 {
        // SAFETY: the caller's reallocation contract gives a pointer and layout
        // valid for `System` and a non-zero `new_size`.
        let new_ptr = unsafe { System.realloc(ptr, layout, new_size) };
        if !new_ptr.is_null() {
            if new_size >= layout.size() {
                grew(new_size - layout.size());
            } else {
                shrank(layout.size() - new_size);
            }
        }
        new_ptr
    }
}

#[global_allocator]
static GLOBAL: PeakAlloc = PeakAlloc;

fn live() -> usize {
    LIVE.load(Ordering::Relaxed)
}

/// Runs `f` and returns its value with the calling thread's live-heap
/// high-water mark during the call. An RAII guard disables `MEASURING` on
/// normal return or panic (`CODE-12`).
fn measure<R>(f: impl FnOnce() -> R) -> (R, usize) {
    let _lock = MEASURE_LOCK.lock().unwrap_or_else(|e| e.into_inner());
    struct Guard;
    impl Drop for Guard {
        fn drop(&mut self) {
            let _ = MEASURING.try_with(|c| c.set(false));
        }
    }
    LIVE.store(0, Ordering::Relaxed);
    PEAK.store(0, Ordering::Relaxed);
    MEASURING.with(|c| c.set(true));
    let _guard = Guard;
    let r = f();
    let peak = PEAK.load(Ordering::Relaxed);
    drop(_guard);
    (r, peak)
}

/// A star rooted at state 0: state 0 steps to every other state, and each
/// other state has `parallel` extra self-loops; every state also has an
/// implicit stuttering step. Every state is reachable, no SCC is non-trivial,
/// and Tarjan's stack stays two deep, so the search allocates only its
/// `n`-sized arrays (independent of the edge count).
fn star(n: usize, parallel: usize) -> Csr {
    let (mut off, mut tgt) = (Vec::with_capacity(n + 1), Vec::new());
    for s in 0..n {
        off.push(tgt.len());
        if s == 0 {
            tgt.extend((1..n).map(|t| t as u32));
        } else {
            tgt.extend(std::iter::repeat_n(s as u32, parallel));
        }
    }
    off.push(tgt.len());
    let edges = tgt.len();
    Csr {
        init: vec![0],
        off: Offsets::from(off),
        tgt: SliceBuf::mapped(Arc::new(tgt)),
        edge_pat: Ids::U8(SliceBuf::mapped(Arc::new(vec![0u8; edges]))),
        state_pat: Ids::U8(SliceBuf::mapped(Arc::new(vec![0u8; n]))),
        // Atom 0 (P) holds in every state: `<>[]P` holds and its negation,
        // `[]<>~P`, keeps every edge (a recurrence condition with no
        // persistence filter), so the reference product copies all of them.
        state_pats: vec![Bits::from_u64(1)],
        action_pats: vec![Bits::new()],
        stutter: Stutter::Implicit { nodes: n as u32, pat: 0 },
    }
}

type Outcome = Result<Result<(), Lasso>, Exhausted>;

/// Runs either path without a budget, measuring its peak live-heap growth.
fn peak(c: &Csr, prop: &Ltl, direct: bool) -> (Outcome, usize) {
    measure(|| {
        let mut st = CheckStats::default();
        if direct {
            check_lasso_csr_stats(c, prop, &[], 1, &mut |_, _, _| true, &mut st)
        } else {
            check_lasso_csr_stats_reference(c, prop, &[], 1, &mut |_, _, _| true, &mut st)
        }
    })
}

/// Runs either path under a live-heap budget of `limit` bytes over its
/// starting live heap: `(outcome, refused, peak)` where `refused` records that
/// a budget check declined an allocation.
fn budgeted(c: &Csr, prop: &Ltl, direct: bool, limit: usize) -> (Outcome, bool, usize) {
    let ((r, refused), peak) = measure(|| {
        let base = live();
        let mut refused = false;
        let mut st = CheckStats::default();
        let within = &mut |_, _, reserve: usize| {
            let ok = live().saturating_sub(base).saturating_add(reserve) <= limit;
            refused |= !ok;
            ok
        };
        let r = if direct {
            check_lasso_csr_stats(c, prop, &[], 1, within, &mut st)
        } else {
            check_lasso_csr_stats_reference(c, prop, &[], 1, within, &mut st)
        };
        (r, refused)
    });
    (r, refused, peak)
}

#[test]
#[cfg_attr(miri, ignore)]
fn direct_single_state_search_makes_no_product_edge_copies() {
    let n = 200_000usize;
    let prop = Ltl::Eventually(Box::new(Ltl::Always(Box::new(Ltl::State(0)))));

    // The direct peak is its graph-sized arrays (bitset, SCC arrays, the
    // search's live vector and Tarjan's node list), on both an edge-sparse and
    // an edge-dense star. The warm-up call pays one-time lazy initialization so
    // the two measured calls allocate identically.
    let sparse = star(n, 0);
    let dense = star(n, 3);
    let _ = peak(&sparse, &prop, true);
    let (sparse_direct, sparse_peak) = peak(&sparse, &prop, true);
    let (dense_direct, dense_peak) = peak(&dense, &prop, true);
    assert!(matches!(sparse_direct, Ok(Ok(()))), "P holds everywhere, so it holds infinitely often forever");
    assert!(matches!(dense_direct, Ok(Ok(()))));
    assert_eq!(sparse_peak, dense_peak, "edge density must not change the direct allocations");
    let direct_peak = sparse_peak;

    // A cap just above that measured high-water mark fits the direct search...
    let limit = direct_peak + 1_500_000;
    let (capped, refused, capped_peak) = budgeted(&sparse, &prop, true, limit);
    assert!(!refused, "the direct path must never exceed its own measured peak");
    assert!(matches!(capped, Ok(Ok(()))), "the direct path fits {limit} B");
    assert!(capped_peak <= limit, "direct peak {capped_peak} B against a {limit} B cap");

    // ...while the reference product's node and edge copies exceed it.
    let (reference, reference_refused, reference_peak) = budgeted(&sparse, &prop, false, limit);
    assert!(reference.is_err(), "Product::build's copies exceed the direct cap");
    assert!(reference_refused, "the reference path must stop at the budget");
    assert!(reference_peak > limit, "reference peak {reference_peak} B must exceed the {limit} B cap");

    // At a fixed node count, extra edges only grow the reference product: the
    // direct path allocates the same arrays and reads the extra edges in place.
    let (sparse_reference, sparse_reference_peak) = peak(&sparse, &prop, false);
    let (dense_reference, dense_reference_peak) = peak(&dense, &prop, false);
    assert!(matches!(sparse_reference, Ok(Ok(()))));
    assert!(matches!(dense_reference, Ok(Ok(()))));
    let extra_edges = 3 * (n - 1);
    assert!(
        dense_reference_peak > sparse_reference_peak + 2 * extra_edges,
        "reference peaks {sparse_reference_peak} -> {dense_reference_peak} B for {extra_edges} extra edges"
    );

    // A sparse one-state part under tightened and loosened live-heap caps:
    // only the initial state satisfies the tableau state's literal, but the
    // graph-sized arrays cover all `n` states. Each direct allocation is
    // declined in turn (10,000: the reachability bitset below its size;
    // 200,000: the graph-sized SCC arrays; 3,500,000: the prefix tree after
    // the SCC search found the counterexample; 4,500,000: the cycle-walk BFS
    // scratch after prefix succeeded), and the materialized product still
    // returns the same lasso, so raising the cap cannot turn a found
    // counterexample into `Exhausted`.
    let mut only_root = star(n, 0);
    let mut state_pat = vec![1u8; n];
    state_pat[0] = 0;
    only_root.state_pat = Ids::U8(SliceBuf::mapped(Arc::new(state_pat)));
    only_root.state_pats = vec![Bits::new(), Bits::from_u64(1)];
    let sparse_prop = Ltl::Eventually(Box::new(Ltl::State(0)));
    let (sparse_direct, _) = peak(&only_root, &sparse_prop, true);
    assert!(matches!(sparse_direct, Ok(Err(_))), "stuttering at the root violates <>P");
    let mut lassos = Vec::new();
    for cap in [10_000usize, 200_000, 3_500_000, 4_500_000] {
        let (public, refused, public_peak) = budgeted(&only_root, &sparse_prop, true, cap);
        assert!(refused, "cap {cap}: a direct allocation must be declined");
        assert!(public_peak <= cap, "cap {cap}: the fallback fits ({public_peak} B)");
        let (reference, _, _) = budgeted(&only_root, &sparse_prop, false, cap);
        match (public, reference) {
            (Ok(Err(public)), Ok(Err(reference))) => {
                assert_eq!(public, reference, "cap {cap}: both paths must report the same lasso");
                lassos.push(public);
            }
            (public, reference) => panic!("cap {cap}: expected the counterexample, got {public:?} / {reference:?}"),
        }
    }
    assert!(lassos.windows(2).all(|w| w[0] == w[1]), "the lasso must not depend on the cap: {lassos:?}");

    eprintln!(
        "direct peaks {sparse_peak}/{dense_peak} B sparse/dense (cap {limit} B, capped {capped_peak} B); capped reference peak {reference_peak} B; unlimited reference peak {sparse_reference_peak} B sparse vs {dense_reference_peak} B dense ({extra_edges} more edges)"
    );
}

#[test]
#[cfg_attr(miri, ignore)]
fn compact_pem_search_respects_live_memory_guard_for_holding_and_violating_cycles() {
    // 8,192-state spoke-and-chain graph (16,408 edges):
    //   0 -> {1..=25, 0}
    //   s in 1..=25 -> {26, s}
    //   s in 26..8191 -> {s + 1, s}
    //   8191 -> {0, 8191}
    // State atom 0: x # 1 (false only at state 1)
    // State atoms 1..=14: ENABLED A(i), B(i) for i in 0..7 (true everywhere)
    // Action atoms 0..14: A(i), B(i) (taken only on 0 -> 1)
    // Separate specification WFs (24): state atoms 15..39 disabled only at spoke s in 2..=25, never taken.
    const N: usize = 8_192;
    const SPOKES: usize = 25;
    let all_ab_en: u64 = ((1u64 << 14) - 1) << 1;
    let all_wf_en: u64 = ((1u64 << 24) - 1) << 15;
    let ab_taken = Bits::from_u64((1u64 << 14) - 1);
    let none = Bits::new();

    let mut state_bits = Vec::with_capacity(N);
    let mut edges = Vec::with_capacity(N);
    for s in 0..N {
        let mut mask = all_ab_en | all_wf_en;
        if s != 1 {
            mask |= 1u64 << 0; // x # 1
        }
        if (2..=SPOKES).contains(&s) {
            mask &= !(1u64 << (15 + (s - 2)));
        }
        state_bits.push(Bits::from_u64(mask));
        let mut es = Vec::new();
        if s == 0 {
            for t in 1..=SPOKES {
                let act = if t == 1 { ab_taken.clone() } else { none.clone() };
                es.push((t as u32, act));
            }
            es.push((0, none.clone()));
        } else if s <= SPOKES {
            es.push((26, none.clone()));
            es.push((s as u32, none.clone()));
        } else if s + 1 < N {
            es.push(((s + 1) as u32, none.clone()));
            es.push((s as u32, none.clone()));
        } else {
            es.push((0, none.clone()));
            es.push((s as u32, none.clone()));
        }
        edges.push(es);
    }
    let g = Graph { init: vec![0], state_bits, edges };
    let csr = Csr::from_graph(&g);
    assert_eq!(csr.len(), N);
    assert_eq!(csr.edge_count(), 16_408);

    let fair: Vec<Fairness> = (0..24u32).map(|k| Fairness { strong: false, enabled: 15 + k, taken: 15 + k }).collect();
    let wf_groups: Vec<Ltl> = (0..7u32)
        .map(|i| {
            let wf_a = Fairness { strong: false, enabled: 1 + 2 * i, taken: 2 * i }.to_ltl();
            let wf_b = Fairness { strong: false, enabled: 1 + 2 * i + 1, taken: 2 * i + 1 }.to_ltl();
            Ltl::Always(Box::new(Ltl::And(vec![wf_a, wf_b])))
        })
        .collect();
    let prop_viol_for = |k: usize| {
        if k == 1 {
            wf_groups[0].clone()
        } else {
            Ltl::Or(wf_groups[..k].to_vec())
        }
    };
    let prop_hold_for = |k: usize| {
        let mut disj = vec![Ltl::Eventually(Box::new(Ltl::Always(Box::new(Ltl::State(0)))))];
        disj.extend(wf_groups[..k].iter().cloned());
        Ltl::Or(disj)
    };

    let run_capped = |prop: &Ltl, threads: usize, limit: usize| {
        measure(|| {
            let base = live();
            let mut st = CheckStats::default();
            let mut max_checked = 0usize;
            let mut within = |_, _, reserve: usize| {
                let checked = live().saturating_sub(base).saturating_add(reserve);
                max_checked = max_checked.max(checked);
                checked <= limit
            };
            let res = check_lasso_csr_stats(&csr, prop, &fair, threads, &mut within, &mut st);
            (res, st, max_checked)
        })
    };

    const ONE_MIB: usize = 1_048_576;

    // Exercise both sides of the 64-disjunct threshold:
    // - k = 1, 6: <= 64 DNF rows -> one-state direct CSR search (`direct::run_part`)
    // - k = 7:     > 64 DNF rows -> compact PEM product search (`pem_search`)
    for k in [1usize, 6, 7] {
        let prop_hold = prop_hold_for(k);
        let prop_viol = prop_viol_for(k);
        for prop in [&prop_hold, &prop_viol] {
            assert!(check_size(prop, &fair).is_ok(), "k={k}: check_size");
            assert!(schedule_checks([prop], &fair).is_ok(), "k={k}: schedule_checks");
            assert!(schedule_solution_checks([prop], &fair).is_ok(), "k={k}: schedule_solution_checks");
        }

        // 1. Holding property under 1 MiB headroom: feasibility / direct SCC search
        //    never constructs a witness walk, so it certifies `Ok(Ok(()))` within 1 MiB.
        let ((hold_res, hold_stats, _), hold_peak) = run_capped(&prop_hold, 1, ONE_MIB);
        assert_eq!(hold_res, Ok(Ok(())), "k={k}: holding property must pass within 1 MiB");
        if k == 7 {
            assert_eq!(hold_stats.tableau_states, 1);
            assert_eq!(hold_stats.product_nodes, N);
            assert_eq!(hold_stats.product_edges, 16_408);
        }
        assert!(hold_peak <= ONE_MIB, "k={k}: holding property peak {hold_peak} B exceeded 1 MiB cap ({ONE_MIB} B)");

        // 2. Violating control under 1 MiB headroom: both direct CSR (k=1, 6) and
        //    compact PEM (k=7) guard witness walk / conversion growth against `within`,
        //    returning `Err(Exhausted::Memory)` within 1 MiB (including parallel retry at k=6).
        for threads in if k == 6 { &[1usize, 2][..] } else { &[1usize][..] } {
            let ((viol_tight_res, _, _), viol_tight_peak) = run_capped(&prop_viol, *threads, ONE_MIB);
            assert_eq!(
                viol_tight_res,
                Err(Exhausted::Memory),
                "k={k} threads={threads}: violating control with 196k-edge cycle must report Memory under 1 MiB"
            );
            assert!(
                viol_tight_peak <= ONE_MIB,
                "k={k} threads={threads}: violating control peak {viol_tight_peak} B exceeded 1 MiB cap ({ONE_MIB} B)"
            );
        }

        // 3. Violating control with sufficient headroom (16 MiB) returns a valid fair
        //    counterexample lasso validated directly against `eval_lasso` and all 24 WFs.
        let ((viol_ok_res, _, viol_ok_max_checked), _) = run_capped(&prop_viol, 1, 16 * ONE_MIB);
        let lasso = viol_ok_res
            .unwrap_or_else(|e| panic!("k={k}: 16 MiB must admit the full witness, got {e:?}"))
            .expect_err("violating control must produce a counterexample");
        assert!(lasso.prefix.is_empty(), "k={k}: BFS-selected v0 must start at initial state 0");
        assert!(lasso.cycle.len() >= 24 * (N - SPOKES), "k={k}: expected multi-traversal cycle, got {}", lasso.cycle.len());
        let states: Vec<&Bits> = lasso.prefix.iter().chain(&lasso.cycle).map(|&(s, _)| &g.state_bits[s as usize]).collect();
        let steps: Vec<&Bits> = lasso.prefix.iter().chain(&lasso.cycle).map(|&(s, e)| &g.edges[s as usize][e as usize].1).collect();
        assert!(!eval_lasso(&prop_viol, &states, &steps, lasso.prefix.len()), "k={k}: returned lasso must violate prop_viol");
        for (j, f) in fair.iter().enumerate() {
            assert!(
                lasso.cycle.iter().any(|&(s, _)| !g.state_bits[s as usize].get(f.enabled)),
                "k={k}: returned cycle must satisfy separate WF {j} by visiting spoke {}",
                2 + j
            );
        }

        // For multi-part direct search (k=6), a cap just above the single-worker
        // checked reservation (`viol_ok_max_checked`) but below two concurrent
        // workers exercises parallel exhaustion -> serial retry and still
        // returns a valid violating lasso within the cap.
        if k == 6 {
            let retry_cap = viol_ok_max_checked + 256 * 1024;
            let ((par_res, _, _), par_peak) = run_capped(&prop_viol, 2, retry_cap);
            let par_lasso = par_res
                .expect("k=6 threads=2: serial retry must succeed under single-worker headroom")
                .expect_err("k=6 threads=2: must return violating lasso");
            assert!(par_peak <= retry_cap, "k=6 threads=2: peak {par_peak} B exceeded retry cap {retry_cap} B");
            assert!(par_lasso.prefix.is_empty(), "k=6 threads=2: BFS-selected v0 must remain state 0");
            let p_states: Vec<&Bits> = par_lasso.prefix.iter().chain(&par_lasso.cycle).map(|&(s, _)| &g.state_bits[s as usize]).collect();
            let p_steps: Vec<&Bits> =
                par_lasso.prefix.iter().chain(&par_lasso.cycle).map(|&(s, e)| &g.edges[s as usize][e as usize].1).collect();
            assert!(!eval_lasso(&prop_viol, &p_states, &p_steps, par_lasso.prefix.len()));
        }
    }

    // 4. Concrete `ConcreteChecker::finish_within` also enforces witness walk and
    //    `lasso_from_within` conversion growth against the live memory guard.
    let prop_viol = prop_viol_for(7);
    struct NoExpand;
    impl Expand for NoExpand {
        type Error = ();
        fn expand(&mut self, _from: u32, _idx: u32) -> Result<Expansion, ()> {
            unreachable!("pure-PEM product has no tableau")
        }
    }
    let build_concrete = || {
        let mut c: ConcreteChecker<()> = ConcreteChecker::new(std::slice::from_ref(&prop_viol), &fair).unwrap();
        let mut ex = NoExpand;
        c.event(&Event::Init { node: 0, conc: 0, bits: g.state_bits[0].clone() }, &mut ex);
        for s in 0..N as u32 {
            let succ = g.edges[s as usize]
                .iter()
                .enumerate()
                .map(|(idx, (t, act))| Succ {
                    node: *t,
                    idx: idx as u32,
                    bits: g.state_bits[*t as usize].clone(),
                    step: act.clone(),
                    label: idx as u32,
                })
                .collect();
            c.event(&Event::Next { node: s, exp: Expansion { conc: s, bits: g.state_bits[s as usize].clone(), succ } }, &mut ex);
        }
        c
    };
    let c_tight = build_concrete();
    let (c_tight_res, c_tight_peak) = measure(|| {
        let base = live();
        let mut within = |reserve: usize| live().saturating_sub(base).saturating_add(reserve) <= ONE_MIB;
        c_tight.finish_within(&mut within)
    });
    assert_eq!(c_tight_res, Err(ConcreteError::Memory), "concrete finish must guard witness walk/conversion under 1 MiB");
    assert!(c_tight_peak <= ONE_MIB, "concrete tight peak {c_tight_peak} B exceeded 1 MiB cap ({ONE_MIB} B)");

    let c_ok = build_concrete();
    let c_ok_res = c_ok.finish_within(&mut |_| true).expect("unbounded concrete finish succeeds");
    let (prop_idx, classo) = c_ok_res.expect("concrete violating control must produce a counterexample");
    assert_eq!(prop_idx, 0);
    let c_states: Vec<&Bits> = classo.prefix.iter().chain(&classo.cycle).map(|s| &g.state_bits[s.node as usize]).collect();
    let c_steps: Vec<&Bits> = classo.prefix.iter().chain(&classo.cycle).map(|s| &g.edges[s.node as usize][s.label as usize].1).collect();
    assert!(!eval_lasso(&prop_viol, &c_states, &c_steps, classo.prefix.len()), "concrete lasso must violate prop_viol");
}
