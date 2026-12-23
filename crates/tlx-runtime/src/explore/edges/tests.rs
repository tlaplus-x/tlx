use super::*;

thread_local! {
    static LAST_POOL_THREADS: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
}

pub(super) fn note_pool_threads(threads: usize) {
    LAST_POOL_THREADS.with(|c| c.set(threads));
}

fn last_pool_threads() -> usize {
    LAST_POOL_THREADS.with(|c| c.get())
}

/// Word 0 of a pattern (the empty pattern sorts to no words).
fn word0(b: &Bits) -> u64 {
    b.words().first().copied().unwrap_or(0)
}

/// States are numbers; state atom 0: even; action atom 0: `t = s + 1`.
struct Parity;

impl AtomBits<u64> for Parity {
    fn state(&self, s: &u64, out: &[&[u64]]) -> Result<Vec<u64>, ModelError> {
        // Atom 1: some step increments (ENABLED from the steps).
        let inc = out.iter().any(|b| b[0] & 1 == 1);
        Ok(vec![u64::from(s.is_multiple_of(2)) | (u64::from(inc) << 1)])
    }
    fn action(&self, s: &u64, t: &u64) -> Result<Vec<u64>, ModelError> {
        if *t == u64::MAX {
            return Err(ModelError::new("atom failed"));
        }
        Ok(vec![u64::from(*t == s + 1)])
    }
}

fn build_mem(recs: Vec<EdgeRec<'_, u64>>) -> Option<LiveGraph> {
    build(recs, &Spill::default(), false, false, 1).unwrap()
}

fn fp(s: u64) -> u64 {
    s.wrapping_mul(0x9e37_79b9_7f4a_7c15) | 1
}

/// Record the expansion of `s` with successors `succ` (state, in model).
fn expand(r: &mut EdgeRec<'_, u64>, s: u64, succ: &[(u64, bool)], init: Option<u64>) {
    r.begin();
    for &(t, m) in succ {
        let _ = r.successor(&s, &t, fp(t), 0, m);
    }
    let _ = r.end(&s, fp(s), init);
}

#[test]
fn records_to_csr() {
    // 0 -> 1, 0 -> 2 (cut), 1 -> 0, 1 -> 0; 2 is outside the model.
    // Two workers, one state each; the initial states are 1 (trace-log
    // entry 3) and 0 (entry 7), in that order.
    let mut w0 = EdgeRec::new(&Parity, 1 << 20);
    let mut w1 = EdgeRec::new(&Parity, 1 << 20);
    expand(&mut w0, 0, &[(1, true), (2, false)], Some(7));
    expand(&mut w1, 1, &[(0, true), (0, true)], Some(3));
    assert_eq!(w0.counts(), (1, 2));
    let g = build_mem(vec![w0, w1]).expect("complete");
    assert_eq!(g.fps.as_slice(), Some(&[fp(0), fp(1)][..]));
    assert_eq!(g.init, vec![1, 0]);
    // Uniform stuttering self-loops are represented implicitly: only the
    // 3 model edges are stored in `tgt`/`edge_pat`, while logical degrees
    // and `edge_info` include each state's trailing stuttering self-loop.
    assert!(matches!(g.stutter, Stutter::Implicit { nodes: 2, .. }));
    assert_eq!(g.off, Offsets::from(vec![0, 1, 3]));
    assert_eq!(g.tgt, vec![1, 0, 0]);
    assert_eq!(g.edge_count(), 5);
    assert_eq!((g.degree(0), g.degree(1)), (2, 3));
    let edges_of = |s: u32| {
        (0..g.degree(s))
            .map(|i| {
                let (t, p) = g.edge_info(s, i);
                (t, word0(&g.action_pats[p as usize]))
            })
            .collect::<Vec<_>>()
    };
    assert_eq!(edges_of(0), vec![(1, 1), (0, 0)]);
    assert_eq!(edges_of(1), vec![(0, 0), (0, 0), (1, 0)]);
    // State 0: even, and its step to 1 increments; state 1: neither
    // (its steps go back; the stuttering one does not increment).
    assert!(matches!(g.state_pat, Ids::U8(_)));
    let sp = |i: usize| word0(&g.state_pats[g.state_pat.get(i) as usize]);
    assert_eq!((sp(0), sp(1)), (0b11, 0b00));
    // Patterns are stored once.
    assert_eq!(g.action_pats.len(), 2);
    assert!(g.bytes() > 0);
}

#[test]
fn cut_steps_count_for_enabled() {
    // 4 -> 5 leaves the model: no model edge, implicit stuttering self-loop,
    // and ENABLED of the increment.
    let mut w = EdgeRec::new(&Parity, 1 << 20);
    expand(&mut w, 4, &[(5, false)], Some(0));
    let g = build_mem(vec![w]).expect("complete");
    assert!(g.tgt.is_empty());
    assert_eq!(g.degree(0), 1);
    assert_eq!(g.edge_info(0, 0).0, 0);
    assert_eq!(word0(&g.state_pats[g.state_pat.get(0) as usize]), 0b11);
}

#[test]
fn incomplete_records() {
    // A target that was not expanded.
    let mut w = EdgeRec::new(&Parity, 1 << 20);
    expand(&mut w, 0, &[(1, true)], Some(0));
    assert!(build_mem(vec![w]).is_none());
    // An atom that fails: nothing more is recorded.
    let mut w = EdgeRec::new(&Parity, 1 << 20);
    expand(&mut w, 0, &[(u64::MAX, true)], Some(0));
    expand(&mut w, 1, &[], None);
    assert!(w.failed && w.records == 0);
    assert!(build_mem(vec![w]).is_none());
}

#[test]
fn the_first_failure_is_kept_and_survives_a_checkpoint() {
    let mut w = EdgeRec::new(&Parity, 1 << 20);
    expand(&mut w, 0, &[(u64::MAX, true)], Some(0));
    assert_eq!(w.error.as_ref().map(|e| e.message.as_str()), Some("atom failed"));
    let head = w.header();

    let mut back = EdgeRec::read_from(&Parity, 1 << 20, &head, &mut || Ok(None), &mut || Ok(None)).unwrap();
    assert!(back.failed());
    assert_eq!(back.take_error(), w.take_error());
    // A header of an older checkpoint (no error after the dictionaries).
    let mut old = head.clone();
    old.truncate(old.len() - "atom failed".len() - 2);
    let mut back = EdgeRec::read_from(&Parity, 1 << 20, &old, &mut || Ok(None), &mut || Ok(None)).unwrap();
    assert!(back.failed() && back.take_error().is_none());
}

#[test]
fn function_domain_and_all_error_kinds_round_trip_checkpoint() {
    for &kind in &KINDS {
        let code = kind_code(kind);
        assert_eq!(kind_of_code(code), Some(kind), "round-trip for {kind:?}");
    }
    let mut w = EdgeRec::new(&Parity, 1 << 20);
    w.failed = true;
    w.error = Some(ModelError::of_kind(ErrorKind::FunctionDomain, "not in domain"));
    let head = w.header();
    let mut back = EdgeRec::read_from(&Parity, 1 << 20, &head, &mut || Ok(None), &mut || Ok(None)).unwrap();
    assert!(back.failed());
    let err = back.take_error().expect("recovered error");
    assert_eq!(err.kind, ErrorKind::FunctionDomain);
    assert_eq!(err.message, "not in domain");
}

/// Action atoms 0 and 1 are `<<A>>` and `<<B>>` of actions 0 and 1
/// (decided by them, see `ActionMasks`): A goes up by one, B by one
/// from even states and by two from odd ones. Atom 2 (`t > s`) is not
/// decided. Counts the atoms evaluated.
struct Labeled {
    masks: ActionMasks,
    evaluated: std::sync::atomic::AtomicUsize,
}

impl Labeled {
    fn new() -> Labeled {
        Labeled { masks: ActionMasks::new(vec![0b011], vec![vec![0b001], vec![0b010]]), evaluated: Default::default() }
    }
}

impl AtomBits<u64> for Labeled {
    fn state(&self, _: &u64, _: &[&[u64]]) -> Result<Vec<u64>, ModelError> {
        Ok(vec![0])
    }
    fn action(&self, s: &u64, t: &u64) -> Result<Vec<u64>, ModelError> {
        self.action_only(s, t, &[u64::MAX])
    }
    fn action_masks(&self) -> Option<&ActionMasks> {
        Some(&self.masks)
    }
    fn action_only(&self, s: &u64, t: &u64, mask: &[u64]) -> Result<Vec<u64>, ModelError> {
        let b = if s.is_multiple_of(2) { s + 1 } else { s + 2 };
        let bits = [*t == s + 1, *t == b, t > s];
        self.evaluated.fetch_add((0..3).filter(|i| mask[0] >> i & 1 == 1).count(), std::sync::atomic::Ordering::Relaxed);
        Ok(vec![(0..3).filter(|&i| bits[i] && mask[0] >> i & 1 == 1).fold(0, |w, i| w | 1 << i)])
    }
}

#[test]
fn atoms_decided_by_actions() {
    let atoms = Labeled::new();
    let mut w = EdgeRec::new(&atoms, 1 << 20);
    // From 0, A and B both step to 1; from 1, A steps to 2 and B to 3
    // (outside the model).
    for (s, succ) in [(0u64, vec![(1u64, 0u32, true), (1, 1, true)]), (1, vec![(2, 0, true), (3, 1, false)]), (2, vec![])] {
        w.begin();
        for (t, a, m) in succ {
            w.successor(&s, &t, fp(t), a, m).unwrap();
        }
        w.end(&s, fp(s), (s == 0).then_some(0)).unwrap();
    }
    let g = build_mem(vec![w]).expect("complete");
    let edges_of = |s: u32| {
        (0..g.degree(s))
            .map(|i| {
                let (t, p) = g.edge_info(s, i);
                (t, word0(&g.action_pats[p as usize]))
            })
            .collect::<Vec<_>>()
    };
    // 0 -> 1 is an A step and a B step on both edges; 1 -> 2 an A step
    // only; stuttering steps neither (implicit).
    assert!(matches!(g.stutter, Stutter::Implicit { nodes: 3, .. }));
    assert_eq!(g.tgt, vec![1, 1, 2]);
    assert_eq!(edges_of(0), vec![(1, 0b111), (1, 0b111), (0, 0)]);
    assert_eq!(edges_of(1), vec![(2, 0b101), (1, 0)]);
    assert_eq!(edges_of(2), vec![(2, 0)]);
    // Per step in the model: the atoms of its action and atom 2; per
    // stuttering step: all three.
    assert_eq!(atoms.evaluated.load(std::sync::atomic::Ordering::Relaxed), 4 * 2 + 3 * 3);
}

#[test]
fn partial_records_lead_to_a_sink() {
    // The search stopped at TLCSet("exit"): 1 and 2 were not expanded.
    let mut w = EdgeRec::new(&Parity, 1 << 20);
    expand(&mut w, 0, &[(1, true), (2, true)], Some(0));
    let g = build(vec![w], &Spill::default(), true, false, 1).unwrap().expect("partial");
    assert_eq!(g.fps.len(), 2);
    assert!(matches!(g.stutter, Stutter::Implicit { nodes: 1, .. }));
    assert_eq!(g.off, Offsets::from(vec![0, 2, 2]));
    assert_eq!(g.tgt, vec![1, 1]);
    assert_eq!((g.degree(0), g.degree(1)), (3, 0));
    assert_eq!((0..3).map(|i| g.edge_info(0, i).0).collect::<Vec<_>>(), vec![1, 1, 0]);
    assert_eq!(g.state_pat.len(), 2);
    // No states recorded: no sink.
    let g = build(vec![EdgeRec::new(&Parity, 1 << 20)], &Spill::default(), true, false, 1).unwrap().expect("partial");
    assert!(g.is_empty() && g.off == Offsets::from(vec![0]));
}

#[test]
fn spilled_records_give_the_same_graph() {
    let scratch = tlx_testkit::TempDir::new("edges");
    let dir = scratch.child_path("spill");
    let spill = Spill::new(crate::io::SpillConfig { dir: Some(dir.clone()), ..Default::default() });
    let n = 5000u64;
    let record = |bytes: usize, spill: Option<&Spill>| {
        let mut ws: Vec<EdgeRec<'_, u64>> = (0..2).map(|_| EdgeRec::new(&Parity, bytes)).collect();
        for s in 0..n {
            let w = &mut ws[(s % 2) as usize];
            expand(w, s, &[((s + 1) % n, true), ((s + 7) % n, true), (n + s, false)], (s < 3).then_some(s));
            if let (Some(sp), true) = (spill, s % 1000 == 999) {
                w.spill(sp, false).unwrap();
            }
        }
        if let Some(sp) = spill {
            for w in &mut ws {
                w.spill(sp, true).unwrap();
                w.settle().unwrap();
                assert!(w.fps.spilled_blocks() > 10 && w.fps.bytes() == 0 && w.meta.bytes() == 0);
            }
        }
        ws
    };
    let a = build_mem(record(1 << 20, None)).expect("complete");
    let b = build(record(4096, Some(&spill)), &spill, false, false, 1).unwrap().expect("complete");
    assert_eq!(
        (&a.init, a.fps.as_slice(), &a.off, &a.tgt, &a.edge_pat, &a.state_pat, a.stutter),
        (&b.init, b.fps.as_slice(), &b.off, &b.tgt, &b.edge_pat, &b.state_pat, b.stutter)
    );
    assert_eq!((&a.state_pats, &a.action_pats), (&b.state_pats, &b.action_pats));
    spill.wait_for_writes();
    spill.wait_for_reads();
    assert!(spill.counters().read > 0 && spill.error().is_none());
    assert!(!dir.exists());
}

#[test]
fn many_states_across_chunks() {
    // A ring of n states with two parallel edges each, over 3 workers.
    // Miri is ~100x slower and the node checks below scan the ring
    // linearly, so a large ring is quadratic there.
    let n = if cfg!(miri) { 400u64 } else { 50_000u64 };
    let mut ws: Vec<EdgeRec<'_, u64>> = (0..3).map(|_| EdgeRec::new(&Parity, 1 << 20)).collect();
    for s in 0..n {
        let t = (s + 1) % n;
        expand(&mut ws[(s % 3) as usize], s, &[(t, true), (t, true)], (s == 0).then_some(0));
    }
    let g = build_mem(ws).expect("complete");
    assert_eq!(g.len(), n as usize);
    assert_eq!(g.tgt.len(), 2 * n as usize);
    assert_eq!(g.edge_count(), 3 * n as usize);
    let fps = g.fps.as_slice().expect("in-memory fps");
    // Every node: two edges to the next state, then the implicit stuttering one.
    for i in 0..g.len() {
        let s = (0..n).find(|&s| fp(s) == fps[i]).unwrap_or(0);
        let next = fps.iter().position(|&f| f == fp((s + 1) % n)).unwrap() as u32;
        let es: Vec<u32> = (0..g.degree(i as u32)).map(|k| g.edge_info(i as u32, k).0).collect();
        assert_eq!(es, vec![next, next, i as u32]);
        if i > 200 {
            break;
        }
    }
    assert_eq!(g.init.len(), 1);
    assert_eq!(fps[g.init[0] as usize], fp(0));
}

#[test]
fn varying_stutter_patterns_fall_back_to_explicit() {
    /// Action atom 0 holds on stuttering steps only when `s` is even.
    struct EvenStutter;
    impl AtomBits<u64> for EvenStutter {
        fn state(&self, s: &u64, _: &[&[u64]]) -> Result<Vec<u64>, ModelError> {
            Ok(vec![u64::from(s.is_multiple_of(2))])
        }
        fn action(&self, s: &u64, t: &u64) -> Result<Vec<u64>, ModelError> {
            Ok(vec![u64::from(s == t && s.is_multiple_of(2))])
        }
    }
    let mut w = EdgeRec::new(&EvenStutter, 1 << 20);
    expand(&mut w, 0, &[(1, true)], Some(0));
    expand(&mut w, 1, &[(0, true)], None);
    let g = build_mem(vec![w]).expect("complete");
    assert_eq!(g.stutter, Stutter::Explicit);
    assert_eq!(g.tgt, vec![1, 0, 0, 1]);
    let stut_bit = |s: u32| word0(&g.action_pats[g.edge_info(s, g.degree(s) - 1).1 as usize]);
    assert_eq!((stut_bit(0), stut_bit(1)), (1, 0));
}

// Uses `TempDir` / `Spill` filesystem I/O, which Miri isolation rejects.
#[cfg_attr(miri, ignore)]
#[test]
fn streamed_fps_matches_in_memory_graph() {
    let scratch = tlx_testkit::TempDir::new("stream-fps");
    let dir = scratch.child_path("spill");
    let spill = Spill::new(crate::io::SpillConfig { dir: Some(dir.clone()), ..Default::default() });
    let n = 4096u64;
    let mk = || {
        let mut w = EdgeRec::new(&Parity, 1 << 20);
        for s in 0..n {
            expand(&mut w, s, &[((s + 1) % n, true)], (s == 0).then_some(0));
        }
        vec![w]
    };
    let mem = build(mk(), &Spill::default(), false, false, 1).unwrap().expect("mem");
    let disk = build(mk(), &spill, false, true, 1).unwrap().expect("disk");
    assert!(disk.fps.is_disk());
    assert!(disk.tgt.is_mapped());
    assert!(disk.edge_pat.is_mapped());
    assert_eq!(disk.fps.bytes(), 0, "all streamed fps blocks settled on disk");
    assert_eq!(disk.tgt.anon_bytes(), 0, "mapped tgt holds 0 anonymous heap bytes");
    assert_eq!(disk.edge_pat.anon_bytes(), 0, "mapped edge_pat holds 0 anonymous heap bytes");
    assert_eq!(disk.mapped_bytes(), disk.tgt.len() * 4 + disk.edge_pat.len());
    assert_eq!(disk.fps.len(), mem.fps.len());
    assert_eq!(disk.tgt, mem.tgt);
    assert_eq!(disk.edge_pat, mem.edge_pat);
    assert_eq!(disk.state_pat, mem.state_pat);
    assert!(disk.anon_bytes() < mem.anon_bytes());
    for i in [0, 1, 137, n as usize - 1] {
        assert_eq!(disk.fps.get(i).unwrap(), mem.fps.get(i).unwrap());
    }
    drop(disk);
    spill.wait_for_writes();
    spill.wait_for_reads();
    assert_eq!(spill.counters().used, 0);
    assert!(!dir.exists());
}

// Uses `TempDir` / `Spill` filesystem I/O, which Miri isolation rejects.
#[cfg_attr(miri, ignore)]
#[test]
fn streamed_csr_matches_in_memory_across_stutter_id_widths_and_empty_edges() {
    /// Action atom encodes `s` (distinct pattern per edge) to exercise `Ids::U16`/`Ids::U32`.
    struct DistinctActionBits {
        vary_stutter: bool,
    }
    impl AtomBits<u64> for DistinctActionBits {
        fn state(&self, s: &u64, _: &[&[u64]]) -> Result<Vec<u64>, ModelError> {
            Ok(vec![s & 0xff])
        }
        fn action(&self, s: &u64, t: &u64) -> Result<Vec<u64>, ModelError> {
            if s == t {
                Ok(vec![if self.vary_stutter { s & 1 } else { 0 }])
            } else {
                Ok(vec![(*s << 1) | 1])
            }
        }
    }

    let assert_same_graph = |label: &str, mem: &LiveGraph, disk: &LiveGraph| {
        assert_eq!(disk.init, mem.init, "{label}: init");
        assert_eq!(disk.off, mem.off, "{label}: off");
        assert_eq!(disk.tgt, mem.tgt, "{label}: tgt");
        assert_eq!(disk.edge_pat, mem.edge_pat, "{label}: edge_pat");
        assert_eq!(disk.state_pat, mem.state_pat, "{label}: state_pat");
        assert_eq!(disk.state_pats, mem.state_pats, "{label}: state_pats");
        assert_eq!(disk.action_pats, mem.action_pats, "{label}: action_pats");
        assert_eq!(disk.stutter, mem.stutter, "{label}: stutter");
        assert_eq!(disk.fps.len(), mem.fps.len(), "{label}: fps len");
        for i in [0, disk.fps.len() / 2, disk.fps.len().saturating_sub(1)] {
            if i < disk.fps.len() {
                assert_eq!(disk.fps.get(i).unwrap(), mem.fps.get(i).unwrap(), "{label}: fp[{i}]");
            }
        }
    };

    let scratch = tlx_testkit::TempDir::new("stream-csr-variants");

    // 1. Stutter::Explicit (varying stutter patterns) + Ids::U8 + 3 workers.
    {
        let dir = scratch.child_path("explicit-u8");
        let spill = Spill::new(crate::io::SpillConfig { dir: Some(dir.clone()), ..Default::default() });
        let atoms = DistinctActionBits { vary_stutter: true };
        let mk = || {
            let mut ws: Vec<EdgeRec<'_, u64>> = (0..3).map(|_| EdgeRec::new(&atoms, 1 << 20)).collect();
            for s in 0..30u64 {
                expand(&mut ws[(s % 3) as usize], s, &[((s + 1) % 30, true)], (s == 0).then_some(0));
            }
            ws
        };
        let mem = build(mk(), &Spill::default(), false, false, 1).unwrap().expect("mem");
        let disk = build(mk(), &spill, false, true, 1).unwrap().expect("disk");
        assert_eq!(disk.stutter, Stutter::Explicit);
        assert!(matches!(disk.edge_pat, Ids::U8(_)) && disk.edge_pat.is_mapped());
        assert!(disk.tgt.is_mapped());
        assert_same_graph("explicit-u8", &mem, &disk);
        drop(disk);
        spill.wait_for_writes();
        spill.wait_for_reads();
        assert!(!dir.exists());
    }

    // 2. Ids::U16 (300 distinct action patterns) + Stutter::Implicit + 2 workers.
    {
        let dir = scratch.child_path("implicit-u16");
        let spill = Spill::new(crate::io::SpillConfig { dir: Some(dir.clone()), ..Default::default() });
        let atoms = DistinctActionBits { vary_stutter: false };
        let n = 300u64;
        let mk = || {
            let mut ws: Vec<EdgeRec<'_, u64>> = (0..2).map(|_| EdgeRec::new(&atoms, 1 << 20)).collect();
            for s in 0..n {
                expand(&mut ws[(s % 2) as usize], s, &[((s + 1) % n, true)], (s == 0).then_some(0));
            }
            ws
        };
        let mem = build(mk(), &Spill::default(), false, false, 1).unwrap().expect("mem");
        let disk = build(mk(), &spill, false, true, 1).unwrap().expect("disk");
        assert!(matches!(disk.stutter, Stutter::Implicit { nodes: 300, .. }));
        assert!(matches!(disk.edge_pat, Ids::U16(_)) && disk.edge_pat.is_mapped());
        assert_eq!(disk.edge_pat.anon_bytes(), 0);
        assert_eq!(disk.edge_pat.mapped_bytes(), n as usize * 2);
        assert_same_graph("implicit-u16", &mem, &disk);
        drop(disk);
        spill.wait_for_writes();
        spill.wait_for_reads();
        assert!(!dir.exists());
    }

    // 3. Ids::U32 (> 65,536 distinct action patterns) + Stutter::Implicit + 4 workers.
    {
        let dir = scratch.child_path("implicit-u32");
        let spill = Spill::new(crate::io::SpillConfig { dir: Some(dir.clone()), ..Default::default() });
        let atoms = DistinctActionBits { vary_stutter: false };
        let n = 65_600u64;
        let mk = || {
            let mut ws: Vec<EdgeRec<'_, u64>> = (0..4).map(|_| EdgeRec::new(&atoms, 1 << 20)).collect();
            for s in 0..n {
                expand(&mut ws[(s % 4) as usize], s, &[((s + 1) % n, true)], (s == 0).then_some(0));
            }
            ws
        };
        let mem = build(mk(), &Spill::default(), false, false, 1).unwrap().expect("mem");
        let disk = build(mk(), &spill, false, true, 1).unwrap().expect("disk");
        assert!(matches!(disk.edge_pat, Ids::U32(_)) && disk.edge_pat.is_mapped());
        assert_eq!(disk.edge_pat.anon_bytes(), 0);
        assert_eq!(disk.edge_pat.mapped_bytes(), n as usize * 4);
        assert_same_graph("implicit-u32", &mem, &disk);
        drop(disk);
        spill.wait_for_writes();
        spill.wait_for_reads();
        assert!(!dir.exists());
    }

    // 4. Empty-edge graph (all model steps cut, Stutter::Implicit) and partial sink graph.
    {
        let dir = scratch.child_path("empty-and-partial");
        let spill = Spill::new(crate::io::SpillConfig { dir: Some(dir.clone()), ..Default::default() });
        let mut w = EdgeRec::new(&Parity, 1 << 20);
        expand(&mut w, 4, &[(5, false)], Some(0));
        let disk = build(vec![w], &spill, false, true, 1).unwrap().expect("empty edges");
        assert!(disk.tgt.is_empty() && disk.edge_pat.is_empty());
        assert_eq!(disk.degree(0), 1);
        assert_eq!(word0(&disk.state_pats[disk.state_pat.get(0) as usize]), 0b11);
        drop(disk);

        let mk_partial = || {
            let mut w = EdgeRec::new(&Parity, 1 << 20);
            expand(&mut w, 0, &[(1, true), (2, true)], Some(0));
            vec![w]
        };
        let mem_p = build(mk_partial(), &Spill::default(), true, false, 1).unwrap().expect("mem partial");
        let disk_p = build(mk_partial(), &spill, true, true, 1).unwrap().expect("disk partial");
        assert!(disk_p.tgt.is_mapped());
        assert_same_graph("partial-sink", &mem_p, &disk_p);
        drop(disk_p);
        spill.wait_for_writes();
        spill.wait_for_reads();
        assert_eq!(spill.counters().used, 0);
        assert!(!dir.exists());
    }

    // 5. Incomplete record and write failure clean up partial mapped files cleanly.
    {
        let dir = scratch.child_path("incomplete");
        let spill = Spill::new(crate::io::SpillConfig { dir: Some(dir.clone()), ..Default::default() });
        let mut w = EdgeRec::new(&Parity, 1 << 20);
        expand(&mut w, 0, &[(1, true)], Some(0));
        assert!(build(vec![w], &spill, false, true, 1).unwrap().is_none());
        spill.wait_for_writes();
        spill.wait_for_reads();
        assert_eq!(spill.counters().used, 0);
        assert!(!dir.exists());

        let dir_fail = scratch.child_path("fail");
        let spill_fail = Spill::new(crate::io::SpillConfig { dir: Some(dir_fail.clone()), fail_after: Some(0), ..Default::default() });
        let mut w = EdgeRec::new(&Parity, 1 << 20);
        expand(&mut w, 0, &[(0, true)], Some(0));
        assert!(build(vec![w], &spill_fail, false, true, 1).is_err());
        spill_fail.wait_for_writes();
        spill_fail.wait_for_reads();
        assert_eq!(spill_fail.counters().used, 0);
        assert!(!dir_fail.exists());
    }
}

#[test]
fn build_bytes_reduces_248m_peak_by_over_5gib() {
    let n = 248_006_200usize;
    let e_stored = 2_166_000_000usize;
    let e_total = n + e_stored;
    // Legacy footprint: pow2 512M 12B FpMap + Vec<u64> fps + Vec<u32> state_pat
    // + materialized stuttering edges + simultaneous index and pattern arrays.
    let legacy_index = 12 * (2 * n).next_power_of_two();
    let legacy = 4 * (n + 1) + 8 * n + 4 * n + 5 * e_total + legacy_index;
    let compact_streamed = estimate_build_bytes(n, e_total, true, 16, 16, true);
    let compact_streamed_explicit = estimate_build_bytes(n, e_stored, false, 16, 16, true);
    let compact_mem = estimate_build_bytes(n, e_total, true, 16, 16, false);
    assert!(
        legacy - compact_streamed > (15usize << 30),
        "expected > 15 GiB reduction with streamed CSR: legacy={legacy}, compact={compact_streamed}"
    );
    assert!(
        legacy - compact_mem > (6usize << 30),
        "expected > 6 GiB reduction even with in-memory CSR: legacy={legacy}, compact={compact_mem}"
    );
    // Streamed Pass 2a peak (`off + fps_buf + tgt_buf + index`) must stay well
    // below 7.5 GiB (leaving ample headroom inside `-maxmem 16G`).
    let limit_7_5_gib = (15usize << 30) / 2;
    assert!(compact_streamed < limit_7_5_gib, "streamed peak at n={n}, e_stored={e_stored} was {compact_streamed} bytes (>= 7.5 GiB)");
    assert!(compact_streamed_explicit < limit_7_5_gib, "explicit-stutter streamed peak was {compact_streamed_explicit} bytes (>= 7.5 GiB)");
}

/// The per-record translation pool never exceeds the requested `-workers`
/// bound (and always runs at least one worker for `0`).
#[test]
fn build_graph_caps_pool_threads_to_workers_max_one() {
    let make = || {
        let mut recs = Vec::new();
        for s in 0..3u64 {
            let mut r = EdgeRec::new(&Parity, 1 << 20);
            expand(&mut r, s, &[((s + 1) % 3, true)], Some(s));
            recs.push(r);
        }
        recs
    };
    let g = build(make(), &Spill::default(), false, false, 1).unwrap().expect("workers=1");
    assert_eq!(last_pool_threads(), 1, "one worker must cap the translation pool");
    let g0 = build(make(), &Spill::default(), false, false, 0).unwrap().expect("workers=0");
    assert_eq!(last_pool_threads(), 1, "zero workers must clamp to one");
    let g2 = build(make(), &Spill::default(), false, false, 2).unwrap().expect("workers=2");
    assert_eq!(last_pool_threads(), 2, "two workers cap three record parts to two");
    assert_eq!((g.fps.len(), g0.fps.len(), g2.fps.len()), (3, 3, 3));
}
