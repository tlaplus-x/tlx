use std::collections::BTreeMap;

use tlx_front::cfg::{parse_cfg, Config};

use super::const_info::{collect_raw_const_info, SubstAcyclicity, MAX_SUBST_DEPTH};
use super::{collect_const_info, ConstInfo};
use crate::hir::ConstId;
use crate::Program;

fn raw_subst_map<'a>(program: &Program, cfg: &'a Config) -> BTreeMap<ConstId, ConstInfo<'a>> {
    collect_raw_const_info(program, cfg)
}

#[test]
fn collect_const_info_caches_deep_dag_and_drops_cycles_and_excess_depth() {
    // 30-level acyclic doubling DAG: D_i == C_{i+1} + C_{i+1} (2^29 uncached paths).
    let levels = 30usize;
    let mut tla = String::from("---- MODULE SubstDag ----\nEXTENDS Naturals\nCONSTANT ");
    tla.push_str(&(0..levels).map(|i| format!("C{i}")).collect::<Vec<_>>().join(", "));
    tla.push_str("\nVARIABLE x\n");
    for i in 0..(levels - 1) {
        tla.push_str(&format!("D{i} == C{} + C{}\n", i + 1, i + 1));
    }
    tla.push_str(&format!("D{} == 1\nInit == x = 0\nNext == x' = x\n====\n", levels - 1));
    let mut cfg_src = String::from("INIT Init\nNEXT Next\nCONSTANTS\n");
    for i in 0..levels {
        cfg_src.push_str(&format!("  C{i} <- D{i}\n"));
    }
    let dir = tlx_testkit::TempDir::with_spec("subst-dag", &tla, &cfg_src);
    let program = Program::load(&dir.join("SubstDag.tla"), &[]).unwrap();
    let cfg = parse_cfg(&cfg_src).unwrap();
    let raw = raw_subst_map(&program, &cfg);
    let mut checker = SubstAcyclicity::new(&program, &raw);
    for id in raw.keys().copied() {
        assert!(checker.is_acyclic(id));
    }
    assert!(checker.work_used() < 300, "memoized 30-level DAG should take O(levels) work, got {}", checker.work_used());
    assert_eq!(collect_const_info(&program, &cfg).len(), levels, "all 30 acyclic levels must be retained");

    // Cyclic substitution `A <- DA`, `DA == B`, `B <- DB`, `DB == A` must be dropped.
    let cyc_tla =
        "---- MODULE SubstCycle ----\nCONSTANT A, B, Good\nVARIABLE x\nDA == B\nDB == A\nDGood == 1\nInit == x = 0\nNext == x' = x\n====\n";
    let cyc_cfg = "INIT Init\nNEXT Next\nCONSTANTS\n  A <- DA\n  B <- DB\n  Good <- DGood\n";
    let dir = tlx_testkit::TempDir::with_spec("subst-cycle", cyc_tla, cyc_cfg);
    let program = Program::load(&dir.join("SubstCycle.tla"), &[]).unwrap();
    let cfg = parse_cfg(cyc_cfg).unwrap();
    let info = collect_const_info(&program, &cfg);
    assert_eq!(info.len(), 1, "only acyclic Good should remain, got {}", info.len());

    // 35-level chain exceeds MAX_SUBST_DEPTH (32): deepest 31 survive, top 4 are dropped.
    let deep = 35usize;
    let mut deep_tla = String::from("---- MODULE SubstDeep ----\nCONSTANT ");
    deep_tla.push_str(&(0..deep).map(|i| format!("C{i}")).collect::<Vec<_>>().join(", "));
    deep_tla.push_str("\nVARIABLE x\n");
    for i in 0..(deep - 1) {
        deep_tla.push_str(&format!("D{i} == C{}\n", i + 1));
    }
    deep_tla.push_str(&format!("D{} == 1\nInit == x = 0\nNext == x' = x\n====\n", deep - 1));
    let mut deep_cfg = String::from("INIT Init\nNEXT Next\nCONSTANTS\n");
    for i in 0..deep {
        deep_cfg.push_str(&format!("  C{i} <- D{i}\n"));
    }
    let dir = tlx_testkit::TempDir::with_spec("subst-deep", &deep_tla, &deep_cfg);
    let program = Program::load(&dir.join("SubstDeep.tla"), &[]).unwrap();
    let cfg = parse_cfg(&deep_cfg).unwrap();
    assert_eq!(collect_const_info(&program, &cfg).len(), MAX_SUBST_DEPTH - 1);

    // Long 2,000-level acyclic chain: iterative explicit stack uses O(N) work without
    // stack overflow and preserves the valid MAX_SUBST_DEPTH - 1 shorter suffix.
    let long = 2_000usize;
    let mut long_tla = String::from("---- MODULE SubstLong ----\nCONSTANT ");
    long_tla.push_str(&(0..long).map(|i| format!("C{i}")).collect::<Vec<_>>().join(", "));
    long_tla.push_str("\nVARIABLE x\n");
    for i in 0..(long - 1) {
        long_tla.push_str(&format!("D{i} == C{}\n", i + 1));
    }
    long_tla.push_str(&format!("D{} == 1\nInit == x = 0\nNext == x' = x\n====\n", long - 1));
    let mut long_cfg = String::from("INIT Init\nNEXT Next\nCONSTANTS\n");
    for i in 0..long {
        long_cfg.push_str(&format!("  C{i} <- D{i}\n"));
    }
    let dir = tlx_testkit::TempDir::with_spec("subst-long", &long_tla, &long_cfg);
    let program = Program::load(&dir.join("SubstLong.tla"), &[]).unwrap();
    let cfg = parse_cfg(&long_cfg).unwrap();
    let raw = raw_subst_map(&program, &cfg);
    let mut checker = SubstAcyclicity::new(&program, &raw);
    let kept = raw.keys().copied().filter(|&id| checker.is_acyclic(id)).count();
    assert_eq!(kept, MAX_SUBST_DEPTH - 1);
    assert!(checker.work_used() < 12_000, "2000-level chain should use linear work, got {}", checker.work_used());
    assert_eq!(collect_const_info(&program, &cfg).len(), MAX_SUBST_DEPTH - 1);
}

#[test]
fn subst_acyclicity_charges_cached_dep_merges_and_cached_height_edges() {
    // 8 leaf constants L0..L7 and 16 constants A0..A15 whose definitions D0..D15
    // all call `Shared` (`<<L0, ..., L7>>`). After D0 scans `Shared` and caches
    // its 8-element dep set + L0..L7 heights, D1..D15 hit cached `def_const_deps`
    // (charging 8 per merge) and cached `heights` (charging 1 per edge).
    let mut tla = String::from("---- MODULE SubstCacheBudget ----\nCONSTANT ");
    let leaves: Vec<String> = (0..8).map(|i| format!("L{i}")).collect();
    let callers: Vec<String> = (0..16).map(|i| format!("A{i}")).collect();
    tla.push_str(&leaves.iter().chain(&callers).cloned().collect::<Vec<_>>().join(", "));
    tla.push_str("\nVARIABLE x\nShared == <<");
    tla.push_str(&leaves.join(", "));
    tla.push_str(">>\n");
    for i in 0..16 {
        tla.push_str(&format!("D{i} == Shared\n"));
    }
    tla.push_str("Init == x = 0\nNext == x' = x\n====\n");
    let mut cfg_src = String::from("INIT Init\nNEXT Next\nCONSTANTS\n");
    for l in &leaves {
        cfg_src.push_str(&format!("  {l} = 1\n"));
    }
    for i in 0..16 {
        cfg_src.push_str(&format!("  A{i} <- D{i}\n"));
    }
    let dir = tlx_testkit::TempDir::with_spec("subst-cache-budget", &tla, &cfg_src);
    let program = Program::load(&dir.join("SubstCacheBudget.tla"), &[]).unwrap();
    let cfg = parse_cfg(&cfg_src).unwrap();
    let raw = raw_subst_map(&program, &cfg);

    // Budget 45 suffices to validate `A0` (scanning `Shared`, caching its 8 deps, and
    // caching `L0..L7` heights), then exhausts on subsequent cached merges / cached height edges.
    let mut tight = SubstAcyclicity::with_budget(&program, &raw, 45);
    let a0 = ConstId(8);
    assert!(tight.is_acyclic(a0), "A0 should succeed and populate caches");
    let mut accepted = 1usize;
    for idx in 9..24 {
        if tight.is_acyclic(ConstId(idx)) {
            accepted += 1;
        }
    }
    assert!(accepted < 4, "cached dep merges and cached height edges must consume budget (accepted {accepted}/16)");
    assert_eq!(tight.budget, 0);

    // Sharing `D0` directly across `A0..A15` hits both `deps_of_def` cache and `heights` cache:
    // each `A_i` still charges 1 root + 1 cached `deps_of_def` + 8 cached `heights` edges = 10 work.
    let mut shared_cfg = String::from("INIT Init\nNEXT Next\nCONSTANTS\n");
    for l in &leaves {
        shared_cfg.push_str(&format!("  {l} = 1\n"));
    }
    for i in 0..16 {
        shared_cfg.push_str(&format!("  A{i} <- D0\n"));
    }
    let shared_cfg = parse_cfg(&shared_cfg).unwrap();
    let shared_raw = raw_subst_map(&program, &shared_cfg);
    let mut edge_tight = SubstAcyclicity::with_budget(&program, &shared_raw, 60);
    assert!(edge_tight.is_acyclic(a0));
    let shared_accepted = (9..24).filter(|&idx| edge_tight.is_acyclic(ConstId(idx))).count();
    assert!(shared_accepted < 5, "cached height edges on shared D0 must consume budget (accepted {shared_accepted}/15)");
}
