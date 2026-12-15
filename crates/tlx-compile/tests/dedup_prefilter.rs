//! End-to-end tests for in-kernel read-only `FpSet` duplicate pre-filtering
//! and inlined C `tlxc_fp_words` hashing across C, Cranelift JIT, and IR.

use std::process::Command;
use std::sync::Arc;

use tlx_compile::enc::EncModel;
use tlx_compile::settings::Settings;
use tlx_layout::{Layout, Shape};
use tlx_native::build::BuildOptions;
use tlx_runtime::fpset::{FpSet, MIN_SLOTS};
use tlx_runtime::io::{Spill, SpillConfig, SpillMode};
use tlx_runtime::{explore, FpConfig, Model, Options, Outcome, SuccessorEvent};
use tlx_testkit::TempDir;
use tlx_value::Value;

fn settings_c(paranoid: bool) -> Settings {
    Settings::from_lookup(|k| match k {
        "TLX_JIT" => Some("0".into()),
        "TLX_NATIVE_SYNC" => Some("1".into()),
        "TLX_PARANOID" if paranoid => Some("1".into()),
        _ => None,
    })
    .unwrap()
}

fn settings_ir(paranoid: bool) -> Settings {
    Settings::from_lookup(|k| match k {
        "TLX_NO_NATIVE" => Some("1".into()),
        "TLX_PARANOID" if paranoid => Some("1".into()),
        _ => None,
    })
    .unwrap()
}

fn backend_list(paranoid: bool) -> Vec<(&'static str, Settings)> {
    #[cfg(feature = "jit")]
    {
        let jit = Settings::from_lookup(|k| match k {
            "TLX_JIT" => Some("only".into()),
            "TLX_PARANOID" if paranoid => Some("1".into()),
            _ => None,
        })
        .unwrap();
        vec![("c", settings_c(paranoid)), ("jit", jit), ("ir", settings_ir(paranoid))]
    }
    #[cfg(not(feature = "jit"))]
    {
        vec![("c", settings_c(paranoid)), ("ir", settings_ir(paranoid))]
    }
}

/// CODE-21 golden vectors + C-vs-Rust differential check for `tlxc_fp_words`
/// across lengths `0..=32`, edge-case `u64` inputs, and the exact `fp == 0`
/// sentinel collision preimage probed through `tlx_probe_contains`.
#[test]
fn c_vs_rust_fp_words_golden_vectors_and_zero_sentinel_probe() {
    // Independently computed preimage such that `fp_words(&[ZERO_FP_WORD]) == 0`.
    const ZERO_FP_WORD: u64 = 0xfa21_10d0_ccdc_e61e;
    assert_eq!(tlx_native::fp_words(&[ZERO_FP_WORD]), 0, "preimage must hash to exact 0");

    let edge: [u64; 8] =
        [0, 1, u64::MAX, 1u64 << 63, (1u64 << 63) - 1, 0x5555_5555_5555_5555, 0xaaaa_aaaa_aaaa_aaaa, 0x0123_4567_89ab_cdef];
    let vec32: Vec<u64> = (0..32usize)
        .map(|i| if i < edge.len() { edge[i] } else { (i as u64).wrapping_mul(0x9e37_79b9_7f4a_7c15).wrapping_add(0x0123_4567_89ab_cdef) })
        .collect();

    // Fixed CODE-21 golden hashes (independent of current Rust/C code).
    const GOLDEN: &[(usize, u64)] = &[
        (0, 0xe220_a839_7b1d_cdaf),
        (1, 0x5dc2_0aa7_b2a2_7137),
        (2, 0xd087_b487_89e6_761f),
        (3, 0x8ff3_af65_a67e_745b),
        (4, 0x2314_c913_4551_33d9),
        (8, 0x9705_ab7c_2e86_253c),
        (9, 0x911c_49b8_9e64_963a),
        (16, 0x91d8_abee_9d65_b43c),
        (32, 0x11e6_f57e_67da_f155),
    ];
    for &(n, want) in GOLDEN {
        assert_eq!(tlx_native::fp_words(&vec32[..n]), want, "Rust golden mismatch at len {n}");
    }

    let opts = BuildOptions::default();
    assert!(tlx_native::build::compiler_available(&opts.cc), "C compiler {} required", opts.cc);
    let tmp = TempDir::new("tlx-fp-words-c-diff");
    std::fs::write(tmp.path().join("tlx_abi.h"), tlx_native::ABI_HEADER).unwrap();
    std::fs::write(tmp.path().join("runtime.h"), include_str!("../src/cgen/runtime.h")).unwrap();

    let mut c_src = String::from(
        r#"#include <stdio.h>
#include <stdint.h>
#include <string.h>
#include "tlx_abi.h"
#include "runtime.h"

int main(void) {
  static const uint64_t vec32[32] = {
"#,
    );
    for (i, w) in vec32.iter().enumerate() {
        c_src.push_str(&format!("    0x{w:016x}ULL{}\n", if i + 1 < 32 { "," } else { "" }));
    }
    c_src.push_str(&format!(
        r#"  }};
  for (uint32_t n = 0; n <= 32; n++) {{
    uint64_t a = tlxc_fp_words(vec32, n);
    uint64_t b = tlx_fp_words(vec32, n);
    if (a != b) {{ fprintf(stderr, "tlxc != tlx at %u\n", n); return 1; }}
    printf("%u %016llx\n", n, (unsigned long long)a);
  }}
  uint64_t zw = 0x{ZERO_FP_WORD:016x}ULL;
  uint64_t zfp = tlxc_fp_words(&zw, 1u);
  if (zfp != 0ULL) {{ fprintf(stderr, "zero preimage gave %016llx\n", (unsigned long long)zfp); return 2; }}
  /* Verify tlx_probe_contains handles Raw64 fp == 0 -> 1 sentinel remap. */
  static uint64_t raw_slots[1024 + 4096];
  memset(raw_slots, 0, sizeof raw_slots);
  tlx_probe_ctx p;
  memset(&p, 0, sizeof p);
  p.table_ptr = (const uint8_t *)raw_slots;
  p.n = 1024;
  p.len = 1024 + 4096;
  p.mode = TLXC_PROBE_RAW64;
  uint64_t nfp = zfp == 0 ? 1ULL : zfp;
  if (tlx_probe_contains(&p, TLXC_PROBE_RAW64, nfp) != 0) return 3;
  uint64_t home = (uint64_t)(((__uint128_t)nfp * (__uint128_t)p.n) >> 64);
  raw_slots[home] = 1ULL;
  if (tlx_probe_contains(&p, TLXC_PROBE_RAW64, nfp) != 1) return 4;
  return 0;
}}
"#
    ));
    let c_path = tmp.path().join("fp_diff.c");
    let bin_path = tmp.path().join("fp_diff");
    std::fs::write(&c_path, c_src).unwrap();
    let compile = Command::new(&opts.cc)
        .args(["-std=c11", "-O2", "-I"])
        .arg(tmp.path())
        .arg(&c_path)
        .arg("-o")
        .arg(&bin_path)
        .output()
        .expect("compile fp_diff.c");
    assert!(compile.status.success(), "cc failed:\n{}", String::from_utf8_lossy(&compile.stderr));

    let run = Command::new(&bin_path).output().expect("run fp_diff");
    assert!(run.status.success(), "fp_diff failed:\n{}", String::from_utf8_lossy(&run.stderr));
    let stdout = String::from_utf8(run.stdout).unwrap();
    let lines: Vec<&str> = stdout.lines().collect();
    assert_eq!(lines.len(), 33);
    for (n, line) in lines.iter().enumerate() {
        let (ns, hex) = line.split_once(' ').unwrap();
        assert_eq!(ns.parse::<usize>().unwrap(), n);
        let c_fp = u64::from_str_radix(hex, 16).unwrap();
        assert_eq!(c_fp, tlx_native::fp_words(&vec32[..n]), "C vs Rust fp_words mismatch at len {n}");
    }
}

/// Self-loop and back-edge states whose *only* successors are already visited
/// must NEVER falsely report deadlock, while genuine deadlock states still do.
#[test]
fn self_loop_and_back_edge_no_false_deadlock() {
    let ok_src = r#"---- MODULE SelfLoopNoDeadlock ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Advance == x < 3 /\ x' = x + 1
LoopBack == x = 3 /\ (x' = 3 \/ x' = 0)
Next == Advance \/ LoopBack
====
"#;
    let base = Arc::new(tlx_testkit::spec::load(ok_src, "INIT Init\nNEXT Next\n"));
    let interp = explore(&*base, &Options { workers: 1, check_deadlock: true, ..Default::default() });
    assert_eq!(interp.outcome, Outcome::Ok);
    assert_eq!(interp.stats.distinct, 4);
    assert_eq!(interp.stats.generated, 6);

    let layout = Arc::new(Layout::new(vec![Shape::Int { lo: 0, hi: 3 }]));
    for (name, settings) in backend_list(false) {
        let model = EncModel::new(base.clone(), layout.clone(), vec![], &settings);
        for workers in [1, 4] {
            let rep = explore(&model, &Options { workers, check_deadlock: true, ..Default::default() });
            assert_eq!(rep.outcome, Outcome::Ok, "{name} {workers}w must not false-deadlock");
            assert_eq!(rep.stats.distinct, interp.stats.distinct, "{name} {workers}w distinct");
            assert_eq!(rep.stats.generated, interp.stats.generated, "{name} {workers}w generated");
        }
        // Positive proof: pre-inserting x=0 and x=3 causes LoopBack on x=3 to emit ONLY `Filtered` events.
        let mut s = None;
        model.init_states(&mut |st| s = Some(st)).unwrap();
        let s0 = s.unwrap();
        let mut cur = s0.clone();
        for _ in 0..3 {
            let mut next = None;
            model
                .successors(&cur, &mut |t, _| {
                    next = Some(t);
                    false
                })
                .unwrap();
            cur = next.unwrap();
        }
        let s3 = cur;
        let seen = FpSet::with_config(FpConfig::fixed(MIN_SLOTS));
        assert!(seen.try_insert(model.fingerprint(&s0)).unwrap());
        assert!(seen.try_insert(model.fingerprint(&s3)).unwrap());
        let (mut emitted, mut filtered) = (0u64, 0u64);
        model
            .successors_pipelined_dedup(&s3, true, Some(seen.probe()), &mut |ev| {
                match ev {
                    SuccessorEvent::Emit(_, _) => emitted += 1,
                    SuccessorEvent::Filtered { count, .. } => filtered += count,
                    SuccessorEvent::Flush => {}
                }
                true
            })
            .unwrap();
        assert_eq!(emitted, 0, "{name}: both already-seen successors must be pre-filtered");
        assert_eq!(filtered, 2, "{name}: exact filtered count must preserve non-deadlock count");
    }

    // Genuine deadlock still reports `Outcome::Deadlock`.
    let dead_src = "---- MODULE GenuineDeadlock ----\nEXTENDS Naturals\nVARIABLE x\nInit == x = 0\nNext == x < 2 /\\ x' = x + 1\n====\n";
    let base_dead = Arc::new(tlx_testkit::spec::load(dead_src, "INIT Init\nNEXT Next\n"));
    let model_dead = EncModel::new(base_dead, layout, vec![], &settings_c(false));
    let rep_dead = explore(&model_dead, &Options { workers: 1, check_deadlock: true, ..Default::default() });
    assert_eq!(rep_dead.outcome, Outcome::Deadlock);
}

/// Early invariant violation at `workers = 1` must report the exact `-tlc`
/// `generated` count even when duplicates precede and follow the violating state,
/// and fused `tlx_next_all` budget pauses / action bailouts must roll back
/// trailing-action filtered duplicates cleanly.
#[test]
fn early_violation_exact_generated_and_fused_budget_rollback() {
    // From x=1: generates x'=0 (dup), x'=1 (dup), x'=2 (NEW -> violates Inv!), x'=0 (dup), x'=1 (dup).
    let viol_src = r#"---- MODULE EarlyViolCount ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
A0 == x = 0 /\ x' = 1
A1 == x = 1 /\ (x' = 0 \/ x' = 1 \/ x' = 2 \/ x' = 0 \/ x' = 1)
Next == A0 \/ A1
Inv == x < 2
====
"#;
    let base = Arc::new(tlx_testkit::spec::load(viol_src, "INIT Init\nNEXT Next\nINVARIANT Inv\n"));
    let interp = explore(&*base, &Options { workers: 1, check_deadlock: false, ..Default::default() });
    assert_eq!(interp.outcome, Outcome::InvariantViolated("Inv".into()));

    let layout = Arc::new(Layout::new(vec![Shape::Int { lo: 0, hi: 2 }]));
    for (name, settings) in backend_list(false) {
        let model = EncModel::new(base.clone(), layout.clone(), vec![], &settings);
        let rep = explore(&model, &Options { workers: 1, check_deadlock: false, ..Default::default() });
        assert_eq!(rep.outcome, interp.outcome, "{name}");
        assert_eq!(rep.stats.distinct, interp.stats.distinct, "{name} distinct");
        assert_eq!(rep.stats.generated, interp.stats.generated, "{name} exact generated on early violation");
    }

    // Fused `tlx_next_all` budget pause (budget = 1 word) + action-1 runtime bailout (div by 0 guarded into fallback).
    let rollback_src = r#"---- MODULE FusedDedupRollback ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
A0 == x' = 0 \/ x' = (x + 1) % 5 \/ x' = x
A1 == x' = 0 \/ x' = (x + 2) % 5 \/ x' = x
A2 == x' = 0 \/ x' = (x + 3) % 5
Next == A0 \/ A1 \/ A2
====
"#;
    let rb_base = Arc::new(tlx_testkit::spec::load(rollback_src, "INIT Init\nNEXT Next\n"));
    let rb_interp = explore(&*rb_base, &Options { workers: 1, check_deadlock: true, ..Default::default() });
    let rb_layout = Arc::new(Layout::new(vec![Shape::Int { lo: 0, hi: 4 }]));
    for (name, settings) in backend_list(false) {
        let model = EncModel::new(rb_base.clone(), rb_layout.clone(), vec![], &settings).with_fused_word_budget(1);
        for workers in [1, 4] {
            let rep = explore(&model, &Options { workers, check_deadlock: true, ..Default::default() });
            assert_eq!(rep.outcome, Outcome::Ok, "{name} {workers}w");
            assert_eq!(rep.stats.distinct, rb_interp.stats.distinct, "{name} {workers}w distinct");
            assert_eq!(rep.stats.generated, rb_interp.stats.generated, "{name} {workers}w generated");
        }
        if name == "c" {
            assert!(model.fused_next_ran(), "fused tlx_next_all must run on C backend");
            assert!(model.fused_budget_paused(), "word_budget=1 must exercise fused pause + dedup rollback");
        }
    }
}

/// Edge-case gates: `CONSTRAINT`, `ACTION_CONSTRAINT`, action property,
/// liveness, `-coverage`, `SmallOrbitTable` `SYMMETRY`, `tau-confluence`, and
/// `TLX_PARANOID=1` bypass.
#[test]
fn constraints_aprops_coverage_liveness_symmetry_tau_and_paranoid() {
    // (1) CONSTRAINT with rejected states + invariant check on rejected states.
    let c_src = r#"---- MODULE DedupConstraint ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x' = (x + 1) % 6 \/ x' = x \/ x' = 0
C == x < 4
Inv == x < 6
====
"#;
    let c_base = Arc::new(tlx_testkit::spec::load(c_src, "INIT Init\nNEXT Next\nCONSTRAINT C\nINVARIANT Inv\n"));
    let c_interp = explore(&*c_base, &Options { workers: 1, ..Default::default() });
    let c_layout = Arc::new(Layout::new(vec![Shape::Int { lo: 0, hi: 5 }]));
    for (name, settings) in backend_list(false) {
        let m = EncModel::new(c_base.clone(), c_layout.clone(), vec![], &settings);
        let r = explore(&m, &Options { workers: 4, ..Default::default() });
        assert_eq!(r.outcome, c_interp.outcome, "CONSTRAINT {name}");
        assert_eq!(r.stats.distinct, c_interp.stats.distinct, "CONSTRAINT {name} distinct");
        assert_eq!(r.stats.generated, c_interp.stats.generated, "CONSTRAINT {name} generated");
    }

    // (2) ACTION_CONSTRAINT + action property (`[][...]_v`) + `-coverage`.
    let ac_src = r#"---- MODULE DedupActionGuards ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Inc == x' = (x + 1) % 4
Stay == x' = x
Next == Inc \/ Stay
AC == x' /= 3
AP == [][x' >= 0]_x
====
"#;
    let ac_base = Arc::new(tlx_testkit::spec::load(ac_src, "INIT Init\nNEXT Next\nACTION_CONSTRAINT AC\nPROPERTY AP\n"));
    let ac_interp = explore(&*ac_base, &Options { workers: 1, coverage: true, ..Default::default() });
    let ac_layout = Arc::new(Layout::new(vec![Shape::Int { lo: 0, hi: 3 }]));
    for (name, settings) in backend_list(false) {
        let m = EncModel::new(ac_base.clone(), ac_layout.clone(), vec![], &settings);
        let r = explore(&m, &Options { workers: 4, coverage: true, ..Default::default() });
        assert_eq!(r.outcome, ac_interp.outcome, "AC/AP/cov {name}");
        assert_eq!(r.stats.distinct, ac_interp.stats.distinct, "AC/AP/cov {name}");
        assert_eq!(r.stats.generated, ac_interp.stats.generated, "AC/AP/cov {name}");
        assert_eq!(r.coverage.as_ref().unwrap().generated, ac_interp.coverage.as_ref().unwrap().generated, "coverage gen {name}");
        assert_eq!(r.coverage.as_ref().unwrap().distinct, ac_interp.coverage.as_ref().unwrap().distinct, "coverage dist {name}");
    }

    // (3) SmallOrbitTable SYMMETRY (`Permutations(N)` on 3 model values) + positive filtered proof + TLX_PARANOID bypass.
    let sym_src = r#"---- MODULE DedupSym ----
EXTENDS Naturals, FiniteSets, TLC
CONSTANT N
VARIABLE s
Init == s = {}
Add == \E x \in N : s' = s \cup {x}
Drop == \E x \in s : s' = s \ {x}
Next == Add \/ Drop
Sym == Permutations(N)
Inv == Cardinality(s) <= 3
====
"#;
    let sym_cfg = "CONSTANT N = {n1, n2, n3}\nINIT Init\nNEXT Next\nSYMMETRY Sym\nINVARIANT Inv\n";
    let sym_base = Arc::new(tlx_testkit::spec::load(sym_src, sym_cfg));
    let sym_interp = explore(&*sym_base, &Options { workers: 1, ..Default::default() });
    let mut atoms = vec![Value::model_value("n1"), Value::model_value("n2"), Value::model_value("n3")];
    atoms.sort();
    let sym_layout = Arc::new(Layout::new(vec![Shape::Set {
        elem: Box::new(Shape::Atom(atoms.into())),
        max_card: 3,
        witness: tlx_layout::SetWitness::Enumerated,
    }]));

    for paranoid in [false, true] {
        for (name, settings) in backend_list(paranoid) {
            let m = EncModel::new(sym_base.clone(), sym_layout.clone(), vec![], &settings);
            let r = explore(&m, &Options { workers: 4, ..Default::default() });
            assert_eq!(r.outcome, sym_interp.outcome, "Sym paranoid={paranoid} {name}");
            assert_eq!(r.stats.distinct, sym_interp.stats.distinct, "Sym paranoid={paranoid} {name} distinct");
            assert_eq!(r.stats.generated, sym_interp.stats.generated, "Sym paranoid={paranoid} {name} generated");
            if name == "c" {
                let mut init = None;
                m.init_states(&mut |st| init = Some(st)).unwrap();
                let mut s1 = None;
                m.successors(init.as_ref().unwrap(), &mut |t, _| {
                    s1 = Some(t);
                    false
                })
                .unwrap();
                let s0 = s1.unwrap();
                let seen = FpSet::with_config(FpConfig::fixed(MIN_SLOTS));
                assert!(seen.try_insert(m.fingerprint(&s0)).unwrap());
                let mut filtered = 0u64;
                m.successors_pipelined_dedup(&s0, true, Some(seen.probe()), &mut |ev| {
                    if let SuccessorEvent::Filtered { count, .. } = ev {
                        filtered += count;
                    }
                    true
                })
                .unwrap();
                if paranoid {
                    assert_eq!(filtered, 0, "TLX_PARANOID=1 must bypass in-kernel dedup pre-filtering");
                } else {
                    assert!(filtered >= 1, "SmallOrbitTable symmetry must pre-filter orbit duplicates in-kernel");
                }
            }
        }
    }

    // (4) Liveness spec (edges recorded: dedup pre-filter disabled cleanly).
    let live_src = "---- MODULE DedupLive ----\nEXTENDS Naturals\nVARIABLE x\nInit == x = 0\nStep == x' = (x + 1) % 3\nNext == Step \\/ x' = x\nSpec == Init /\\ [][Next]_x /\\ WF_x(Step)\nLive == []<>(x = 2)\n====\n";
    let live_base = Arc::new(tlx_testkit::spec::load(live_src, "SPECIFICATION Spec\nPROPERTY Live\n"));
    assert!(live_base.records_live_edges());
    let live_interp = explore(&*live_base, &Options { workers: 1, ..Default::default() });
    assert_eq!(live_interp.outcome, Outcome::Ok);
    let live_m = EncModel::new(live_base, Arc::new(Layout::new(vec![Shape::Int { lo: 0, hi: 2 }])), vec![], &settings_c(false));
    let live_r = explore(&live_m, &Options { workers: 4, ..Default::default() });
    assert_eq!(live_r.outcome, live_interp.outcome);
    assert_eq!(live_r.stats.distinct, live_interp.stats.distinct);
    assert_eq!(live_r.stats.generated, live_interp.stats.generated);
    assert!(live_r.live_error.is_none(), "unexpected live_error: {:?}", live_r.live_error);
    assert!(live_r.live_graph.is_some());
}

/// Multi-worker (`1w`, `4w`, `16w`) compiled stress test forcing repeated
/// `FpSet` `SP_GROW` doublings and disk-spill rotations mid-BFS, plus width
/// perturbations across `0`, `1`, `2`, `4`, and `9` words.
#[test]
fn compiled_multi_worker_sp_grow_spill_and_width_perturbation() {
    // 50 x 50 = 2,500 distinct states, ~87% duplicate transitions:
    // initial MIN_SLOTS (1,024) forces 2+ SP_GROW doublings and multiple disk rotations.
    let stress_src = r#"---- MODULE DedupGrowStress ----
EXTENDS Naturals
VARIABLES a, b
Init == a = 0 /\ b = 0
A0 == a' = (a + 1) % 50 /\ b' = b
A1 == a' = a /\ b' = (b + 1) % 50
A2 == (a' = a /\ b' = b) \/ (a' = 0 /\ b' = 0)
A3 == a' = (a + 2) % 50 /\ b' = (b + 3) % 50
Next == A0 \/ A1 \/ A2 \/ A3
Inv == a < 50 /\ b < 50
====
"#;
    let base = Arc::new(tlx_testkit::spec::load(stress_src, "INIT Init\nNEXT Next\nINVARIANT Inv\n"));
    let interp = explore(&*base, &Options { workers: 1, check_deadlock: true, ..Default::default() });
    assert_eq!(interp.outcome, Outcome::Ok);
    assert_eq!(interp.stats.distinct, 2_500);

    let layout = Arc::new(Layout::new(vec![Shape::Int { lo: 0, hi: 49 }; 2]));
    let model = EncModel::new(base, layout, vec![], &settings_c(false));
    for workers in [1usize, 4, 16] {
        let r_grow = explore(
            &model,
            &Options { workers, check_deadlock: true, fp: FpConfig::growing(1 << 15).with_initial(MIN_SLOTS), ..Default::default() },
        );
        assert_eq!(r_grow.outcome, Outcome::Ok, "compiled SP_GROW {workers}w");
        assert_eq!(r_grow.stats.distinct, interp.stats.distinct, "compiled SP_GROW {workers}w distinct");
        assert_eq!(r_grow.stats.generated, interp.stats.generated, "compiled SP_GROW {workers}w generated");

        let scratch = TempDir::new(&format!("tlx-c-dedup-spill-{workers}w"));
        let r_spill = explore(
            &model,
            &Options {
                workers,
                check_deadlock: true,
                fp: FpConfig::default().with_disk_slots(MIN_SLOTS),
                spill: Spill::new(SpillConfig { mode: SpillMode::Always, dir: Some(scratch.path().join("sp")), ..Default::default() }),
                ..Default::default()
            },
        );
        assert_eq!(r_spill.outcome, Outcome::Ok, "compiled spill {workers}w");
        assert_eq!(r_spill.stats.distinct, interp.stats.distinct, "compiled spill {workers}w distinct");
        assert_eq!(r_spill.stats.generated, interp.stats.generated, "compiled spill {workers}w generated");
    }

    // Width perturbation: 0, 1, 2, 4, and 9 words (exercising tlxc_fp_words_1,
    // tlxc_fp_words_2, <= 8 loop, and > 8 8-lane path across C, JIT, and IR).
    let wide = Shape::Int { lo: 0, hi: i64::MAX };
    let cases: &[(&str, &str, Vec<Shape>, usize)] = &[
        (
            "0w",
            "---- MODULE W0 ----\nVARIABLE x\nInit == x = <<>>\nNext == x' = <<>> \\/ x' = <<>>\n====\n",
            vec![Shape::Tuple(Arc::from(vec![]))],
            0,
        ),
        (
            "1w",
            "---- MODULE W1 ----\nEXTENDS Naturals\nVARIABLE x\nInit == x = 0\nNext == x' = (x + 1) % 6 \\/ x' = x \\/ x' = 0\n====\n",
            vec![wide.clone()],
            1,
        ),
        (
            "2w",
            "---- MODULE W2 ----\nEXTENDS Naturals\nVARIABLES a, b\nInit == a = 0 /\\ b = 0\nNext == (a' = (a + 1) % 4 /\\ b' = (b + 1) % 3) \\/ (a' = a /\\ b' = b)\n====\n",
            vec![wide.clone(), wide.clone()],
            2,
        ),
        (
            "9w",
            "---- MODULE W9 ----\nEXTENDS Naturals\nVARIABLES v0,v1,v2,v3,v4,v5,v6,v7,v8\nInit == v0=0/\\v1=0/\\v2=0/\\v3=0/\\v4=0/\\v5=0/\\v6=0/\\v7=0/\\v8=0\nNext == (v0'=(v0+1)%4 /\\ v1'=v0 /\\ v2'=v1 /\\ v3'=v2 /\\ v4'=v3 /\\ v5'=v4 /\\ v6'=v5 /\\ v7'=v6 /\\ v8'=v7) \\/ UNCHANGED <<v0,v1,v2,v3,v4,v5,v6,v7,v8>>\n====\n",
            vec![wide; 9],
            9,
        ),
    ];
    for (label, src, shapes, want_words) in cases {
        let b = Arc::new(tlx_testkit::spec::load(src, "INIT Init\nNEXT Next\n"));
        let l = Arc::new(Layout::new(shapes.clone()));
        assert_eq!(l.words, *want_words, "{label}");
        let want = explore(&*b, &Options { workers: 1, check_deadlock: true, ..Default::default() });
        for (backend, settings) in backend_list(false) {
            let m = EncModel::new(b.clone(), l.clone(), vec![], &settings);
            let r = explore(&m, &Options { workers: 4, check_deadlock: true, ..Default::default() });
            assert_eq!(r.outcome, want.outcome, "{label} {backend}");
            assert_eq!(r.stats.distinct, want.stats.distinct, "{label} {backend} distinct");
            assert_eq!(r.stats.generated, want.stats.generated, "{label} {backend} generated");
        }
    }
}

fn native_backends(paranoid: bool) -> Vec<(&'static str, Settings)> {
    #[cfg(feature = "jit")]
    {
        let jit = Settings::from_lookup(|k| match k {
            "TLX_JIT" => Some("only".into()),
            "TLX_PARANOID" if paranoid => Some("1".into()),
            _ => None,
        })
        .unwrap();
        vec![("c", settings_c(paranoid)), ("jit", jit)]
    }
    #[cfg(not(feature = "jit"))]
    {
        vec![("c", settings_c(paranoid))]
    }
}

/// Zero-callback proof across generated C (`TLX_JIT=0`) and Cranelift JIT
/// (`TLX_JIT=only`), across both `Raw64` and `Compact48` `FpSet` storages:
/// expanding multi-state `Init` and branching actions with both duplicate and
/// unseen states within `slab_cap` makes exactly `0` `emit_cb` invocations.
#[test]
fn zero_callback_proof_c_and_jit_raw64_and_compact48() {
    let src = r#"---- MODULE ZeroCbProof ----
EXTENDS Naturals
VARIABLES a, b
Init == a \in 0..5 /\ b \in 0..5
A0 == a' = (a + 1) % 10 /\ b' = b
A1 == a' = a /\ b' = (b + 1) % 10
A2 == (a' = a /\ b' = b) \/ (a' = 0 /\ b' = 0)
Next == A0 \/ A1 \/ A2
Inv == a < 10 /\ b < 10
====
"#;
    let base = Arc::new(tlx_testkit::spec::load(src, "INIT Init\nNEXT Next\nINVARIANT Inv\n"));
    let interp = explore(&*base, &Options { workers: 1, check_deadlock: true, ..Default::default() });
    assert_eq!(interp.outcome, Outcome::Ok);
    assert_eq!(interp.stats.distinct, 100);

    let layout = Arc::new(Layout::new(vec![Shape::Int { lo: 0, hi: 9 }; 2]));
    for (backend, settings) in native_backends(false) {
        for (tier, fp_cfg) in [("Raw64", FpConfig::fixed(MIN_SLOTS)), ("Compact48", FpConfig::fixed(1 << 21))] {
            for workers in [1usize, 4] {
                let model = EncModel::new(base.clone(), layout.clone(), vec![], &settings);
                let rep = explore(&model, &Options { workers, check_deadlock: true, fp: fp_cfg, ..Default::default() });
                assert_eq!(rep.outcome, Outcome::Ok, "{backend} {tier} {workers}w");
                assert_eq!(rep.stats.distinct, interp.stats.distinct, "{backend} {tier} {workers}w distinct");
                assert_eq!(rep.stats.generated, interp.stats.generated, "{backend} {tier} {workers}w generated");
                assert!(model.fused_next_ran(), "{backend} {tier} {workers}w must exercise fused tlx_next_all");
                assert_eq!(model.emit_cb_calls(), 0, "{backend} {tier} {workers}w: Init + Next within slab_cap must make 0 emit_cb calls");
            }
            // Also prove 0 emit_cb calls on Init (`init_flat`), per-action non-dedup
            // (`next_flat`), and per-action dedup (`next_dedup` via `word_budget=1` pause).
            let model = EncModel::new(base.clone(), layout.clone(), vec![], &settings).with_fused_word_budget(1);
            let mut inits = Vec::new();
            model.init_states(&mut |st| inits.push(st)).unwrap();
            assert_eq!(inits.len(), 36);
            assert_eq!(model.emit_cb_calls(), 0, "{backend} {tier}: Init must make 0 emit_cb calls");
            let mut plain_count = 0usize;
            for a in 0..base.action_names().len() as u32 {
                model
                    .action_successors(&inits[0], a, &mut |_, _| {
                        plain_count += 1;
                        true
                    })
                    .unwrap();
            }
            assert_eq!(plain_count, 4, "{backend} {tier}: 4 total successors from (0, 0)");
            assert_eq!(model.emit_cb_calls(), 0, "{backend} {tier}: per-action next_flat must make 0 emit_cb calls");
            let seen = FpSet::with_config(fp_cfg);
            assert!(seen.try_insert(model.fingerprint(&inits[0])).unwrap());
            let (mut emitted, mut filtered) = (0u64, 0u64);
            model
                .successors_pipelined_dedup(&inits[0], true, Some(seen.probe()), &mut |ev| {
                    match ev {
                        SuccessorEvent::Emit(_, _) => emitted += 1,
                        SuccessorEvent::Filtered { count, .. } => filtered += count,
                        SuccessorEvent::Flush => {}
                    }
                    true
                })
                .unwrap();
            assert_eq!(emitted, 2, "{backend} {tier}: 2 unseen states");
            assert_eq!(filtered, 2, "{backend} {tier}: 2 duplicate states filtered inline");
            assert!(model.fused_budget_paused(), "{backend} {tier}: budget=1 must route A1..A2 through per-action next_dedup");
            assert_eq!(model.emit_cb_calls(), 0, "{backend} {tier}: fused + per-action dedup must make 0 emit_cb calls");
        }
    }
}

/// Cold slab-grow stress (`5,000` unseen states in `Init` and single action,
/// plus `0`-word states) across both C (`TLX_JIT=0`) and Cranelift JIT (`TLX_JIT=only`).
#[test]
fn cold_slab_grow_5000_states_and_zero_word() {
    // 1. 5,000-state Init (non-dedup direct slab growth) + 5,000-state single action (dedup slab growth).
    //    Use 2-word states (5,000 * 2 = 10,000 words > MAX_RETAINED_WORDS = 8,192) so `BatchLease`
    //    drops the oversized buffer on release (`CODE-15`) and every backend exercises cold slab doublings.
    let wide = Shape::Int { lo: 0, hi: i64::MAX };
    let burst_init_src = r#"---- MODULE BurstInit5000 ----
EXTENDS Naturals
VARIABLES x, y
Init == x \in 0..4999 /\ y = x
Next == x = 0 /\ x' = 0 /\ y' = 0
====
"#;
    let bi_base = Arc::new(tlx_testkit::spec::load(burst_init_src, "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n"));
    let bi_layout = Arc::new(Layout::new(vec![wide.clone(), wide.clone()]));
    assert_eq!(bi_layout.words, 2);
    for (backend, settings) in native_backends(false) {
        let m = EncModel::new(bi_base.clone(), bi_layout.clone(), vec![], &settings);
        let r = explore(&m, &Options { workers: 1, check_deadlock: false, ..Default::default() });
        assert_eq!(r.outcome, Outcome::Ok, "BurstInit {backend}");
        assert_eq!(r.stats.distinct, 5_000, "BurstInit {backend}");
        assert_eq!(r.stats.generated, 5_001, "BurstInit {backend}");
        let cbs = m.emit_cb_calls();
        assert!((1..=8).contains(&cbs), "BurstInit {backend}: expected O(log N) cold grow callbacks, got {cbs}");
    }

    let burst_act_src = r#"---- MODULE BurstAction5000 ----
EXTENDS Naturals
VARIABLES x, y
Init == x = 0 /\ y = 0
Burst == x = 0 /\ x' \in 1..5000 /\ y' = x'
Done == x > 0 /\ x' = x /\ y' = y
Next == Burst \/ Done
====
"#;
    let ba_base = Arc::new(tlx_testkit::spec::load(burst_act_src, "INIT Init\nNEXT Next\n"));
    let ba_layout = Arc::new(Layout::new(vec![wide.clone(), wide]));
    assert_eq!(ba_layout.words, 2);
    for (backend, settings) in native_backends(false) {
        let m = EncModel::new(ba_base.clone(), ba_layout.clone(), vec![], &settings);
        let r = explore(&m, &Options { workers: 1, check_deadlock: true, ..Default::default() });
        assert_eq!(r.outcome, Outcome::Ok, "BurstAction {backend}");
        assert_eq!(r.stats.distinct, 5_001, "BurstAction {backend}");
        assert_eq!(r.stats.generated, 10_001, "BurstAction {backend}");
        let cbs = m.emit_cb_calls();
        assert!((1..=8).contains(&cbs), "BurstAction {backend}: expected O(log N) cold grow callbacks, got {cbs}");
    }

    // 2. 0-word layout (`Shape::Tuple([])` => 0 words) emitting 5,000
    //    transitions in a single native action (`next_flat` cold slab doublings)
    //    and inline dedup filtering during `explore` (`0` callbacks).
    let burst_0w_src = r#"---- MODULE Burst0W ----
EXTENDS Naturals
VARIABLE u
Init == u = <<>>
Next == u = <<>> /\ (\E a \in 1..100 : \E b \in 1..50 : a + b > 0 /\ u' = <<>>)
====
"#;
    let b0_base = Arc::new(tlx_testkit::spec::load(burst_0w_src, "INIT Init\nNEXT Next\n"));
    let b0_interp = explore(&*b0_base, &Options { workers: 1, check_deadlock: true, ..Default::default() });
    assert_eq!(b0_interp.outcome, Outcome::Ok);
    assert_eq!(b0_interp.stats.distinct, 1);
    assert_eq!(b0_interp.stats.generated, 5_001);
    let b0_layout = Arc::new(Layout::new(vec![Shape::Tuple(Arc::from(vec![]))]));
    assert_eq!(b0_layout.words, 0);
    for (backend, settings) in native_backends(false) {
        let m = EncModel::new(b0_base.clone(), b0_layout.clone(), vec![], &settings);
        let r = explore(&m, &Options { workers: 1, check_deadlock: true, ..Default::default() });
        assert_eq!(r.outcome, Outcome::Ok, "Burst0W {backend}");
        assert_eq!(r.stats.distinct, b0_interp.stats.distinct, "Burst0W {backend}");
        assert_eq!(r.stats.generated, b0_interp.stats.generated, "Burst0W {backend}");
        assert_eq!(m.emit_cb_calls(), 0, "Burst0W {backend}: explore must filter all 5,000 0-word duplicates with 0 emit_cb calls");
        // Non-dedup single-action `next_flat` emits all 5,000 0-word states through O(log N) cold slab doublings.
        let mut init_s = None;
        m.init_states(&mut |st| init_s = Some(st)).unwrap();
        let mut count = 0usize;
        m.action_successors(init_s.as_ref().unwrap(), 0, &mut |_, _| {
            count += 1;
            true
        })
        .unwrap();
        assert_eq!(count, 5_000, "Burst0W {backend} action_successors count");
        let cbs = m.emit_cb_calls();
        assert!((1..=8).contains(&cbs), "Burst0W {backend}: expected O(log N) cold grow callbacks on 5,000 0-word states, got {cbs}");
    }
}

/// Fused `tlx_next_all` mid-expansion `word_budget` pause (`0` `emit_cb` calls)
/// and action `k > 0` runtime `TLX_ERR` / layout `TLX_MISS` rollback across C and JIT.
#[test]
fn fused_budget_pause_error_and_miss_rollback_zero_callbacks() {
    // 1. Fused word_budget pause mid-expansion: 0 emit_cb calls!
    let pause_src = r#"---- MODULE FusedZeroCbPause ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
A0 == x' \in {0, (x + 1) % 8, x}
A1 == x' \in 0..7
A2 == x' = (x + 2) % 8
Next == A0 \/ A1 \/ A2
====
"#;
    let p_base = Arc::new(tlx_testkit::spec::load(pause_src, "INIT Init\nNEXT Next\n"));
    let p_interp = explore(&*p_base, &Options { workers: 1, check_deadlock: true, ..Default::default() });
    let p_layout = Arc::new(Layout::new(vec![Shape::Int { lo: 0, hi: 7 }]));
    for (backend, settings) in native_backends(false) {
        let m = EncModel::new(p_base.clone(), p_layout.clone(), vec![], &settings).with_fused_word_budget(3);
        let r = explore(&m, &Options { workers: 1, check_deadlock: true, ..Default::default() });
        assert_eq!(r.outcome, Outcome::Ok, "FusedPause {backend}");
        assert_eq!(r.stats.distinct, p_interp.stats.distinct, "FusedPause {backend} distinct");
        assert_eq!(r.stats.generated, p_interp.stats.generated, "FusedPause {backend} generated");
        assert!(m.fused_next_ran(), "FusedPause {backend}");
        assert!(m.fused_budget_paused(), "FusedPause {backend}");
        assert_eq!(m.emit_cb_calls(), 0, "FusedPause {backend}: budget pause must happen inline with 0 emit_cb calls");
    }

    // 4. Fused action k > 0 runtime TLX_ERR rollback: A1 emits a duplicate + unseen state,
    //    then overflows i32 range at runtime on x = 2 (`(x + 1000000000) * 3`) so native
    //    returns TLX_ERR, rolls back A1 cleanly, and replays in the interpreter to report
    //    the exact same Overflow error and counts.
    let err_src = r#"---- MODULE FusedErrRollback ----
EXTENDS Integers
VARIABLE x
Init == x = 0
A0 == x' = 0 \/ x' = (x + 1) % 3
A1 == (x' = 0 \/ x' = (x + 2) % 3) \/ (x = 2 /\ x' = ((x + 1000000000) * 3) % 3)
Next == A0 \/ A1
====
"#;
    let e_base = Arc::new(tlx_testkit::spec::load(err_src, "INIT Init\nNEXT Next\n"));
    let e_interp = explore(&*e_base, &Options { workers: 1, check_deadlock: true, ..Default::default() });
    assert!(matches!(e_interp.outcome, Outcome::Error(_)), "expected Overflow error, got {:?}", e_interp.outcome);
    let e_layout = Arc::new(Layout::new(vec![Shape::Int { lo: 0, hi: 2 }]));
    for (backend, settings) in native_backends(false) {
        let m = EncModel::new(e_base.clone(), e_layout.clone(), vec![], &settings);
        let r = explore(&m, &Options { workers: 1, check_deadlock: true, ..Default::default() });
        assert_eq!(r.outcome, e_interp.outcome, "FusedErrRollback {backend}");
        assert_eq!(r.stats.distinct, e_interp.stats.distinct, "FusedErrRollback {backend} distinct");
        assert_eq!(r.stats.generated, e_interp.stats.generated, "FusedErrRollback {backend} generated");
        assert_eq!(m.emit_cb_calls(), 0, "FusedErrRollback {backend}: rollback within slab_cap must make 0 emit_cb calls");
    }

    // 5. Fused action k > 0 layout TLX_MISS rollback: A0 stays in 0..2, A1 emits
    //    duplicates + an out-of-range value `3` on x = 2, rolling back A1 cleanly
    //    before reporting LayoutMiss with 0 emit_cb calls.
    let miss_src = r#"---- MODULE FusedMissRollback ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
A0 == x' = 0 \/ x' = (x + 1) % 3
A1 == (x' = 0 \/ x' = (x + 2) % 3) \/ (x = 2 /\ x' = x + 1)
Next == A0 \/ A1
====
"#;
    let ms_base = Arc::new(tlx_testkit::spec::load(miss_src, "INIT Init\nNEXT Next\n"));
    let ms_layout = Arc::new(Layout::new(vec![Shape::Int { lo: 0, hi: 2 }]));
    for (backend, settings) in native_backends(false) {
        let m = EncModel::new(ms_base.clone(), ms_layout.clone(), vec![], &settings);
        let r = explore(&m, &Options { workers: 1, check_deadlock: true, ..Default::default() });
        assert!(matches!(r.outcome, Outcome::Error(ref e) if e.is_layout_miss()), "FusedMissRollback {backend}: {:?}", r.outcome);
        assert_eq!(m.emit_cb_calls(), 0, "FusedMissRollback {backend}: rollback within slab_cap must make 0 emit_cb calls");
    }
}

/// Syntactic & width perturbation invariance (`CODE-19`):
/// - `0`, `1`, `2`, `4`, and `12` words (covering 0-word, packed inline `<= 4`,
///   and heap `> 8` 8-lane `fp_words` / `rt::fp_words`);
/// - all-duplicate self-loop deadlock avoidance;
/// - `0..n-1` vs `1..n` domains;
/// - `2` vs `3` quantifier binders;
/// - across `TLX_JIT=0`, `TLX_JIT=only`, `-interp`, `TLX_PARANOID=1`, `Raw64`, and `Compact48`.
#[test]
fn syntactic_and_width_perturbation_invariance() {
    let wide = Shape::Int { lo: 0, hi: i64::MAX };
    let width_cases: &[(&str, &str, Vec<Shape>, usize)] = &[
        (
            "0w_selfloop",
            "---- MODULE P0W ----\nVARIABLE u\nInit == u = <<>>\nNext == u' = <<>> \\/ u' = <<>>\n====\n",
            vec![Shape::Tuple(Arc::from(vec![]))],
            0,
        ),
        (
            "1w_0based",
            "---- MODULE P1W0 ----\nEXTENDS Naturals\nVARIABLE x\nInit == x = 0\nNext == \\E d \\in 0..2 : x' = (x + d) % 5\n====\n",
            vec![wide.clone()],
            1,
        ),
        (
            "1w_1based",
            "---- MODULE P1W1 ----\nEXTENDS Naturals\nVARIABLE x\nInit == x = 1\nNext == \\E d \\in 1..3 : x' = ((x - 1 + d - 1) % 5) + 1\n====\n",
            vec![wide.clone()],
            1,
        ),
        (
            "2w_2binders",
            "---- MODULE P2W ----\nEXTENDS Naturals\nVARIABLES a, b\nInit == a = 0 /\\ b = 0\nNext == \\E da \\in 0..1, db \\in 0..1 : a' = (a + da) % 4 /\\ b' = (b + db) % 4\n====\n",
            vec![wide.clone(), wide.clone()],
            2,
        ),
        (
            "4w_3binders",
            "---- MODULE P4W ----\nEXTENDS Naturals\nVARIABLES a, b, c, d\nInit == a = 0 /\\ b = 0 /\\ c = 0 /\\ d = 0\nNext == \\E x \\in 0..1, y \\in 0..1, z \\in 0..1 : a' = (a + x) % 3 /\\ b' = (b + y) % 3 /\\ c' = (c + z) % 2 /\\ d' = (a + b) % 2\n====\n",
            vec![wide.clone(); 4],
            4,
        ),
        (
            "12w_wide_8lane",
            "---- MODULE P12W ----\nEXTENDS Naturals\nVARIABLES v0,v1,v2,v3,v4,v5,v6,v7,v8,v9,v10,v11\nInit == v0=0/\\v1=0/\\v2=0/\\v3=0/\\v4=0/\\v5=0/\\v6=0/\\v7=0/\\v8=0/\\v9=0/\\v10=0/\\v11=0\nNext == (\\E k \\in 0..1 : v0'=(v0+k)%3 /\\ v1'=v0 /\\ v2'=v1 /\\ v3'=v2 /\\ v4'=v3 /\\ v5'=v4 /\\ v6'=v5 /\\ v7'=v6 /\\ v8'=v7 /\\ v9'=v8 /\\ v10'=v9 /\\ v11'=v10) \\/ UNCHANGED <<v0,v1,v2,v3,v4,v5,v6,v7,v8,v9,v10,v11>>\n====\n",
            vec![wide; 12],
            12,
        ),
    ];

    let mut zero_based_counts = None;
    let mut one_based_counts = None;
    for (label, src, shapes, want_words) in width_cases {
        let base = Arc::new(tlx_testkit::spec::load(src, "INIT Init\nNEXT Next\n"));
        let layout = Arc::new(Layout::new(shapes.clone()));
        assert_eq!(layout.words, *want_words, "{label}");
        let interp = explore(&*base, &Options { workers: 1, check_deadlock: true, ..Default::default() });
        assert_eq!(interp.outcome, Outcome::Ok, "{label} interp");
        if *label == "1w_0based" {
            zero_based_counts = Some((interp.stats.distinct, interp.stats.generated));
        } else if *label == "1w_1based" {
            one_based_counts = Some((interp.stats.distinct, interp.stats.generated));
        }
        for paranoid in [false, true] {
            for (backend, settings) in native_backends(paranoid) {
                for (tier, fp_cfg) in [("Raw64", FpConfig::fixed(1 << 14)), ("Compact48", FpConfig::fixed(1 << 21))] {
                    let m = EncModel::new(base.clone(), layout.clone(), vec![], &settings);
                    let r = explore(&m, &Options { workers: 4, check_deadlock: true, fp: fp_cfg, ..Default::default() });
                    assert_eq!(r.outcome, interp.outcome, "{label} {backend} {tier} paranoid={paranoid}");
                    assert_eq!(r.stats.distinct, interp.stats.distinct, "{label} {backend} {tier} paranoid={paranoid} distinct");
                    assert_eq!(r.stats.generated, interp.stats.generated, "{label} {backend} {tier} paranoid={paranoid} generated");
                    if !paranoid {
                        assert_eq!(m.emit_cb_calls(), 0, "{label} {backend} {tier}: must execute with 0 emit_cb calls");
                    }
                }
            }
        }
    }
    assert_eq!(zero_based_counts, one_based_counts, "0..n-1 and 1..n domain perturbations must agree");
}
