//! End-to-end tests for inline C `SmallOrbitTable` `WordPerm` canonicalization
//! (`tlxc_small_orbit_fp`) and direct `fp_fn` symmetry pre-filtering in
//! `ProbeCtx` across C (`TLX_JIT=0`), Cranelift JIT (`TLX_JIT=only`),
//! `Raw64`, `Compact48`, `TLX_PARANOID=1`, and `-interp`.

use std::collections::HashSet;
use std::sync::Arc;

use tlx_compile::enc::EncModel;
use tlx_compile::settings::Settings;
use tlx_eval::InterpModel;
use tlx_layout::infer::{Hints, Observer};
use tlx_layout::{FcnWitness, Layout, Shape};
use tlx_runtime::fpset::MIN_SLOTS;
use tlx_runtime::{explore, FpConfig, Model, Options, Outcome};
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

fn infer_layout(base: &InterpModel) -> Arc<Layout> {
    let mut obs = Observer::new(base.ip.prog.vars.len());
    let mut seen = HashSet::new();
    let mut frontier = Vec::new();
    base.init_states(&mut |s| {
        obs.observe(&s.vals);
        if seen.insert(base.fingerprint(&s)) {
            frontier.push(s);
        }
    })
    .unwrap();
    let mut idx = 0;
    while idx < frontier.len() {
        let cur = frontier[idx].clone();
        idx += 1;
        base.successors(&cur, &mut |t, _| {
            obs.observe(&t.vals);
            if seen.insert(base.fingerprint(&t)) {
                frontier.push(t);
            }
            true
        })
        .unwrap();
    }
    let shapes = obs.finalize(&Hints::default());
    Arc::new(Layout::new(shapes))
}

fn check_symmetry_model(label: &str, base: Arc<InterpModel>, layout: Arc<Layout>, want_strategy: &str, expect_zero_cb: bool) {
    let interp = explore(&*base, &Options { workers: 1, check_deadlock: true, ..Default::default() });
    assert_eq!(interp.outcome, Outcome::Ok, "{label}: interp outcome");
    assert!(interp.stats.distinct > 0, "{label}: non-empty state space");

    for (backend, settings) in native_backends(false) {
        let raw64_slots = (interp.stats.distinct as usize).saturating_mul(2).max(MIN_SLOTS).next_power_of_two();
        for (tier, fp_cfg) in [("Raw64", FpConfig::fixed(raw64_slots)), ("Compact48", FpConfig::fixed(1 << 21))] {
            for workers in [1usize, 4] {
                let model = EncModel::new(base.clone(), layout.clone(), vec![], &settings);
                assert_eq!(model.dedup_strategy(), want_strategy, "{label} {backend} {tier} {workers}w strategy");
                let rep = explore(&model, &Options { workers, check_deadlock: true, fp: fp_cfg, ..Default::default() });
                assert_eq!(rep.outcome, interp.outcome, "{label} {backend} {tier} {workers}w outcome");
                assert_eq!(rep.stats.distinct, interp.stats.distinct, "{label} {backend} {tier} {workers}w distinct");
                assert_eq!(rep.stats.generated, interp.stats.generated, "{label} {backend} {tier} {workers}w generated");
                if expect_zero_cb {
                    assert_eq!(model.emit_cb_calls(), 0, "{label} {backend} {tier} {workers}w must execute 0 emit_cb calls");
                }
            }
        }
    }

    // Cross-check under `TLX_PARANOID=1` on both C and JIT (`dedup_strategy == "none"`).
    for (backend, settings) in native_backends(true) {
        let model = EncModel::new(base.clone(), layout.clone(), vec![], &settings);
        assert_eq!(model.dedup_strategy(), "none", "{label} paranoid {backend} must bypass dedup");
        let rep = explore(&model, &Options { workers: 2, check_deadlock: true, ..Default::default() });
        assert_eq!(rep.outcome, interp.outcome, "{label} paranoid {backend} outcome");
        assert_eq!(rep.stats.distinct, interp.stats.distinct, "{label} paranoid {backend} distinct");
        assert_eq!(rep.stats.generated, interp.stats.generated, "{label} paranoid {backend} generated");
    }
}

/// Zero-`emit_cb` verification on PaxosCommit-style (`S_3 x S_2`) and
/// MCKVSSafetySmall-style (`S_2 x S_2 x S_3`, packed nested composites)
/// `SmallOrbitTable` models across C (`TLX_JIT=0`), JIT (`TLX_JIT=only`),
/// `Raw64`, `Compact48`, and `TLX_PARANOID=1`.
#[test]
fn zero_emit_cb_small_orbit_paxos_and_mckvs_models() {
    // 1. PaxosCommit-style multi-factor symmetry (`S_3 x S_2`, |G| = 12):
    //    resource managers + acceptors, high duplicate rate (~90%).
    let paxos_src = r#"---- MODULE PaxosOrbitSmall ----
EXTENDS Naturals, FiniteSets, TLC
CONSTANTS RM, Acceptor
VARIABLES rmState, msgs
Init ==
  /\ rmState = [r \in RM |-> "working"]
  /\ msgs = {}
Prepare(r) ==
  /\ rmState[r] = "working"
  /\ rmState' = [rmState EXCEPT ![r] = "prepared"]
  /\ msgs' = msgs \cup {[type |-> "1a", rm |-> r]}
Vote(a, r) ==
  /\ [type |-> "1a", rm |-> r] \in msgs
  /\ msgs' = msgs \cup {[type |-> "2a", rm |-> r, acc |-> a]}
  /\ UNCHANGED rmState
Decide(r) ==
  /\ rmState[r] = "prepared"
  /\ \E a \in Acceptor : [type |-> "2a", rm |-> r, acc |-> a] \in msgs
  /\ rmState' = [rmState EXCEPT ![r] = "committed"]
  /\ UNCHANGED msgs
Stutter == UNCHANGED <<rmState, msgs>>
Next == (\E r \in RM : Prepare(r) \/ Decide(r)) \/ (\E a \in Acceptor, r \in RM : Vote(a, r)) \/ Stutter
Sym == Permutations(RM) \cup Permutations(Acceptor)
Inv == \A r \in RM : rmState[r] \in {"working", "prepared", "committed"}
====
"#;
    let paxos_cfg = "CONSTANTS RM = {r1, r2, r3} Acceptor = {a1, a2}\nINIT Init\nNEXT Next\nSYMMETRY Sym\nINVARIANT Inv\n";
    let paxos_base = Arc::new(tlx_testkit::spec::load(paxos_src, paxos_cfg));
    let paxos_layout = infer_layout(&paxos_base);
    check_symmetry_model("PaxosOrbitSmall", paxos_base.clone(), paxos_layout.clone(), "small_orbit_c", true);

    // 2. MCKVSSafetySmall-style packed nested composites (`S_2 x S_2 x S_3`, |G| = 24):
    //    `store`, `tx`, `snapshotStore`, `written` pack into <= 2 u64 words!
    let kvs_src = r#"---- MODULE MCKVSOrbitSmall ----
EXTENDS Naturals, FiniteSets, TLC
CONSTANTS Key, Val, TxId, NoVal
VARIABLES store, tx, snapshotStore, written
Init ==
  /\ store = [k \in Key |-> NoVal]
  /\ tx = {}
  /\ snapshotStore = [t \in TxId |-> [k \in Key |-> NoVal]]
  /\ written = [t \in TxId |-> {}]
Add(t) ==
  /\ t \notin tx
  /\ tx' = tx \cup {t}
  /\ snapshotStore' = [snapshotStore EXCEPT ![t] = store]
  /\ UNCHANGED <<store, written>>
Update(t, k, v) ==
  /\ t \in tx
  /\ snapshotStore' = [snapshotStore EXCEPT ![t][k] = v]
  /\ written' = [written EXCEPT ![t] = @ \cup {k}]
  /\ UNCHANGED <<store, tx>>
Close(t) ==
  /\ t \in tx
  /\ tx' = tx \ {t}
  /\ store' = [k \in Key |-> IF k \in written[t] THEN snapshotStore[t][k] ELSE store[k]]
  /\ snapshotStore' = [snapshotStore EXCEPT ![t] = [k \in Key |-> NoVal]]
  /\ written' = [written EXCEPT ![t] = {}]
Stutter == UNCHANGED <<store, tx, snapshotStore, written>>
Next == (\E t \in TxId : Add(t) \/ Close(t) \/ (\E k \in Key, v \in Val : Update(t, k, v))) \/ Stutter
Sym == Permutations(Key) \cup Permutations(Val) \cup Permutations(TxId)
Inv == tx \subseteq TxId
====
"#;
    let kvs_cfg =
        "CONSTANTS Key = {k1, k2} Val = {v1, v2} TxId = {t1, t2, t3} NoVal = NoVal\nINIT Init\nNEXT Next\nSYMMETRY Sym\nINVARIANT Inv\n";
    let kvs_base = Arc::new(tlx_testkit::spec::load(kvs_src, kvs_cfg));
    let kvs_layout = infer_layout(&kvs_base);
    assert!(kvs_layout.words <= 2, "MCKVSOrbitSmall should pack into <= 2 words, got {}", kvs_layout.words);
    check_symmetry_model("MCKVSOrbitSmall", kvs_base, kvs_layout, "small_orbit_c", true);

    // 3. Mixed-mode (`next_mixed_dedup`) with `OrbitCtx` (C) and `fp_fn` (JIT): 0 `emit_cb` calls.
    let paxos_interp = explore(&*paxos_base, &Options { workers: 1, check_deadlock: true, ..Default::default() });
    let mut mixed_backends = vec![(
        "mixed-c",
        Settings::from_lookup(|k| match k {
            "TLX_JIT" => Some("0".into()),
            "TLX_NATIVE_SYNC" => Some("1".into()),
            "TLX_MIXED_FORCE" => Some("2".into()),
            _ => None,
        })
        .unwrap(),
    )];
    #[cfg(feature = "jit")]
    mixed_backends.push((
        "mixed-jit",
        Settings::from_lookup(|k| match k {
            "TLX_JIT" => Some("only".into()),
            "TLX_MIXED_FORCE" => Some("2".into()),
            _ => None,
        })
        .unwrap(),
    ));
    for (name, settings) in mixed_backends {
        let model = EncModel::new(paxos_base.clone(), paxos_layout.clone(), vec![], &settings);
        assert_eq!(model.dedup_strategy(), "small_orbit_c", "{name}");
        let rep = explore(&model, &Options { workers: 2, check_deadlock: true, ..Default::default() });
        assert_eq!(rep.outcome, paxos_interp.outcome, "{name} outcome");
        assert_eq!(rep.stats.distinct, paxos_interp.stats.distinct, "{name} distinct");
        assert_eq!(rep.stats.generated, paxos_interp.stats.generated, "{name} generated");
        assert_eq!(model.emit_cb_calls(), 0, "{name}: next_mixed_dedup must execute 0 emit_cb calls");
    }
}

/// Zero-`emit_cb` verification for `fp_fn` symmetry paths:
/// 1. `|G| > 256` `FactorSymmetry` (`S_6`, `720` permutations -> `factor_sym_fp_fn`);
/// 2. Multi-word `PermPlan` (`plan_groups` non-empty -> `small_orbit_fp_fn`);
/// 3. `> 8`-word `SmallOrbitTable` (`words == 9`, `plan_groups` empty -> `small_orbit_fp_fn`).
#[test]
fn zero_emit_cb_factor_sym_gt256_and_multiword_plan_groups_via_fp_fn() {
    // 1. S_6 (`|G| = 720 > 256`) FactorSymmetry via `factor_sym_fp_fn`.
    let s6_src = r#"---- MODULE FactorSymS6 ----
EXTENDS Naturals, FiniteSets, TLC
CONSTANT N
VARIABLES active, leader
Init == active = {} /\ leader = "none"
Join(n) == active' = active \cup {n} /\ UNCHANGED leader
Elect(n) == n \in active /\ leader' = n /\ UNCHANGED active
Leave(n) == n \in active /\ active' = active \ {n} /\ leader' = IF leader = n THEN "none" ELSE leader
Next == (\E n \in N : Join(n) \/ Elect(n) \/ Leave(n)) \/ UNCHANGED <<active, leader>>
Sym == Permutations(N)
Inv == Cardinality(active) <= 6
====
"#;
    let s6_cfg = "CONSTANT N = {n1, n2, n3, n4, n5, n6}\nINIT Init\nNEXT Next\nSYMMETRY Sym\nINVARIANT Inv\n";
    let s6_base = Arc::new(tlx_testkit::spec::load(s6_src, s6_cfg));
    let s6_layout = infer_layout(&s6_base);
    check_symmetry_model("FactorSymS6", s6_base, s6_layout, "factor_sym_fp_fn", true);

    // 2. Multi-word `PermPlan` (`plan_groups` non-empty, `|G| = 6 <= 256` -> `small_orbit_fp_fn`):
    //    `f` maps `N` (3 atoms) to `[0..3 -> 0..1000000000]` (4 wide ints = 4 words -> total 12 words, 1 multi-word var).
    let plan_src = r#"---- MODULE MultiWordPlanGroup ----
EXTENDS Naturals, TLC
CONSTANT N
VARIABLE f
Init == f = [n \in N |-> [i \in 1..3 |-> 0]]
Bump(n, i) == f[n][i] < 1 /\ f' = [f EXCEPT ![n][i] = @ + 1]
Reset(n) == f' = [f EXCEPT ![n] = [i \in 1..3 |-> 0]]
Next == (\E n \in N : Reset(n) \/ (\E i \in 1..3 : Bump(n, i))) \/ UNCHANGED f
Sym == Permutations(N)
====
"#;
    let plan_cfg = "CONSTANT N = {a, b, c}\nINIT Init\nNEXT Next\nSYMMETRY Sym\n";
    let plan_base = Arc::new(tlx_testkit::spec::load(plan_src, plan_cfg));
    let mut abc = vec![Value::model_value("a"), Value::model_value("b"), Value::model_value("c")];
    abc.sort();
    let wide_int = Shape::Int { lo: 0, hi: i64::MAX };
    let inner = Shape::Tuple(Arc::from(vec![wide_int.clone(); 3]));
    let outer =
        Shape::Fcn { dom: abc.clone().into(), range: Box::new(inner), witness: FcnWitness::Enumerated, key_variants: Arc::from([]) };
    let plan_layout = Arc::new(Layout::new(vec![outer]));
    assert!(plan_layout.words > 1, "expected multi-word variable for plan_groups");
    check_symmetry_model("MultiWordPlanGroup", plan_base, plan_layout, "small_orbit_fp_fn", true);

    // 3. `> 8`-word `SmallOrbitTable` (`words == 9`, `plan_groups.is_empty()` -> `small_orbit_fp_fn`):
    let w9_src = r#"---- MODULE Wide9SmallOrbit ----
EXTENDS Naturals, TLC
CONSTANT N
VARIABLES s, v0, v1, v2, v3, v4, v5, v6, v7
Init == s = {} /\ v0 = 0 /\ v1 = 0 /\ v2 = 0 /\ v3 = 0 /\ v4 = 0 /\ v5 = 0 /\ v6 = 0 /\ v7 = 0
Next ==
  \/ (\E x \in N : s' = s \cup {x} /\ v0' = (v0 + 1) % 2 /\ UNCHANGED <<v1,v2,v3,v4,v5,v6,v7>>)
  \/ (\E x \in s : s' = s \ {x} /\ UNCHANGED <<v0,v1,v2,v3,v4,v5,v6,v7>>)
  \/ UNCHANGED <<s,v0,v1,v2,v3,v4,v5,v6,v7>>
Sym == Permutations(N)
====
"#;
    let w9_cfg = "CONSTANT N = {a, b, c}\nINIT Init\nNEXT Next\nSYMMETRY Sym\n";
    let w9_base = Arc::new(tlx_testkit::spec::load(w9_src, w9_cfg));
    let mut w9_shapes =
        vec![Shape::Set { elem: Box::new(Shape::Atom(abc.into())), max_card: 3, witness: tlx_layout::SetWitness::Enumerated }];
    w9_shapes.extend(std::iter::repeat_n(wide_int, 8));
    let w9_layout = Arc::new(Layout::new(w9_shapes));
    assert_eq!(w9_layout.words, 9, "must exceed TLXC_ORBIT_MAX_WORDS = 8");
    check_symmetry_model("Wide9SmallOrbit", w9_base, w9_layout, "small_orbit_fp_fn", true);
}

/// Cold slab-grow (> 256 unseen symmetric states in one action) across both
/// `small_orbit_c` and `factor_sym_fp_fn` in C and JIT.
#[test]
fn symmetry_cold_slab_grow_c_and_jit() {
    let src = r#"---- MODULE SymColdGrow ----
EXTENDS Naturals, TLC
CONSTANT N
VARIABLES x, tag
Init == x = 0 /\ tag = "none"
Burst == x = 0 /\ x' \in 1..400 /\ tag' \in N
Done == x > 0 /\ UNCHANGED <<x, tag>>
Next == Burst \/ Done
Sym == Permutations(N)
====
"#;
    for (label, n_cfg, want_strategy) in [
        ("SmallOrbitC", "CONSTANT N = {a, b, c}\nINIT Init\nNEXT Next\nSYMMETRY Sym\n", "small_orbit_c"),
        ("FactorSymS6", "CONSTANT N = {a, b, c, d, e, f}\nINIT Init\nNEXT Next\nSYMMETRY Sym\n", "factor_sym_fp_fn"),
    ] {
        let base = Arc::new(tlx_testkit::spec::load(src, n_cfg));
        let interp = explore(&*base, &Options { workers: 1, check_deadlock: true, ..Default::default() });
        assert_eq!(interp.outcome, Outcome::Ok, "{label}");
        assert_eq!(interp.stats.distinct, 401, "{label}");
        let layout = infer_layout(&base);
        for (backend, settings) in native_backends(false) {
            let model = EncModel::new(base.clone(), layout.clone(), vec![], &settings);
            assert_eq!(model.dedup_strategy(), want_strategy, "{label} {backend}");
            let rep = explore(&model, &Options { workers: 1, check_deadlock: true, ..Default::default() });
            assert_eq!(rep.outcome, Outcome::Ok, "{label} {backend}");
            assert_eq!(rep.stats.distinct, interp.stats.distinct, "{label} {backend} distinct");
            assert_eq!(rep.stats.generated, interp.stats.generated, "{label} {backend} generated");
            let cbs = model.emit_cb_calls();
            assert!((1..=6).contains(&cbs), "{label} {backend}: expected O(log N) cold slab grow callbacks, got {cbs}");
        }
    }
}

/// Syntactic perturbation invariance:
/// 1. Variable reorderings (invariant variable first / middle / last);
/// 2. `0..n-1` vs `1..n` scalarset/index domains;
/// 3. Explicit cyclic `C_4` and dihedral `D_4` subgroups (`SmallOrbitTable::from_explicit_plans`).
#[test]
fn symmetry_syntactic_perturbation_invariance() {
    // 1. Variable reorderings: invariant `phase` first, middle, or last around symmetric `s`, `f`.
    let var_orders = [
        ("inv_first", "VARIABLES phase, s, f", "<<phase, s, f>>"),
        ("inv_middle", "VARIABLES s, phase, f", "<<s, phase, f>>"),
        ("inv_last", "VARIABLES s, f, phase", "<<s, f, phase>>"),
    ];
    let mut ref_counts: Option<(u64, u64)> = None;
    for (label, decl, tup) in var_orders {
        let src = format!(
            r#"---- MODULE VarOrder_{label} ----
EXTENDS Naturals, FiniteSets, TLC
CONSTANT N
{decl}
Init == phase = 0 /\ s = {{}} /\ f = [x \in N |-> 0]
Step1 == phase < 2 /\ \E x \in N : s' = s \cup {{x}} /\ f' = [f EXCEPT ![x] = (@ + 1) % 2] /\ phase' = phase + 1
Step2 == \E x \in N : f' = [f EXCEPT ![x] = (@ + 1) % 2] /\ UNCHANGED <<phase, s>>
Next == Step1 \/ Step2 \/ UNCHANGED {tup}
Sym == Permutations(N)
====
"#
        );
        let cfg = "CONSTANT N = {n1, n2, n3}\nINIT Init\nNEXT Next\nSYMMETRY Sym\n";
        let base = Arc::new(tlx_testkit::spec::load(&src, cfg));
        let layout = infer_layout(&base);
        let interp = explore(&*base, &Options { workers: 1, check_deadlock: true, ..Default::default() });
        if let Some((d, g)) = ref_counts {
            assert_eq!((interp.stats.distinct, interp.stats.generated), (d, g), "{label} counts must be invariant");
        } else {
            ref_counts = Some((interp.stats.distinct, interp.stats.generated));
        }
        check_symmetry_model(label, base, layout, "small_orbit_c", true);
    }

    // 2. `0..n-1` vs `1..n` index domains on symmetric functions (`0..2` vs `1..3`).
    let idx_cases = [
        (
            "idx_0_based",
            r#"---- MODULE Idx0Based ----
EXTENDS Naturals, TLC
CONSTANT N
VARIABLE m
Init == m = [n \in N |-> 0]
Next == (\E n \in N, v \in 0..2 : m' = [m EXCEPT ![n] = v]) \/ UNCHANGED m
Sym == Permutations(N)
====
"#,
        ),
        (
            "idx_1_based",
            r#"---- MODULE Idx1Based ----
EXTENDS Naturals, TLC
CONSTANT N
VARIABLE m
Init == m = [n \in N |-> 1]
Next == (\E n \in N, v \in 1..3 : m' = [m EXCEPT ![n] = v]) \/ UNCHANGED m
Sym == Permutations(N)
====
"#,
        ),
    ];
    let mut idx_counts: Option<(u64, u64)> = None;
    for (label, src) in idx_cases {
        let base = Arc::new(tlx_testkit::spec::load(src, "CONSTANT N = {a, b, c}\nINIT Init\nNEXT Next\nSYMMETRY Sym\n"));
        let layout = infer_layout(&base);
        let interp = explore(&*base, &Options { workers: 1, check_deadlock: true, ..Default::default() });
        if let Some((d, g)) = idx_counts {
            assert_eq!((interp.stats.distinct, interp.stats.generated), (d, g), "{label} 0-based vs 1-based counts");
        } else {
            idx_counts = Some((interp.stats.distinct, interp.stats.generated));
        }
        check_symmetry_model(label, base, layout, "small_orbit_c", true);
    }

    // 3. Explicit cyclic `C_4` and dihedral `D_4` subgroups (`SmallOrbitTable::from_explicit_plans`).
    let c4_src = r#"---- MODULE ExplicitC4 ----
EXTENDS Naturals
CONSTANTS n0, n1, n2, n3
VARIABLES ring, tok
Nodes == {n0, n1, n2, n3}
Rot1 == [x \in Nodes |-> IF x = n0 THEN n1 ELSE IF x = n1 THEN n2 ELSE IF x = n2 THEN n3 ELSE n0]
Rot2 == [x \in Nodes |-> IF x = n0 THEN n2 ELSE IF x = n1 THEN n3 ELSE IF x = n2 THEN n0 ELSE n1]
Rot3 == [x \in Nodes |-> IF x = n0 THEN n3 ELSE IF x = n1 THEN n0 ELSE IF x = n2 THEN n1 ELSE n2]
SymC4 == {Rot1, Rot2, Rot3}
Init == ring = [x \in Nodes |-> 0] /\ tok = n0
Flip == \E x \in Nodes : ring' = [ring EXCEPT ![x] = 1 - @] /\ tok' = x
Next == Flip \/ UNCHANGED <<ring, tok>>
====
"#;
    let c4_cfg = "CONSTANTS n0 = n0 n1 = n1 n2 = n2 n3 = n3\nINIT Init\nNEXT Next\nSYMMETRY SymC4\n";
    let c4_base = Arc::new(tlx_testkit::spec::load(c4_src, c4_cfg));
    let c4_layout = infer_layout(&c4_base);
    check_symmetry_model("ExplicitC4", c4_base, c4_layout, "small_orbit_c", true);

    let d4_src = r#"---- MODULE ExplicitD4 ----
EXTENDS Naturals
CONSTANTS n0, n1, n2, n3
VARIABLES ring, tok
Nodes == {n0, n1, n2, n3}
Rot1 == [x \in Nodes |-> IF x = n0 THEN n1 ELSE IF x = n1 THEN n2 ELSE IF x = n2 THEN n3 ELSE n0]
Rot2 == [x \in Nodes |-> IF x = n0 THEN n2 ELSE IF x = n1 THEN n3 ELSE IF x = n2 THEN n0 ELSE n1]
Rot3 == [x \in Nodes |-> IF x = n0 THEN n3 ELSE IF x = n1 THEN n0 ELSE IF x = n2 THEN n1 ELSE n2]
Ref0 == [x \in Nodes |-> IF x = n0 THEN n0 ELSE IF x = n1 THEN n3 ELSE IF x = n2 THEN n2 ELSE n1]
Ref1 == [x \in Nodes |-> IF x = n0 THEN n1 ELSE IF x = n1 THEN n0 ELSE IF x = n2 THEN n3 ELSE n2]
Ref2 == [x \in Nodes |-> IF x = n0 THEN n2 ELSE IF x = n1 THEN n1 ELSE IF x = n2 THEN n0 ELSE n3]
Ref3 == [x \in Nodes |-> IF x = n0 THEN n3 ELSE IF x = n1 THEN n2 ELSE IF x = n2 THEN n1 ELSE n0]
SymD4 == {Rot1, Rot2, Rot3, Ref0, Ref1, Ref2, Ref3}
Init == ring = [x \in Nodes |-> 0] /\ tok = n0
Flip == \E x \in Nodes : ring' = [ring EXCEPT ![x] = 1 - @] /\ tok' = x
Next == Flip \/ UNCHANGED <<ring, tok>>
====
"#;
    let d4_cfg = "CONSTANTS n0 = n0 n1 = n1 n2 = n2 n3 = n3\nINIT Init\nNEXT Next\nSYMMETRY SymD4\n";
    let d4_base = Arc::new(tlx_testkit::spec::load(d4_src, d4_cfg));
    let d4_layout = infer_layout(&d4_base);
    check_symmetry_model("ExplicitD4", d4_base, d4_layout, "small_orbit_c", true);
}
