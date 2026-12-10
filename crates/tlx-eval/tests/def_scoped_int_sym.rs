//! End-to-end `autosym` + certification + BFS/liveness parity tests for
//! module-defined integer-interval/set domain scalarsets (`DefId`-scoped `Int`
//! symmetry) and `Value::Tuple`-backed `1..N` functions.

use tlx_eval::model::autosym::{self, ReductionKind, ReductionOptions};
use tlx_eval::{Interp, InterpModel};
use tlx_front::cfg::parse_cfg;
use tlx_runtime::liveness::{self, LiveResult};
use tlx_runtime::{explore, Options, Outcome};
use tlx_sema::Program;

fn load_model(name: &str, tla: &str, cfg: &str) -> InterpModel {
    let dir = tlx_testkit::TempDir::with_spec(name, tla, cfg);
    let prog = Program::load(&dir.join(format!("{name}.tla")), &[]).unwrap();
    let cfg = parse_cfg(cfg).unwrap();
    InterpModel::new(Interp::new(prog, cfg).unwrap()).unwrap()
}

fn run_bfs(model: &InterpModel) -> (Outcome, usize, u64) {
    let opts = Options { workers: 1, check_deadlock: false, ..Options::default() };
    let rep = explore(model, &opts);
    (rep.outcome, rep.trace.len(), rep.stats.distinct)
}

fn run_with_liveness(model: &InterpModel) -> (bool, u64) {
    let opts = Options { workers: 1, check_deadlock: false, ..Options::default() };
    let rep = explore(model, &opts);
    assert!(matches!(rep.outcome, Outcome::Ok), "expected safety Ok, got {:?}", rep.outcome);
    let guard = tlx_runtime::mem::RssGuard::new(usize::MAX, 0);
    let live = liveness::check(model, &model.liveness_input(), model, 1, rep.stats.distinct as usize, rep.live_graph, guard, None);
    let violated = match live {
        LiveResult::Holds => false,
        LiveResult::Violated(_) => true,
        LiveResult::Error(e) => panic!("liveness check error: {e:?}"),
        LiveResult::OutOfMemory(m) => panic!("liveness OOM: {m}"),
    };
    (violated, rep.stats.distinct)
}

#[test]
fn autosym_discovers_interval_and_set_defs_and_deduplicates_overlaps() {
    let variants = [
        ("OneBased", "Actors", "1..N", 3, vec![1, 2, 3]),
        ("ZeroBased", "Nodes", "0..(N - 1)", 3, vec![0, 1, 2]),
        ("Shifted", "Replicas", "10..(10 + N - 1)", 3, vec![10, 11, 12]),
        ("SetLit", "Workers", "{4, 5, 6}", 3, vec![4, 5, 6]),
    ];
    for (name, dom, rhs, n, expected) in variants {
        let tla = format!(
            "---- MODULE {name} ----\n\
             EXTENDS Naturals\n\
             CONSTANT N\n\
             VARIABLES st, cnt\n\
             {dom} == {rhs}\n\
             Dup{dom} == {rhs}\n\
             Init == st = [a \\in {dom} |-> 0] /\\ cnt = 0\n\
             Next ==\n\
               \\/ \\E a \\in {dom} : st[a] = 0 /\\ st' = [st EXCEPT ![a] = 1] /\\ UNCHANGED cnt\n\
               \\/ cnt < N /\\ cnt' = cnt + 1 /\\ UNCHANGED st\n\
               \\/ UNCHANGED <<st, cnt>>\n\
             Inv == st \\in [{dom} -> 0..1] /\\ cnt \\in 0..N /\\ \\A a \\in Dup{dom} : a \\in Dup{dom}\n\
             ====\n"
        );
        let cfg = format!("CONSTANT N = {n}\nINIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n");
        let mut model = load_model(name, &tla, &cfg);
        let an = autosym::analyze(&model);
        let found = an.sets.iter().find(|s| s.candidate.name == dom).expect("expected module-defined Int candidate");
        assert!(found.candidate.def_id.is_some());
        assert!(found.full(), "{name} should be proven full: {:?}", found.verdict);
        let elems: Vec<i32> = found
            .candidate
            .elems
            .iter()
            .map(|v| match v {
                tlx_value::Value::Int(k) => *k as i32,
                other => panic!("expected Int, got {other:?}"),
            })
            .collect();
        assert_eq!(elems, expected);
        // Overlapping duplicate `Dup*` must be skipped to preserve disjointness.
        assert!(!an.sets.iter().any(|s| s.candidate.name == format!("Dup{dom}")));

        let out = autosym::apply_reductions(&mut model, &ReductionOptions { noproject: true, ..ReductionOptions::default() }).unwrap();
        assert!(
            matches!(out.kind, ReductionKind::Applied { symmetry: Some(ref a), .. } if a.group == format!("Permutations({dom})")),
            "{name}: expected Permutations({dom}), got {:?} stats={:?}",
            out.kind,
            out.report.stats_lines
        );
        assert!(model.projection_certificate().unwrap().contains("GeneratedEquivSymmetry"));
    }

    // N = 1 (singleton) and N = 8 (> MAX_KEYS = 7) must not be discovered as candidates.
    let small_or_large = r#"---- MODULE Bounds ----
EXTENDS Naturals
CONSTANT N
VARIABLE st
Proc == 1..N
Init == st = [p \in Proc |-> 0]
Next == \E p \in Proc : st[p] = 0 /\ st' = [st EXCEPT ![p] = 1]
====
"#;
    for bad_n in [1, 8] {
        let cfg = format!("CONSTANT N = {bad_n}\nINIT Init\nNEXT Next\n");
        let m = load_model("Bounds", small_or_large, &cfg);
        assert!(!autosym::analyze(&m).sets.iter().any(|s| s.candidate.name == "Proc"));
    }
}

#[test]
fn coexistence_safety_reduces_states_matches_plain_and_lifts_counterexample() {
    let tla = r#"---- MODULE Coexist ----
EXTENDS Naturals
CONSTANT N
VARIABLES st, cnt
Actors == 1..N
Init == st = [a \in Actors |-> "idle"] /\ cnt \in 1..N
Next ==
  \/ \E a \in Actors : st[a] = "idle" /\ st' = [st EXCEPT ![a] = "done"] /\ UNCHANGED cnt
  \/ cnt < N /\ cnt' = cnt + 1 /\ UNCHANGED st
  \/ UNCHANGED <<st, cnt>>
SafeInv == st \in [Actors -> {"idle", "done"}] /\ cnt \in 1..N
BadInv == cnt \in 1..N /\ ~(\A a \in Actors : st[a] = "done")
====
"#;
    let safe_cfg = "CONSTANT N = 3\nINIT Init\nNEXT Next\nINVARIANT SafeInv\nCHECK_DEADLOCK FALSE\n";
    let plain = load_model("Coexist", tla, safe_cfg);
    let (plain_out, _, plain_distinct) = run_bfs(&plain);
    assert!(matches!(plain_out, Outcome::Ok));

    let mut reduced = load_model("Coexist", tla, safe_cfg);
    let applied = autosym::apply_reductions(&mut reduced, &ReductionOptions::default()).unwrap();
    assert!(matches!(applied.kind, ReductionKind::Applied { symmetry: Some(ref a), .. } if a.group == "Permutations(Actors)"));
    let (red_out, _, red_distinct) = run_bfs(&reduced);
    assert!(matches!(red_out, Outcome::Ok));
    assert!(red_distinct < plain_distinct, "expected reduction: {red_distinct} < {plain_distinct}");

    // Violated invariant must still find and lift a valid concrete counterexample trace!
    let bad_cfg = "CONSTANT N = 3\nINIT Init\nNEXT Next\nINVARIANT BadInv\nCHECK_DEADLOCK FALSE\n";
    let mut bad_red = load_model("Coexist", tla, bad_cfg);
    let bad_applied = autosym::apply_reductions(&mut bad_red, &ReductionOptions::default()).unwrap();
    assert!(matches!(bad_applied.kind, ReductionKind::Applied { symmetry: Some(_), .. }));
    let (bad_out, trace_len, _) = run_bfs(&bad_red);
    match bad_out {
        Outcome::InvariantViolated(name) => {
            assert_eq!(name, "BadInv");
            assert!(trace_len >= 4, "expected 3 steps from all-idle to all-done, got {trace_len}");
        }
        other => panic!("expected lifted InvariantViolated, got {other:?}"),
    }
}

#[test]
fn c1cs_shaped_temporal_liveness_certifies_reduces_and_lifts_lasso() {
    let tla = r#"---- MODULE MiniC1cs ----
EXTENDS Integers, FiniteSets
CONSTANTS N, T, Values, Bottom
VARIABLES pc, v, dValue, bcastMsg, rcvdMsg
vars == <<pc, v, dValue, bcastMsg, rcvdMsg>>
Proc == 1..N
PMsg == [type: {"Proposed"}, value: Values, sndr: Proc]
DMsg == [type: {"Decision"}, value: Values, sndr: Proc]
Msg == PMsg \cup DMsg
Init ==
  /\ v \in [Proc -> Values]
  /\ pc = [i \in Proc |-> "PROPOSE"]
  /\ dValue = [i \in Proc |-> Bottom]
  /\ bcastMsg = {}
  /\ rcvdMsg = [i \in Proc |-> {}]
Propose(i) ==
  /\ pc[i] = "PROPOSE"
  /\ pc' = [pc EXCEPT ![i] = "DECIDE"]
  /\ bcastMsg' = bcastMsg \cup {[type |-> "Proposed", value |-> v[i], sndr |-> i]}
  /\ UNCHANGED <<v, dValue, rcvdMsg>>
Receive(i) ==
  /\ \E m \in Msg : m \in bcastMsg /\ m \notin rcvdMsg[i]
       /\ rcvdMsg' = [rcvdMsg EXCEPT ![i] = rcvdMsg[i] \cup {m}]
  /\ UNCHANGED <<pc, v, dValue, bcastMsg>>
Core(i) ==
  /\ pc[i] = "DECIDE"
  /\ Cardinality({m \in rcvdMsg[i] : m.type = "Proposed"}) >= N - T
  /\ IF \E tv \in Values : \A m \in rcvdMsg[i] : m.type = "Proposed" => m.value = tv
     THEN /\ dValue' = [dValue EXCEPT ![i] = CHOOSE tv \in Values : Cardinality({m \in rcvdMsg[i] : m.type = "Proposed" /\ m.value = tv}) >= N - T]
          /\ pc' = [pc EXCEPT ![i] = "DONE"]
          /\ UNCHANGED v
     ELSE /\ IF \E tv \in Values : Cardinality({m \in rcvdMsg[i] : m.type = "Proposed" /\ m.value = tv}) >= N - 2 * T
             THEN /\ v' = [v EXCEPT ![i] = CHOOSE tv \in Values : Cardinality({m \in rcvdMsg[i] : m.type = "Proposed" /\ m.value = tv}) >= N - 2 * T]
                  /\ UNCHANGED dValue
             ELSE UNCHANGED <<v, dValue>>
          /\ pc' = [pc EXCEPT ![i] = "CALL"]
  /\ UNCHANGED <<bcastMsg, rcvdMsg>>
Next == \E i \in Proc : Propose(i) \/ Receive(i) \/ Core(i) \/ UNCHANGED vars
Spec == Init /\ [][Next]_vars /\ WF_vars(\E i \in Proc : Propose(i) \/ Receive(i) \/ Core(i))
TypeOK ==
  /\ pc \in [Proc -> {"PROPOSE", "DECIDE", "DONE", "CALL"}]
  /\ v \in [Proc -> Values]
  /\ dValue \in [Proc -> {Bottom} \cup Values]
  /\ bcastMsg \in SUBSET Msg
  /\ rcvdMsg \in [Proc -> SUBSET Msg]
Termination == <>(\A i \in Proc : pc[i] = "DONE" \/ pc[i] = "CALL")
BadLive == <>(\A i \in Proc : pc[i] = "DONE")
====
"#;
    let ok_cfg =
        "CONSTANTS\n  N = 2\n  T = 0\n  Values = {v1, v2}\n  Bottom = Bottom\nSPECIFICATION Spec\nINVARIANT TypeOK\nPROPERTY Termination\n";
    let plain = load_model("MiniC1cs", tla, ok_cfg);
    let (plain_viol, plain_distinct) = run_with_liveness(&plain);
    assert!(!plain_viol, "Termination should hold");

    let mut reduced = load_model("MiniC1cs", tla, ok_cfg);
    let applied = autosym::apply_reductions(&mut reduced, &ReductionOptions::default()).unwrap();
    assert!(matches!(applied.kind, ReductionKind::Applied { symmetry: Some(ref a), .. } if a.group == "Permutations(Proc)"));
    assert!(reduced.has_certified_temporal_symmetry());
    assert!(reduced.projection_certificate().unwrap().contains("GeneratedTemporalSymmetry"));
    let (red_viol, red_distinct) = run_with_liveness(&reduced);
    assert!(!red_viol);
    assert!(red_distinct < plain_distinct, "expected temporal state reduction: {red_distinct} < {plain_distinct}");

    // Violated liveness property (`BadLive` fails when processes propose v1 and v2 -> enter CALL).
    let bad_cfg =
        "CONSTANTS\n  N = 2\n  T = 0\n  Values = {v1, v2}\n  Bottom = Bottom\nSPECIFICATION Spec\nINVARIANT TypeOK\nPROPERTY BadLive\n";
    let mut bad_red = load_model("MiniC1cs", tla, bad_cfg);
    let bad_applied = autosym::apply_reductions(&mut bad_red, &ReductionOptions::default()).unwrap();
    assert!(matches!(bad_applied.kind, ReductionKind::Applied { symmetry: Some(_), .. }));
    assert!(bad_red.has_certified_temporal_symmetry());
    let (bad_viol, _) = run_with_liveness(&bad_red);
    assert!(bad_viol, "violated temporal property must still report a lasso under temporal symmetry");
}

#[test]
fn cf1s_shaped_safety_and_negative_mutations() {
    let tla = r#"---- MODULE MiniCf1s ----
EXTENDS Naturals
CONSTANTS N, F
VARIABLES nSnt0, nSnt0F, nSnt1F, nFaulty, pc, nRcvd0
Proc == 1..N
Init ==
  /\ pc \in [Proc -> {"V0", "V1"}]
  /\ nSnt0 = 0 /\ nSnt0F = 0 /\ nSnt1F = 0 /\ nFaulty = 0
  /\ nRcvd0 = [i \in Proc |-> 0]
Faulty(i) ==
  /\ nFaulty < F
  /\ pc[i] # "BYZ"
  /\ pc' = [pc EXCEPT ![i] = "BYZ"]
  /\ nFaulty' = nFaulty + 1
  /\ IF pc[i] = "V0" THEN nSnt0F' = nSnt0F + 1 ELSE nSnt0F' = nSnt0F
  /\ IF pc[i] = "V1" THEN nSnt0F' = nSnt1F + 1 ELSE nSnt1F' = nSnt1F
  /\ UNCHANGED <<nSnt0, nRcvd0>>
Propose(i) ==
  /\ pc[i] = "V0"
  /\ pc' = [pc EXCEPT ![i] = "S0"]
  /\ nSnt0' = nSnt0 + 1
  /\ UNCHANGED <<nSnt0F, nSnt1F, nFaulty, nRcvd0>>
Receive(i) ==
  /\ nRcvd0[i] < nSnt0 + nSnt0F
  /\ nRcvd0' = [nRcvd0 EXCEPT ![i] = nRcvd0[i] + 1]
  /\ UNCHANGED <<nSnt0, nSnt0F, nSnt1F, nFaulty, pc>>
Next == \E i \in Proc : Faulty(i) \/ Propose(i) \/ Receive(i) \/ UNCHANGED <<nSnt0, nSnt0F, nSnt1F, nFaulty, pc, nRcvd0>>
Inv == pc \in [Proc -> {"V0", "V1", "S0", "BYZ"}] /\ nFaulty \in 0..F
====
"#;
    let cfg_f1 = "CONSTANTS N = 3 F = 1\nINIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";
    let plain = load_model("MiniCf1s", tla, cfg_f1);
    let (plain_out, _, plain_distinct) = run_bfs(&plain);
    assert!(matches!(plain_out, Outcome::Ok));

    let mut red = load_model("MiniCf1s", tla, cfg_f1);
    let out = autosym::apply_reductions(&mut red, &ReductionOptions::default()).unwrap();
    assert!(matches!(out.kind, ReductionKind::Applied { symmetry: Some(ref a), .. } if a.group == "Permutations(Proc)"));
    let (red_out, _, red_distinct) = run_bfs(&red);
    assert!(matches!(red_out, Outcome::Ok));
    assert!(red_distinct < plain_distinct, "expected reduction: {red_distinct} < {plain_distinct}");

    // F = 2: unassigned primed variable branch is reachable -> certification MUST refuse.
    let cfg_f2 = "CONSTANTS N = 3 F = 2\nINIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";
    let mut m_f2 = load_model("MiniCf1s", tla, cfg_f2);
    let out_f2 = autosym::apply_reductions(&mut m_f2, &ReductionOptions::default()).unwrap();
    assert!(matches!(out_f2.kind, ReductionKind::Applied { symmetry: None, .. }));

    // Asymmetric mutations (`i < j`, `nSnt0 = i`, `(i % N) + 1`, `i - 1`) must NOT apply symmetry.
    let broken_specs = [
        r#"---- MODULE BadOrd ----
EXTENDS Naturals
CONSTANT N
VARIABLE pc
Proc == 1..N
Init == pc = [i \in Proc |-> 0]
Next == \E i, j \in Proc : i < j /\ pc[i] = 0 /\ pc' = [pc EXCEPT ![i] = 1]
====
"#,
        r#"---- MODULE BadMix ----
EXTENDS Naturals
CONSTANT N
VARIABLES pc, cnt
Proc == 1..N
Init == pc = [i \in Proc |-> 0] /\ cnt = 0
Next == \E i \in Proc : pc[i] = 0 /\ cnt' = i /\ UNCHANGED pc
====
"#,
        r#"---- MODULE BadArith ----
EXTENDS Naturals
CONSTANT N
VARIABLE pc
Proc == 1..N
Init == pc = [i \in Proc |-> 0]
Next == \E i \in Proc : pc[i] = 0 /\ pc' = [pc EXCEPT ![(i % N) + 1] = 1]
====
"#,
    ];
    for (idx, bad) in broken_specs.iter().enumerate() {
        let mod_name = match idx {
            0 => "BadOrd",
            1 => "BadMix",
            _ => "BadArith",
        };
        let mut bm = load_model(mod_name, bad, "CONSTANT N = 3\nINIT Init\nNEXT Next\n");
        let bout = autosym::apply_reductions(&mut bm, &ReductionOptions::default()).unwrap();
        assert!(
            matches!(bout.kind, ReductionKind::Applied { symmetry: None, .. }),
            "asymmetric spec {mod_name} must not apply symmetry: {:?}",
            bout.kind
        );
    }
}

#[test]
fn autosym_discovers_def_kind_fn_constant_over_int_domain() {
    let tla = r#"---- MODULE ConstFnIntDom ----
EXTENDS Naturals
CONSTANT N
VARIABLES pc, msg
Proc == 1..N
InitPc[p \in Proc] == "idle"
InitMsg[p \in Proc] == [sndr |-> p, step |-> 0]
Init == pc = InitPc /\ msg = InitMsg
Next ==
  \E p \in Proc :
    /\ pc[p] = "idle"
    /\ pc' = [pc EXCEPT ![p] = "done"]
    /\ msg' = [msg EXCEPT ![p] = [sndr |-> p, step |-> 1]]
Inv == \A p \in Proc : msg[p].sndr = p /\ msg[p].step \in {0, 1}
====
"#;
    let cfg = "CONSTANT N = 3\nINIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";
    let plain = load_model("ConstFnIntDom", tla, cfg);
    let analysis = autosym::analyze(&plain);
    assert_eq!(analysis.group_text(), "Permutations(Proc)", "DefKind::Fn constant defs over Proc must preserve IntKey shape");
    let (plain_out, _, plain_distinct) = run_bfs(&plain);
    assert!(matches!(plain_out, Outcome::Ok));
    assert_eq!(plain_distinct, 8);

    let mut red = load_model("ConstFnIntDom", tla, cfg);
    let out = autosym::apply_reductions(&mut red, &ReductionOptions::default()).unwrap();
    assert!(
        matches!(out.kind, ReductionKind::Applied { symmetry: Some(ref a), .. } if a.group == "Permutations(Proc)"),
        "expected certified Permutations(Proc), got {:?}",
        out.kind
    );
    let (red_out, _, red_distinct) = run_bfs(&red);
    assert!(matches!(red_out, Outcome::Ok));
    assert_eq!(red_distinct, 4, "2^3 states quotiented by S_3 must have 4 orbits");
}
