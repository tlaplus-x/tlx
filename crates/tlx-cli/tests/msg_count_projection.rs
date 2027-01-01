//! Standalone Konnov–Widder message-counting state projection
//! (`message-count-projection`, `GeneratedMessageCount`):
//! - safety, constrained safety, and `WF`/`SF` fair temporal liveness across
//!   `-tlc`, default mode, `-optimize`, `-interp`, and `TLX_PARANOID=1 -compile`,
//! - concrete safety counterexample trace lifting and periodic liveness lasso lifting,
//! - syntactic-perturbation invariance (records vs flat ternary tuples, 1 vs 2+ tag
//!   fields, `0..N-1` vs `1..N`, scalar vs indexed buffers, `B \ R[i]` vs
//!   `m \in B /\ m \notin R[i]`, computed fairness subscript `WF_<<Cardinality(R[1])>>`,
//!   and nested `UNCHANGED <<<<B, R>>>>`),
//! - sound negative refusals matching `-tlc` exit codes (`ObsSndr`, `PoolShrink`,
//!   `Routes`, `Pool` with `ENABLED`, `Pair` nested Cartesian product, `Sentinel`
//!   out-of-domain update).

use std::path::Path;
use std::time::Duration;

fn read_generated_lean(proof_dir: &Path) -> String {
    for entry in std::fs::read_dir(proof_dir).expect("read proof_dir") {
        let p = entry.unwrap().path();
        if p.is_dir() {
            let candidate = p.join("Optimization.lean");
            if candidate.is_file() {
                return std::fs::read_to_string(candidate).expect("read Optimization.lean");
            }
        } else if p.file_name().is_some_and(|n| n == "Optimization.lean") {
            return std::fs::read_to_string(p).expect("read Optimization.lean");
        }
    }
    panic!("no Optimization.lean found under {}", proof_dir.display());
}

fn distinct_states(out: &str) -> u64 {
    let summary = tlx_testkit::cli::counts(out)
        .into_iter()
        .rev()
        .find(|line| line.contains("distinct states found"))
        .unwrap_or_else(|| panic!("missing distinct-states summary in:\n{out}"));
    // Format: "<gen> states generated, <dist> distinct states found, ..."
    let after_comma = summary.split(',').nth(1).expect("comma in summary");
    after_comma
        .split_whitespace()
        .next()
        .and_then(|tok| tok.parse::<u64>().ok())
        .unwrap_or_else(|| panic!("failed to parse distinct states from {summary:?}"))
}

const CHECK_TIERS: [(&str, &[&str]); 2] = [("interp", &["-interp"]), ("compile-paranoid", &["-compile"])];

fn run_tlx(dir: &Path, spec: &str, extra_args: &[&str]) -> tlx_testkit::cli::Run {
    tlx_testkit::tlx_default!().check(spec).args(extra_args).env("TLX_PARANOID", "1").dir(dir).timeout(Duration::from_secs(60)).run()
}

#[test]
fn standalone_safety_constrained_and_violation_trace_lifting() {
    let spec = r#"---- MODULE MsgCountSafety ----
EXTENDS Naturals, FiniteSets
CONSTANTS Proc
VARIABLES pc, bcast, rcvd
vars == <<pc, bcast, rcvd>>
Msg == [type : {"echo", "ready"}, sndr : Proc]
Init ==
  /\ pc = [p \in Proc |-> "init"]
  /\ bcast = {}
  /\ rcvd = [p \in Proc |-> {}]
SendEcho(p) ==
  /\ pc[p] = "init"
  /\ bcast' = bcast \cup {[type |-> "echo", sndr |-> p]}
  /\ pc' = [pc EXCEPT ![p] = "sent"]
  /\ UNCHANGED rcvd
Recv(p) ==
  /\ \E m \in bcast \ rcvd[p] :
       rcvd' = [rcvd EXCEPT ![p] = @ \cup {m}]
  /\ UNCHANGED <<pc, bcast>>
Decide(p) ==
  /\ pc[p] = "sent"
  /\ Cardinality({m \in rcvd[p] : m.type = "echo"}) >= 2
  /\ bcast' = bcast \cup {[type |-> "ready", sndr |-> p]}
  /\ pc' = [pc EXCEPT ![p] = "done"]
  /\ UNCHANGED rcvd
Next ==
  (\E p \in Proc : SendEcho(p) \/ Recv(p) \/ Decide(p))
  \/ UNCHANGED <<<<bcast, rcvd>>, pc>>
TypeOK ==
  /\ pc \in [Proc -> {"init", "sent", "done"}]
  /\ bcast \subseteq Msg
  /\ rcvd \in [Proc -> SUBSET Msg]
  /\ \A p \in Proc : rcvd[p] \subseteq bcast
StateLimit == \A p \in Proc : Cardinality(rcvd[p]) <= 2
MonoRecv == \A p \in Proc : Cardinality(rcvd'[p]) >= Cardinality(rcvd[p])
StepSafe == [][\A p \in Proc : pc[p] = "done" => pc'[p] = "done"]_vars
NoDecide == \A p \in Proc : pc[p] /= "done"
====
"#;

    // 1. Standalone safety (default mode, -optimize, -tlc) across -interp and TLX_PARANOID=1 -compile.
    let safe_cfg = "CONSTANTS Proc = {1, 2}\nINIT Init\nNEXT Next\nINVARIANT TypeOK\nCHECK_DEADLOCK FALSE\n";
    let dir = tlx_testkit::TempDir::with_spec("msg-count-cli-safety", spec, safe_cfg);
    let proof_dir = dir.join("proofs-safe");
    for (tier, tier_args) in CHECK_TIERS {
        let tlc = run_tlx(&dir, "MsgCountSafety.tla", &[tier_args[0], "-tlc", "-noautosymmetry"]);
        assert_eq!(tlc.code, 0, "{tier} tlc: {}", tlc.text());
        assert!(!tlc.stdout.contains("message-count-projection"), "{tier}: {}", tlc.text());

        let def = run_tlx(&dir, "MsgCountSafety.tla", &[tier_args[0], "-noautosymmetry"]);
        assert_eq!(def.code, 0, "{tier} default: {}", def.text());
        assert!(def.stdout.contains("message-count-projection"), "{tier}: {}", def.text());

        let opt = tlx_testkit::tlx_default!()
            .check("MsgCountSafety.tla")
            .args(tier_args)
            .args(["-optimize", "-noautosymmetry", "-proofdir"])
            .arg(&proof_dir)
            .env("TLX_PARANOID", "1")
            .dir(&dir)
            .timeout(Duration::from_secs(60))
            .run();
        assert_eq!(opt.code, 0, "{tier} optimize: {}", opt.text());
        assert!(opt.stdout.contains("message-count-projection"), "{tier}: {}", opt.text());

        let d_tlc = distinct_states(&tlc.stdout);
        let d_def = distinct_states(&def.stdout);
        let d_opt = distinct_states(&opt.stdout);
        assert!(d_def < d_tlc, "{tier}: expected default reduction ({d_def} < {d_tlc})");
        assert_eq!(d_def, d_opt, "{tier}: default and -optimize should explore identical reduced graph");
    }
    let lean = read_generated_lean(&proof_dir);
    assert!(lean.contains("namespace TlxOptimization.GeneratedMessageCount"));
    assert!(lean.contains("Checked machine arithmetic."));

    // 2. Constrained safety (CONSTRAINT + ACTION_CONSTRAINT + action PROPERTY).
    let constr_cfg = "CONSTANTS Proc = {1, 2}\nINIT Init\nNEXT Next\nINVARIANT TypeOK\nCONSTRAINT StateLimit\nACTION_CONSTRAINT MonoRecv\nPROPERTY StepSafe\nCHECK_DEADLOCK FALSE\n";
    let dir_c = tlx_testkit::TempDir::with_spec("msg-count-cli-constrained", spec, constr_cfg);
    let proof_dir_c = dir_c.join("proofs-constr");
    for (tier, tier_args) in CHECK_TIERS {
        let tlc = run_tlx(&dir_c, "MsgCountSafety.tla", &[tier_args[0], "-tlc", "-noautosymmetry"]);
        assert_eq!(tlc.code, 0, "{tier} constrained tlc: {}", tlc.text());
        let opt = tlx_testkit::tlx_default!()
            .check("MsgCountSafety.tla")
            .args(tier_args)
            .args(["-optimize", "-noautosymmetry", "-proofdir"])
            .arg(&proof_dir_c)
            .env("TLX_PARANOID", "1")
            .dir(&dir_c)
            .timeout(Duration::from_secs(60))
            .run();
        assert_eq!(opt.code, 0, "{tier} constrained opt: {}", opt.text());
        assert!(opt.stdout.contains("message-count-projection"), "{tier}: {}", opt.text());
        assert!(distinct_states(&opt.stdout) < distinct_states(&tlc.stdout));
    }
    let lean_c = read_generated_lean(&proof_dir_c);
    assert!(lean_c.contains("theorem constrained_certificate"));
    assert!(lean_c.contains("theorem constrained_optimization_correct"));

    // 3. Safety invariant violation counterexample lifts to a genuine concrete trace.
    let bad_cfg = "CONSTANTS Proc = {1, 2}\nINIT Init\nNEXT Next\nINVARIANT NoDecide\nCHECK_DEADLOCK FALSE\n";
    let dir_bad = tlx_testkit::TempDir::with_spec("msg-count-cli-bad", spec, bad_cfg);
    for (tier, tier_args) in CHECK_TIERS {
        let tlc = run_tlx(&dir_bad, "MsgCountSafety.tla", &[tier_args[0], "-tlc", "-noautosymmetry"]);
        let def = run_tlx(&dir_bad, "MsgCountSafety.tla", &[tier_args[0], "-noautosymmetry"]);
        assert_eq!(tlc.code, 12, "{tier} tlc expected invariant violation (12): {}", tlc.text());
        assert_eq!(def.code, 12, "{tier} reduced expected invariant violation (12): {}", def.text());
        assert!(def.stdout.contains("message-count-projection"), "{tier}: {}", def.text());
        assert!(def.text().contains("Invariant NoDecide is violated"), "{tier}: {}", def.text());
        assert!(def.text().contains("State 1: <Initial predicate>"), "{tier}: {}", def.text());
        assert!(def.text().contains("sndr"), "concrete trace must retain full concrete records:\n{}", def.text());
    }
}

#[test]
fn standalone_temporal_liveness_and_lasso_lifting() {
    let spec = r#"---- MODULE MsgCountLive ----
EXTENDS Naturals, FiniteSets
CONSTANTS Proc
VARIABLES pc, bcast, rcvd
vars == <<pc, bcast, rcvd>>
Msg == [type : {"echo"}, sndr : Proc]
Init ==
  /\ pc = [p \in Proc |-> "init"]
  /\ bcast = {}
  /\ rcvd = [p \in Proc |-> {}]
SendEcho(p) ==
  /\ pc[p] = "init"
  /\ bcast' = bcast \cup {[type |-> "echo", sndr |-> p]}
  /\ pc' = [pc EXCEPT ![p] = "sent"]
  /\ UNCHANGED rcvd
Recv(p) ==
  /\ \E m \in bcast \ rcvd[p] :
       rcvd' = [rcvd EXCEPT ![p] = @ \cup {m}]
  /\ UNCHANGED <<pc, bcast>>
Decide(p) ==
  /\ pc[p] = "sent"
  /\ Cardinality({m \in rcvd[p] : m.type = "echo"}) >= 2
  /\ pc' = [pc EXCEPT ![p] = "done"]
  /\ UNCHANGED <<bcast, rcvd>>
Next == \E p \in Proc : SendEcho(p) \/ Recv(p) \/ Decide(p)
Spec == Init /\ [][Next]_vars /\ WF_vars(Next) /\ WF_<<Cardinality(rcvd[1])>>(Next)
TypeOK ==
  /\ pc \in [Proc -> {"init", "sent", "done"}]
  /\ bcast \subseteq Msg
  /\ rcvd \in [Proc -> SUBSET Msg]
  /\ \A p \in Proc : rcvd[p] \subseteq bcast
EventuallyDone == <>(\A p \in Proc : pc[p] = "done")
NeverAllDone == [](\E p \in Proc : pc[p] /= "done")
====
"#;

    // 1. Passing temporal liveness property with WF_vars(Next) + WF_<<Cardinality(rcvd[1])>>(Next).
    let ok_cfg = "CONSTANTS Proc = {1, 2}\nSPECIFICATION Spec\nINVARIANT TypeOK\nPROPERTY EventuallyDone\nCHECK_DEADLOCK FALSE\n";
    let dir = tlx_testkit::TempDir::with_spec("msg-count-cli-live-ok", spec, ok_cfg);
    let proof_dir = dir.join("proofs-live");
    for (tier, tier_args) in CHECK_TIERS {
        let tlc = run_tlx(&dir, "MsgCountLive.tla", &[tier_args[0], "-tlc", "-noautosymmetry"]);
        assert_eq!(tlc.code, 0, "{tier} tlc: {}", tlc.text());
        let def = run_tlx(&dir, "MsgCountLive.tla", &[tier_args[0], "-noautosymmetry"]);
        assert_eq!(def.code, 0, "{tier} default: {}", def.text());
        assert!(def.stdout.contains("message-count-projection"), "{tier}: {}", def.text());
        assert!(def.stdout.contains("safety and liveness checks"), "{tier}: {}", def.text());
        let opt = tlx_testkit::tlx_default!()
            .check("MsgCountLive.tla")
            .args(tier_args)
            .args(["-optimize", "-noautosymmetry", "-proofdir"])
            .arg(&proof_dir)
            .env("TLX_PARANOID", "1")
            .dir(&dir)
            .timeout(Duration::from_secs(60))
            .run();
        assert_eq!(opt.code, 0, "{tier} opt: {}", opt.text());
        assert!(distinct_states(&opt.stdout) < distinct_states(&tlc.stdout));
    }
    let lean = read_generated_lean(&proof_dir);
    assert!(lean.contains("theorem temporal_optimization_correct"));
    assert!(lean.contains("theorem reduced_lasso_lifts"));

    // 2. Failing temporal liveness property on a cycling protocol lifts a genuine periodic lasso (exit 13).
    let cycling_spec = r#"---- MODULE MsgCountLiveCycle ----
EXTENDS Naturals, FiniteSets
CONSTANTS Proc
VARIABLES pc, tick, bcast, rcvd
vars == <<pc, tick, bcast, rcvd>>
Msg == [type : {"echo"}, sndr : Proc]
Init ==
  /\ pc = [p \in Proc |-> "init"]
  /\ tick = 0
  /\ bcast = {}
  /\ rcvd = [p \in Proc |-> {}]
SendEcho(p) ==
  /\ pc[p] = "init"
  /\ bcast' = bcast \cup {[type |-> "echo", sndr |-> p]}
  /\ pc' = [pc EXCEPT ![p] = "sent"]
  /\ UNCHANGED <<tick, rcvd>>
Recv(p) ==
  /\ \E m \in bcast \ rcvd[p] :
       rcvd' = [rcvd EXCEPT ![p] = @ \cup {m}]
  /\ UNCHANGED <<pc, tick, bcast>>
Decide(p) ==
  /\ pc[p] = "sent"
  /\ Cardinality({m \in rcvd[p] : m.type = "echo"}) >= 2
  /\ pc' = [pc EXCEPT ![p] = "done"]
  /\ UNCHANGED <<tick, bcast, rcvd>>
FlipTick ==
  /\ \A p \in Proc : pc[p] = "done"
  /\ tick' = 1 - tick
  /\ UNCHANGED <<pc, bcast, rcvd>>
Next == (\E p \in Proc : SendEcho(p) \/ Recv(p) \/ Decide(p)) \/ FlipTick
Spec == Init /\ [][Next]_vars /\ WF_vars(Next)
AlwaysEventuallyInit == []<>(pc[1] = "init")
====
"#;
    let bad_cfg = "CONSTANTS Proc = {1, 2}\nSPECIFICATION Spec\nPROPERTY AlwaysEventuallyInit\nCHECK_DEADLOCK FALSE\n";
    let dir_bad = tlx_testkit::TempDir::with_spec("msg-count-cli-live-bad", cycling_spec, bad_cfg);
    for (tier, tier_args) in CHECK_TIERS {
        let tlc = run_tlx(&dir_bad, "MsgCountLiveCycle.tla", &[tier_args[0], "-tlc", "-noautosymmetry"]);
        let def = run_tlx(&dir_bad, "MsgCountLiveCycle.tla", &[tier_args[0], "-noautosymmetry"]);
        assert_eq!(tlc.code, 13, "{tier} tlc expected temporal violation (13): {}", tlc.text());
        assert_eq!(def.code, 13, "{tier} reduced expected temporal violation (13): {}", def.text());
        assert!(def.stdout.contains("message-count-projection"), "{tier}: {}", def.text());
        assert!(def.text().contains("Temporal property AlwaysEventuallyInit was violated"), "{tier}: {}", def.text());
        assert!(def.text().contains("Back to state"), "expected periodic lasso with Back to state:\n{}", def.text());
    }
}

#[test]
fn syntactic_perturbation_invariance() {
    let cases: &[(&str, &str, &str)] = &[
        // 1. Flat ternary tuple scalar buffer with `m \in pool /\ m \notin rcvd`.
        (
            "FlatTriple",
            r#"---- MODULE FlatTriple ----
EXTENDS Naturals, FiniteSets
VARIABLES pool, rcvd
Msg == {1, 2} \X {1, 2} \X {0}
Init == pool = Msg /\ rcvd = {}
Next ==
  (\E m \in pool : m \notin rcvd /\ rcvd' = rcvd \cup {m} /\ UNCHANGED pool)
  \/ UNCHANGED <<pool, rcvd>>
Inv == rcvd \in SUBSET Msg /\ Cardinality({m \in rcvd : m[1] = 1 /\ m[3] = 0}) <= 2
====
"#,
            "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n",
        ),
        // 2. 0-based indices (`0..1`), 2 tag fields (`kind`, `round`), `~(m \in rcvd[i])`, comprehension update.
        (
            "ZeroBasedTwoTags",
            r#"---- MODULE ZeroBasedTwoTags ----
EXTENDS Naturals, FiniteSets
VARIABLES bcast, rcvd
Idx == 0..1
Msg == [kind : {"p", "q"}, round : {0, 1}, origin : Idx]
Init == bcast = {[kind |-> "p", round |-> 0, origin |-> i] : i \in Idx} /\ rcvd = [i \in Idx |-> {}]
Next ==
  (\E i \in Idx : \E m \in bcast : ~(m \in rcvd[i]) /\ rcvd' = [j \in Idx |-> IF j = i THEN rcvd[j] \cup {m} ELSE rcvd[j]] /\ UNCHANGED bcast)
  \/ UNCHANGED <<<<bcast, rcvd>>>>
Inv == \A i \in Idx : Cardinality({m \in rcvd[i] : m.kind = "p" /\ m.round = 0}) <= 2
====
"#,
            "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n",
        ),
        // 3. 1-based indices (`1..2`), 1 tag field, `m \in bcast \ rcvd[i]`, EXCEPT update.
        (
            "OneBasedOneTag",
            r#"---- MODULE OneBasedOneTag ----
EXTENDS Naturals, FiniteSets
VARIABLES bcast, rcvd
Idx == 1..2
Init == bcast = {[tag |-> "x", id |-> i] : i \in Idx} /\ rcvd = [i \in Idx |-> {}]
Next ==
  (\E i \in Idx : \E m \in bcast \ rcvd[i] : rcvd' = [rcvd EXCEPT ![i] = @ \cup {m}] /\ UNCHANGED bcast)
  \/ UNCHANGED <<bcast, rcvd>>
Inv == \A i \in Idx : Cardinality({m \in rcvd[i] : m.tag = "x"}) <= 2
====
"#,
            "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n",
        ),
    ];

    for &(name, tla, cfg) in cases {
        let dir = tlx_testkit::TempDir::with_spec(&format!("msg-count-pert-{name}"), tla, cfg);
        let file = format!("{name}.tla");
        for (tier, tier_args) in CHECK_TIERS {
            let tlc = run_tlx(&dir, &file, &[tier_args[0], "-tlc", "-noautosymmetry"]);
            let def = run_tlx(&dir, &file, &[tier_args[0], "-noautosymmetry"]);
            assert_eq!(tlc.code, 0, "{name} {tier} tlc: {}", tlc.text());
            assert_eq!(def.code, 0, "{name} {tier} def: {}", def.text());
            assert!(def.stdout.contains("message-count-projection"), "{name} {tier}: {}", def.text());
            let d_tlc = distinct_states(&tlc.stdout);
            let d_def = distinct_states(&def.stdout);
            assert!(d_def < d_tlc, "{name} {tier}: expected reduction ({d_def} < {d_tlc})");
        }
    }
}

#[test]
fn negative_refusals_preserve_soundness_and_match_tlc_exit_codes() {
    // Each negative case either has a soundness-sensitive bug or violates an analyzer invariant;
    // `message-count-projection` MUST refuse and exit code MUST match `-tlc` across both tiers.
    let cases: &[(&str, &str, &str, i32)] = &[
        // 1. Observed sender identity (`m.sndr /= p` in guard, plus invariant checking `m.sndr`).
        (
            "ObsSndr",
            r#"---- MODULE ObsSndr ----
EXTENDS Naturals, FiniteSets
VARIABLES bcast, rcvd
Proc == {1, 2}
Init == bcast = {[type |-> "a", sndr |-> p] : p \in Proc} /\ rcvd = [p \in Proc |-> {}]
Next ==
  (\E p \in Proc : \E m \in bcast \ rcvd[p] : m.sndr /= p /\ rcvd' = [rcvd EXCEPT ![p] = @ \cup {m}] /\ UNCHANGED bcast)
  \/ UNCHANGED <<bcast, rcvd>>
Inv == \A p \in Proc : \A m \in rcvd[p] : m.sndr /= p
====
"#,
            "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n",
            0,
        ),
        // 2. Pool shrink on non-`resetAll` branch (`bcast' = bcast \ {m}` while `UNCHANGED rcvd`),
        //    violating `rcvd[p] \subseteq bcast` (exit 12 in `-tlc`; unsound discharge would miss it).
        (
            "PoolShrink",
            r#"---- MODULE PoolShrink ----
EXTENDS Naturals, FiniteSets
VARIABLES bcast, rcvd
Proc == {1, 2}
Init == bcast = {[type |-> "a", sndr |-> p] : p \in Proc} /\ rcvd = [p \in Proc |-> {}]
Next ==
  (\E p \in Proc : \E m \in bcast \ rcvd[p] : rcvd' = [rcvd EXCEPT ![p] = @ \cup {m}] /\ UNCHANGED bcast)
  \/ (\E m \in bcast : bcast' = bcast \ {m} /\ UNCHANGED rcvd)
Inv == \A p \in Proc : rcvd[p] \subseteq bcast
====
"#,
            "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n",
            12,
        ),
        // 3. Binder-dependent multi-receiver route (`Routes`: `IF j = route[j] THEN ...`).
        (
            "Routes",
            r#"---- MODULE Routes ----
EXTENDS Naturals, FiniteSets
VARIABLES bcast, rcvd, route
Proc == {1, 2}
Init == bcast = {[type |-> "a", sndr |-> p] : p \in Proc} /\ rcvd = [p \in Proc |-> {}] /\ route = [p \in Proc |-> p]
Next ==
  \E m \in bcast :
    /\ rcvd' = [j \in Proc |-> IF j = route[j] THEN rcvd[j] \cup {m} ELSE rcvd[j]]
    /\ UNCHANGED <<bcast, route>>
Inv == \A p \in Proc : Cardinality(rcvd[p]) <= 2
====
"#,
            "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n",
            0,
        ),
        // 4. Modal state-dependent constant pool (`Pool`: `ENABLED ...`).
        (
            "Pool",
            r#"---- MODULE Pool ----
EXTENDS Naturals, FiniteSets
VARIABLES flag, rcvd
Proc == {1, 2}
StepFlag == flag = 0 /\ flag' = 1
DynPool == IF ENABLED StepFlag THEN {[type |-> "a", sndr |-> p] : p \in Proc} ELSE {}
Init == flag = 0 /\ rcvd = {}
Next ==
  (\E m \in DynPool \ rcvd : rcvd' = rcvd \cup {m} /\ UNCHANGED flag)
  \/ (flag = 0 /\ flag' = 1 /\ UNCHANGED rcvd)
Inv == Cardinality(rcvd) <= 2
====
"#,
            "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n",
            0,
        ),
        // 5. Nested non-atomic Cartesian product (`Pair`: `({1, 2} \X {1, 2}) \X {0}`).
        (
            "Pair",
            r#"---- MODULE Pair ----
EXTENDS Naturals, FiniteSets
VARIABLES pool, rcvd
Msg == ({1, 2} \X {1, 2}) \X {0}
Init == pool = Msg /\ rcvd = {}
Next ==
  (\E m \in pool \ rcvd : rcvd' = rcvd \cup {m} /\ UNCHANGED pool)
  \/ UNCHANGED <<pool, rcvd>>
Inv == rcvd \in SUBSET Msg /\ Cardinality({m \in rcvd : m[2] = 0}) <= 4
====
"#,
            "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n",
            0,
        ),
        // 6. Out-of-domain unguarded point update (`Sentinel`: `i \in 0..2` over `Proc = {1, 2}`),
        //    where `i = 0` leaves `rcvd` unchanged while setting `stepped' = TRUE` (exit 12 in `-tlc`).
        (
            "Sentinel",
            r#"---- MODULE Sentinel ----
EXTENDS Naturals, FiniteSets
VARIABLES bcast, rcvd, stepped
Proc == {1, 2}
Init == bcast = {[type |-> "a", sndr |-> p] : p \in Proc} /\ rcvd = [p \in Proc |-> {}] /\ stepped = FALSE
Next ==
  \E i \in 0..2, m \in bcast :
    /\ rcvd' = [j \in Proc |-> IF j = i THEN rcvd[j] \cup {m} ELSE rcvd[j]]
    /\ stepped' = TRUE
    /\ UNCHANGED bcast
Inv == stepped => (Cardinality(rcvd[1]) + Cardinality(rcvd[2]) > 0)
====
"#,
            "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n",
            12,
        ),
        // 7. Batch routing via `SUBSET` binder (`Batch`: `EXCEPT ![Route(S)]` and comprehension form)
        //    must refuse and preserve exit 12 invariant violation across both tiers and modes.
        (
            "Batch",
            r#"---- MODULE Batch ----
EXTENDS Naturals, FiniteSets
VARIABLES R, pc
Proc == {1, 2}
Msg == [kind : {"ack"}, sndr : Proc]
Route(S) == IF [kind |-> "ack", sndr |-> 2] \in S THEN 2 ELSE 1
Init == R = [p \in Proc |-> {}] /\ pc = 0
Next ==
  \/ (pc = 0 /\ \E m \in Msg : R' = [R EXCEPT ![1] = @ \cup {m}] /\ pc' = 1)
  \/ (pc = 1 /\ \E S \in SUBSET Msg : R' = [R EXCEPT ![Route(S)] = @ \cup S] /\ pc' = 2)
Inv == Cardinality(R[1]) <= 1
====
"#,
            "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n",
            12,
        ),
        (
            "BatchComp",
            r#"---- MODULE BatchComp ----
EXTENDS Naturals, FiniteSets
VARIABLES R, pc
Proc == {1, 2}
Msg == [kind : {"ack"}, sndr : Proc]
Route(S) == IF [kind |-> "ack", sndr |-> 2] \in S THEN 2 ELSE 1
Init == R = [p \in Proc |-> {}] /\ pc = 0
Next ==
  \/ (pc = 0 /\ \E m \in Msg : R' = [R EXCEPT ![1] = @ \cup {m}] /\ pc' = 1)
  \/ (pc = 1 /\ \E S \in SUBSET Msg : R' = [j \in Proc |-> IF j = Route(S) THEN R[j] \cup S ELSE R[j]] /\ pc' = 2)
Inv == Cardinality(R[1]) <= 1
====
"#,
            "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n",
            12,
        ),
        // 8. Short-circuit overflowing existential (`Order`) must refuse and preserve exit 76 overflow
        //    across both tiers in default mode and `-optimize`.
        (
            "Order",
            r#"---- MODULE Order ----
EXTENDS Naturals, FiniteSets
VARIABLE R
Msg == {1, 2} \X {1, 2147483647}
Init == R = {}
Next == Cardinality(R) < 2 /\ \E m \in Msg \ R : R' = R \cup {m}
Inv == (\E m \in R : m[2] = 1) => (\E m \in R : m[2] + 1 > 1)
====
"#,
            "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n",
            76,
        ),
        (
            "OrderNextGuard",
            r#"---- MODULE OrderNextGuard ----
EXTENDS Naturals, FiniteSets
VARIABLES R, done
Msg == {1, 2} \X {1, 2147483647}
Init == R = {} /\ done = FALSE
Next ==
  \/ (Cardinality(R) < 2 /\ \E m \in Msg \ R : R' = R \cup {m} /\ UNCHANGED done)
  \/ ((\E m \in R : m[2] = 1) /\ (\E m \in R : m[2] + 1 > 1) /\ done' = TRUE /\ UNCHANGED R)
Inv == done => Cardinality(R) > 0
====
"#,
            "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n",
            255,
        ),
        (
            "OrderNextGuardDep",
            r#"---- MODULE OrderNextGuardDep ----
EXTENDS Naturals, FiniteSets
VARIABLES R, done
Msg == {1, 2} \X {1, 2147483647}
Init == R = {} /\ done = FALSE
Next ==
  \/ (Cardinality(R) < 2 /\ \E m \in Msg \ R : R' = R \cup {m} /\ UNCHANGED done)
  \/ ((\E m \in R : m[2] = 1) /\ (\E m \in R : \E v \in {m[2]} : v + 1 > 1) /\ done' = TRUE /\ UNCHANGED R)
Inv == done => Cardinality(R) > 0
====
"#,
            "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n",
            255,
        ),
    ];

    for &(name, tla, cfg, expected_code) in cases {
        let dir = tlx_testkit::TempDir::with_spec(&format!("msg-count-neg-{name}"), tla, cfg);
        let file = format!("{name}.tla");
        for (tier, tier_args) in CHECK_TIERS {
            let tlc = run_tlx(&dir, &file, &[tier_args[0], "-tlc", "-noautosymmetry"]);
            let def = run_tlx(&dir, &file, &[tier_args[0], "-noautosymmetry"]);
            let opt = run_tlx(&dir, &file, &[tier_args[0], "-optimize", "-noautosymmetry"]);
            assert_eq!(tlc.code, expected_code, "{name} {tier} tlc: {}", tlc.text());
            assert_eq!(def.code, tlc.code, "{name} {tier} default vs tlc: {}", def.text());
            assert_eq!(opt.code, tlc.code, "{name} {tier} opt vs tlc: {}", opt.text());
            assert!(!def.stdout.contains("message-count-projection"), "{name} {tier} default must refuse:\n{}", def.text());
            assert!(!opt.stdout.contains("message-count-projection"), "{name} {tier} opt must refuse:\n{}", opt.text());
        }
    }
}

#[test]
fn existential_receipt_guards_reduce_when_tag_only_and_refuse_when_sender_sensitive() {
    let mk_spec = |name: &str, guard: &str| {
        format!(
            r#"---- MODULE {name} ----
EXTENDS Naturals, FiniteSets
CONSTANTS Proc
VARIABLES pc, bcast, rcvd
Msg == [type : {{"echo", "ready"}}, sndr : Proc]
Init ==
  /\ pc = [p \in Proc |-> "init"]
  /\ bcast = {{}}
  /\ rcvd = [p \in Proc |-> {{}}]
SendEcho(p) ==
  /\ pc[p] = "init"
  /\ bcast' = bcast \cup {{[type |-> "echo", sndr |-> p]}}
  /\ pc' = [pc EXCEPT ![p] = "sent"]
  /\ UNCHANGED rcvd
Recv(p) ==
  /\ \E m \in bcast \ rcvd[p] :
       rcvd' = [rcvd EXCEPT ![p] = @ \cup {{m}}]
  /\ UNCHANGED <<pc, bcast>>
Decide(p) ==
  /\ pc[p] = "sent"
  /\ ({guard})
  /\ bcast' = bcast \cup {{[type |-> "ready", sndr |-> p]}}
  /\ pc' = [pc EXCEPT ![p] = "done"]
  /\ UNCHANGED rcvd
Next ==
  (\E p \in Proc : SendEcho(p) \/ Recv(p) \/ Decide(p))
  \/ UNCHANGED <<pc, bcast, rcvd>>
TypeOK ==
  /\ pc \in [Proc -> {{"init", "sent", "done"}}]
  /\ bcast \subseteq Msg
  /\ rcvd \in [Proc -> SUBSET Msg]
  /\ \A p \in Proc : rcvd[p] \subseteq bcast
====
"#
        )
    };
    let cfg = "CONSTANT Proc = {p1, p2}\nINIT Init\nNEXT Next\nINVARIANT TypeOK\n";

    // Positive: tag-only existential guard `\E m \in rcvd[p] : m.type = "echo"` installs
    // message-count-projection and reduces from 281 to 118 distinct states on both tiers.
    let pos_dir = tlx_testkit::TempDir::with_spec(
        "msg-count-exist-guard-pos",
        &mk_spec("ExistGuardPos", r#"\E m \in rcvd[p] : m.type = "echo""#),
        cfg,
    );
    for (tier, tier_args) in CHECK_TIERS {
        let tlc = run_tlx(&pos_dir, "ExistGuardPos.tla", &[tier_args[0], "-tlc", "-noautosymmetry"]);
        let def = run_tlx(&pos_dir, "ExistGuardPos.tla", &[tier_args[0], "-noautosymmetry"]);
        let opt = run_tlx(&pos_dir, "ExistGuardPos.tla", &[tier_args[0], "-optimize", "-noautosymmetry"]);
        assert_eq!(tlc.code, 0, "pos {tier} tlc: {}", tlc.text());
        assert_eq!(def.code, 0, "pos {tier} def: {}", def.text());
        assert_eq!(opt.code, 0, "pos {tier} opt: {}", opt.text());
        assert_eq!(distinct_states(&tlc.stdout), 281);
        assert!(def.stdout.contains("message-count-projection"), "pos {tier} def must install:\n{}", def.text());
        assert!(opt.stdout.contains("message-count-projection"), "pos {tier} opt must install:\n{}", opt.text());
        assert_eq!(distinct_states(&def.stdout), 118, "pos {tier} def reduced states");
        assert_eq!(distinct_states(&opt.stdout), 118, "pos {tier} opt reduced states");
    }

    // Negative: sender-sensitive existential guard `\E m \in rcvd[p] : m.type = "echo" /\ m.sndr = p` must refuse.
    let neg_dir = tlx_testkit::TempDir::with_spec(
        "msg-count-exist-guard-neg",
        &mk_spec("ExistGuardNeg", r#"\E m \in rcvd[p] : m.type = "echo" /\ m.sndr = p"#),
        cfg,
    );
    for (tier, tier_args) in CHECK_TIERS {
        let tlc = run_tlx(&neg_dir, "ExistGuardNeg.tla", &[tier_args[0], "-tlc", "-noautosymmetry"]);
        let def = run_tlx(&neg_dir, "ExistGuardNeg.tla", &[tier_args[0], "-noautosymmetry"]);
        let opt = run_tlx(&neg_dir, "ExistGuardNeg.tla", &[tier_args[0], "-optimize", "-noautosymmetry"]);
        assert_eq!(tlc.code, 0, "neg {tier} tlc: {}", tlc.text());
        assert_eq!(def.code, 0, "neg {tier} def: {}", def.text());
        assert_eq!(opt.code, 0, "neg {tier} opt: {}", opt.text());
        assert!(!def.stdout.contains("message-count-projection"), "neg {tier} def must refuse:\n{}", def.text());
        assert!(!opt.stdout.contains("message-count-projection"), "neg {tier} opt must refuse:\n{}", opt.text());
        assert_eq!(distinct_states(&def.stdout), distinct_states(&tlc.stdout));
        assert_eq!(distinct_states(&opt.stdout), distinct_states(&tlc.stdout));
    }
}

#[test]
fn standalone_minic1cs_and_dependent_guard_positive_control() {
    // 1. Standalone `-noautosymmetry` on the repository's MiniC1cs model exercises
    //    same-schema record-union TypeOK/receipt discharge, bounded CHOOSE over Values,
    //    and WF_vars(Work) equivalence over `Next == \E i \in Proc : ... \/ UNCHANGED vars`.
    let minic1cs = r#"---- MODULE MiniC1cs ----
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
    let ok_dir = tlx_testkit::TempDir::with_spec("msg-count-minic1cs-ok", minic1cs, ok_cfg);
    for (tier, tier_args) in CHECK_TIERS {
        let proof_dir = tlx_testkit::TempDir::new(&format!("msg-count-minic1cs-proof-{tier}"));
        let pstr = proof_dir.to_str().unwrap();
        let tlc = run_tlx(&ok_dir, "MiniC1cs.tla", &[tier_args[0], "-tlc", "-noautosymmetry"]);
        let def = run_tlx(&ok_dir, "MiniC1cs.tla", &[tier_args[0], "-noautosymmetry"]);
        let opt = run_tlx(&ok_dir, "MiniC1cs.tla", &[tier_args[0], "-optimize", "-noautosymmetry", "-proofdir", pstr]);
        assert_eq!(tlc.code, 0, "MiniC1cs {tier} tlc: {}", tlc.text());
        assert_eq!(def.code, 0, "MiniC1cs {tier} def: {}", def.text());
        assert_eq!(opt.code, 0, "MiniC1cs {tier} opt: {}", opt.text());
        assert_eq!(distinct_states(&tlc.stdout), 136);
        assert!(def.stdout.contains("message-count-projection"), "MiniC1cs {tier} def must install:\n{}", def.text());
        assert!(opt.stdout.contains("message-count-projection"), "MiniC1cs {tier} opt must install:\n{}", opt.text());
        assert!(distinct_states(&def.stdout) < 136, "MiniC1cs {tier} def must reduce below 136: {}", def.text());
        assert_eq!(distinct_states(&opt.stdout), distinct_states(&def.stdout));
        let lean = read_generated_lean(&proof_dir);
        assert!(lean.contains("namespace TlxOptimization.GeneratedMessageCount"));
        assert!(lean.contains("theorem reduced_lasso_lifts"));
    }

    let bad_cfg =
        "CONSTANTS\n  N = 2\n  T = 0\n  Values = {v1, v2}\n  Bottom = Bottom\nSPECIFICATION Spec\nINVARIANT TypeOK\nPROPERTY BadLive\n";
    let bad_dir = tlx_testkit::TempDir::with_spec("msg-count-minic1cs-bad", minic1cs, bad_cfg);
    for (tier, tier_args) in CHECK_TIERS {
        let tlc = run_tlx(&bad_dir, "MiniC1cs.tla", &[tier_args[0], "-tlc", "-noautosymmetry"]);
        let def = run_tlx(&bad_dir, "MiniC1cs.tla", &[tier_args[0], "-noautosymmetry"]);
        assert_eq!(tlc.code, 13, "MiniC1cs BadLive {tier} tlc: {}", tlc.text());
        assert_eq!(def.code, 13, "MiniC1cs BadLive {tier} def: {}", def.text());
        assert!(def.stdout.contains("message-count-projection"), "MiniC1cs BadLive {tier} def must install:\n{}", def.text());
        assert!(def.stdout.contains("Temporal property BadLive was violated"), "{}", def.text());
    }

    // 2. Total positive control for dependent hoisted buffer guard (`OrderNextGuardSafe`)
    //    with `Inv == done => Cardinality(R) > 0` so erasure cannot steal `done`.
    let dep_safe = r#"---- MODULE OrderNextGuardSafe ----
EXTENDS Naturals, FiniteSets
VARIABLES R, done
Msg == {1, 2} \X {1, 2147483647}
Init == R = {} /\ done = FALSE
Next ==
  \/ (Cardinality(R) < 2 /\ \E m \in Msg \ R : R' = R \cup {m} /\ UNCHANGED done)
  \/ ((\E m \in R : m[2] = 1) /\ (\E m \in R : \E v \in {m[2]} : v >= 1) /\ done' = TRUE /\ UNCHANGED R)
Inv == done => Cardinality(R) > 0
====
"#;
    let dep_dir = tlx_testkit::TempDir::with_spec(
        "msg-count-dep-guard-safe",
        dep_safe,
        "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n",
    );
    for (tier, tier_args) in CHECK_TIERS {
        let tlc = run_tlx(&dep_dir, "OrderNextGuardSafe.tla", &[tier_args[0], "-tlc", "-noautosymmetry"]);
        let def = run_tlx(&dep_dir, "OrderNextGuardSafe.tla", &[tier_args[0], "-noautosymmetry"]);
        let opt = run_tlx(&dep_dir, "OrderNextGuardSafe.tla", &[tier_args[0], "-optimize", "-noautosymmetry"]);
        assert_eq!(tlc.code, 0, "dep safe {tier} tlc: {}", tlc.text());
        assert_eq!(def.code, 0, "dep safe {tier} def: {}", def.text());
        assert_eq!(opt.code, 0, "dep safe {tier} opt: {}", opt.text());
        assert!(def.stdout.contains("message-count-projection"), "dep safe {tier} def must install:\n{}", def.text());
        assert!(opt.stdout.contains("message-count-projection"), "dep safe {tier} opt must install:\n{}", opt.text());
        assert!(distinct_states(&def.stdout) < distinct_states(&tlc.stdout));
        assert_eq!(distinct_states(&opt.stdout), distinct_states(&def.stdout));
    }
}

#[test]
fn fairness_and_action_atom_stuttering_error_regressions() {
    let fair_idle_cfg = "SPECIFICATION Spec\nPROPERTY EventuallyDone\nCHECK_DEADLOCK FALSE\n";
    let neg_cases: &[(&str, &str, &str, &str)] = &[
        (
            "FairIdleWF",
            r#"---- MODULE FairIdleWF ----
EXTENDS Naturals, FiniteSets
VARIABLES R, done
vars == <<R, done>>
Msg == [sndr : {1, 2}, seq : {2147483647}]
Init == R = {} /\ done = FALSE
Receive == R = {} /\ \E m \in Msg : R' = R \cup {m} /\ UNCHANGED done
Finish == R /= {} /\ ~done /\ done' = TRUE /\ UNCHANGED R
Next == Receive \/ Finish
Idle == (\E m \in R : m.sndr = 2 /\ m.seq + 1 > 0) /\ UNCHANGED vars
Spec == Init /\ [][Next]_vars /\ WF_vars(Idle \/ Next)
EventuallyDone == <>done
====
"#,
            fair_idle_cfg,
            "Overflow when computing 2147483647+1",
        ),
        (
            "FairIdleSF",
            r#"---- MODULE FairIdleSF ----
EXTENDS Naturals, FiniteSets
VARIABLES R, done
vars == <<R, done>>
Msg == [sndr : {1, 2}, seq : {2147483647}]
Init == R = {} /\ done = FALSE
Receive == R = {} /\ \E m \in Msg : R' = R \cup {m} /\ UNCHANGED done
Finish == R /= {} /\ ~done /\ done' = TRUE /\ UNCHANGED R
Next == Receive \/ Finish
Idle == (\E m \in R : m.sndr = 2 /\ m.seq + 1 > 0) /\ UNCHANGED vars
Spec == Init /\ [][Next]_vars /\ SF_vars(Idle \/ Next)
EventuallyDone == <>done
====
"#,
            fair_idle_cfg,
            "Overflow when computing 2147483647+1",
        ),
        (
            "FairIdleChoose",
            r#"---- MODULE FairIdleChoose ----
EXTENDS Naturals, FiniteSets
VARIABLES R, done
vars == <<R, done>>
Msg == [sndr : {1, 2}, seq : {1}]
Init == R = {} /\ done = FALSE
Receive == R = {} /\ \E m \in Msg : R' = R \cup {m} /\ UNCHANGED done
Finish == R /= {} /\ ~done /\ done' = TRUE /\ UNCHANGED R
Next == Receive \/ Finish
Idle == (R /= {} /\ (CHOOSE m \in R : m.sndr = 1).seq > 0) /\ UNCHANGED vars
Spec == Init /\ [][Next]_vars /\ WF_vars(Idle \/ Next)
EventuallyDone == <>done
====
"#,
            fair_idle_cfg,
            "CHOOSE",
        ),
        (
            "FairIdleActionAtom",
            r#"---- MODULE FairIdleActionAtom ----
EXTENDS Naturals, FiniteSets
VARIABLES R, done
vars == <<R, done>>
Msg == [sndr : {1, 2}, seq : {2147483647}]
Init == R = {} /\ done = FALSE
Receive == R = {} /\ \E m \in Msg : R' = R \cup {m} /\ UNCHANGED done
Finish == R /= {} /\ ~done /\ done' = TRUE /\ UNCHANGED R
Next == Receive \/ Finish
Idle == (\E m \in R : m.sndr = 2 /\ m.seq + 1 > 0) /\ UNCHANGED vars
Spec == Init /\ [][Next]_vars /\ WF_vars(Next)
EventuallyDone == []<><<Idle \/ Next>>_vars
====
"#,
            fair_idle_cfg,
            "Overflow when computing 2147483647+1",
        ),
    ];

    for &(name, tla, cfg, err_needle) in neg_cases {
        let dir = tlx_testkit::TempDir::with_spec(&format!("msg-count-{name}"), tla, cfg);
        let file = format!("{name}.tla");
        for (tier, tier_args) in CHECK_TIERS {
            let tlc = run_tlx(&dir, &file, &[tier_args[0], "-tlc", "-noautosymmetry"]);
            let noproj = run_tlx(&dir, &file, &[tier_args[0], "-noproject", "-noautosymmetry"]);
            let def = run_tlx(&dir, &file, &[tier_args[0], "-noautosymmetry"]);
            let opt = run_tlx(&dir, &file, &[tier_args[0], "-optimize", "-noautosymmetry"]);
            assert_eq!(tlc.code, 255, "{name} {tier} tlc: {}", tlc.text());
            assert_eq!(noproj.code, 255, "{name} {tier} noproj: {}", noproj.text());
            assert_eq!(def.code, 255, "{name} {tier} def: {}", def.text());
            assert_eq!(opt.code, 255, "{name} {tier} opt: {}", opt.text());
            assert!(def.text().contains(err_needle), "{name} {tier} def missing `{err_needle}`:\n{}", def.text());
            assert!(opt.text().contains(err_needle), "{name} {tier} opt missing `{err_needle}`:\n{}", opt.text());
            assert!(!def.stdout.contains("message-count-projection"), "{name} {tier} def must refuse:\n{}", def.text());
            assert!(!opt.stdout.contains("message-count-projection"), "{name} {tier} opt must refuse:\n{}", opt.text());
        }
    }

    // Positive control: a total tag-only stuttering disjunct in `WF_vars(SafeIdle \/ Next)`
    // installs `message-count-projection` and reduces distinct states across both tiers.
    let safe_idle = r#"---- MODULE FairIdleSafe ----
EXTENDS Naturals, FiniteSets
CONSTANTS Proc
VARIABLES pc, bcast, rcvd
vars == <<pc, bcast, rcvd>>
Msg == [type : {"echo"}, sndr : Proc]
Init ==
  /\ pc = [p \in Proc |-> "init"]
  /\ bcast = {}
  /\ rcvd = [p \in Proc |-> {}]
Send(p) ==
  /\ pc[p] = "init"
  /\ bcast' = bcast \cup {[type |-> "echo", sndr |-> p]}
  /\ pc' = [pc EXCEPT ![p] = "sent"]
  /\ UNCHANGED rcvd
Recv(p) ==
  /\ \E m \in bcast \ rcvd[p] : rcvd' = [rcvd EXCEPT ![p] = @ \cup {m}]
  /\ UNCHANGED <<pc, bcast>>
Decide(p) ==
  /\ pc[p] = "sent"
  /\ Cardinality({m \in rcvd[p] : m.type = "echo"}) >= 2
  /\ pc' = [pc EXCEPT ![p] = "done"]
  /\ UNCHANGED <<bcast, rcvd>>
Next == \E p \in Proc : Send(p) \/ Recv(p) \/ Decide(p)
SafeIdle == (\E p \in Proc : \E m \in rcvd[p] : m.type = "echo") /\ UNCHANGED vars
Spec == Init /\ [][Next]_vars /\ WF_vars(SafeIdle \/ Next)
AllDecided == <>(\A p \in Proc : pc[p] = "done")
====
"#;
    let safe_cfg = "CONSTANT Proc = {p1, p2}\nSPECIFICATION Spec\nPROPERTY AllDecided\nCHECK_DEADLOCK FALSE\n";
    let safe_dir = tlx_testkit::TempDir::with_spec("msg-count-fair-idle-safe", safe_idle, safe_cfg);
    for (tier, tier_args) in CHECK_TIERS {
        let tlc = run_tlx(&safe_dir, "FairIdleSafe.tla", &[tier_args[0], "-tlc", "-noautosymmetry"]);
        let def = run_tlx(&safe_dir, "FairIdleSafe.tla", &[tier_args[0], "-noautosymmetry"]);
        let opt = run_tlx(&safe_dir, "FairIdleSafe.tla", &[tier_args[0], "-optimize", "-noautosymmetry"]);
        assert_eq!(tlc.code, 0, "FairIdleSafe {tier} tlc: {}", tlc.text());
        assert_eq!(def.code, 0, "FairIdleSafe {tier} def: {}", def.text());
        assert_eq!(opt.code, 0, "FairIdleSafe {tier} opt: {}", opt.text());
        assert!(def.stdout.contains("message-count-projection"), "FairIdleSafe {tier} def must install:\n{}", def.text());
        assert!(opt.stdout.contains("message-count-projection"), "FairIdleSafe {tier} opt must install:\n{}", opt.text());
        assert!(distinct_states(&def.stdout) < distinct_states(&tlc.stdout));
        assert_eq!(distinct_states(&opt.stdout), distinct_states(&def.stdout));
    }
}

fn generated_states(out: &str) -> u64 {
    let summary = tlx_testkit::cli::counts(out)
        .into_iter()
        .rev()
        .find(|line| line.contains("states generated"))
        .unwrap_or_else(|| panic!("missing generated-states summary in:\n{out}"));
    summary
        .split_whitespace()
        .next()
        .and_then(|tok| tok.parse::<u64>().ok())
        .unwrap_or_else(|| panic!("failed to parse generated states from {summary:?}"))
}

#[test]
fn composed_safety_and_constrained_auto_and_declared_symmetry() {
    let spec = r#"---- MODULE MsgCountSymSafety ----
EXTENDS TLC, Naturals, FiniteSets
CONSTANTS Proc
VARIABLES pc, bcast, rcvd
vars == <<pc, bcast, rcvd>>
Msg == [type : {"echo", "ready"}, sndr : Proc]
Sym == Permutations(Proc)
Init ==
  /\ pc = [p \in Proc |-> "init"]
  /\ bcast = {}
  /\ rcvd = [p \in Proc |-> {}]
SendEcho(p) ==
  /\ pc[p] = "init"
  /\ bcast' = bcast \cup {[type |-> "echo", sndr |-> p]}
  /\ pc' = [pc EXCEPT ![p] = "sent"]
  /\ UNCHANGED rcvd
Recv(p) ==
  /\ \E m \in bcast \ rcvd[p] : rcvd' = [rcvd EXCEPT ![p] = @ \cup {m}]
  /\ UNCHANGED <<pc, bcast>>
Decide(p) ==
  /\ pc[p] = "sent"
  /\ Cardinality({m \in rcvd[p] : m.type = "echo"}) >= 2
  /\ bcast' = bcast \cup {[type |-> "ready", sndr |-> p]}
  /\ pc' = [pc EXCEPT ![p] = "done"]
  /\ UNCHANGED rcvd
Next ==
  (\E p \in Proc : SendEcho(p) \/ Recv(p) \/ Decide(p))
  \/ UNCHANGED <<<<bcast, rcvd>>, pc>>
TypeOK ==
  /\ pc \in [Proc -> {"init", "sent", "done"}]
  /\ bcast \subseteq Msg
  /\ rcvd \in [Proc -> SUBSET Msg]
  /\ \A p \in Proc : rcvd[p] \subseteq bcast
StateLimit == \A p \in Proc : Cardinality(rcvd[p]) <= 2
MonoRecv == \A p \in Proc : Cardinality(rcvd'[p]) >= Cardinality(rcvd[p])
StepSafe == [][\A p \in Proc : pc[p] = "done" => pc'[p] = "done"]_vars
NoDecide == \A p \in Proc : pc[p] /= "done"
====
"#;

    let cases: &[(&str, &str, bool, bool)] = &[
        ("auto-model", "CONSTANTS Proc = {p1, p2}\nINIT Init\nNEXT Next\nINVARIANT TypeOK\nCHECK_DEADLOCK FALSE\n", false, false),
        (
            "auto-int-constr",
            "CONSTANTS Proc = {1, 2}\nINIT Init\nNEXT Next\nINVARIANT TypeOK\nCONSTRAINT StateLimit\nACTION_CONSTRAINT MonoRecv\nPROPERTY StepSafe\nCHECK_DEADLOCK FALSE\n",
            true,
            true,
        ),
        (
            "declared-model",
            "CONSTANTS Proc = {p1, p2}\nSYMMETRY Sym\nINIT Init\nNEXT Next\nINVARIANT TypeOK\nCHECK_DEADLOCK FALSE\n",
            false,
            false,
        ),
    ];
    for &(label, cfg, is_int, is_constr) in cases {
        let dir = tlx_testkit::TempDir::with_spec(&format!("msg-count-sym-{label}"), spec, cfg);
        let proof_dir = dir.join("proofs");
        for (tier, tier_args) in CHECK_TIERS {
            let tlc = run_tlx(&dir, "MsgCountSymSafety.tla", &[tier_args[0], "-tlc"]);
            let sym_only = run_tlx(&dir, "MsgCountSymSafety.tla", &[tier_args[0], "-noproject"]);
            let proj_only = run_tlx(&dir, "MsgCountSymSafety.tla", &[tier_args[0], "-noautosymmetry"]);
            let def = run_tlx(&dir, "MsgCountSymSafety.tla", &[tier_args[0]]);
            let opt = tlx_testkit::tlx_default!()
                .check("MsgCountSymSafety.tla")
                .args(tier_args)
                .args(["-optimize", "-proofdir"])
                .arg(&proof_dir)
                .env("TLX_PARANOID", "1")
                .dir(&dir)
                .timeout(Duration::from_secs(60))
                .run();
            for (name, run) in [("tlc", &tlc), ("sym_only", &sym_only), ("proj_only", &proj_only), ("def", &def), ("opt", &opt)] {
                assert_eq!(run.code, 0, "{label} {tier} {name}: {}", run.text());
            }
            assert!(def.stdout.contains("message-count-projection"), "{label} {tier} def: {}", def.text());
            assert!(def.stdout.contains("composed with symmetry Permutations(Proc)"), "{label} {tier} def: {}", def.text());
            assert!(opt.stdout.contains("message-count-projection"), "{label} {tier} opt: {}", opt.text());
            assert!(opt.stdout.contains("composed with symmetry Permutations(Proc)"), "{label} {tier} opt: {}", opt.text());

            let (d_sym, g_sym) = (distinct_states(&sym_only.stdout), generated_states(&sym_only.stdout));
            let (d_def, g_def) = (distinct_states(&def.stdout), generated_states(&def.stdout));
            let (d_opt, g_opt) = (distinct_states(&opt.stdout), generated_states(&opt.stdout));
            assert!(d_def < d_sym, "{label} {tier}: composed ({d_def}) must beat symmetry-only ({d_sym})");
            assert!(g_def < g_sym, "{label} {tier}: composed gen ({g_def}) must beat symmetry-only gen ({g_sym})");
            assert_eq!(d_def, d_opt, "{label} {tier}: default and -optimize distinct counts must agree");
            assert_eq!(g_def, g_opt, "{label} {tier}: default and -optimize generated counts must agree");
            if !cfg.contains("SYMMETRY Sym") {
                let d_proj = distinct_states(&proj_only.stdout);
                assert!(d_def < d_proj, "{label} {tier}: composed ({d_def}) must beat projection-only ({d_proj})");
            }
        }
        let lean = read_generated_lean(&proof_dir);
        assert!(lean.contains("namespace TlxOptimization.GeneratedMessageCountSymmetry"), "{label}");
        assert!(lean.contains("theorem msg_count_certificate"), "{label}");
        assert!(lean.contains("theorem symmetry_certificate"), "{label}");
        assert!(lean.contains("theorem orbit_key_equivalent"), "{label}");
        if is_int {
            assert!(lean.contains("theorem sorts_valid"), "{label}");
        }
        if is_constr {
            assert!(lean.contains("theorem msg_count_constrained_certificate"), "{label}");
            assert!(lean.contains("theorem symmetry_constrained_certificate"), "{label}");
        }
    }

    for (label, cfg) in [
        ("bad-auto", "CONSTANTS Proc = {p1, p2}\nINIT Init\nNEXT Next\nINVARIANT NoDecide\nCHECK_DEADLOCK FALSE\n"),
        ("bad-declared", "CONSTANTS Proc = {p1, p2}\nSYMMETRY Sym\nINIT Init\nNEXT Next\nINVARIANT NoDecide\nCHECK_DEADLOCK FALSE\n"),
    ] {
        let dir = tlx_testkit::TempDir::with_spec(&format!("msg-count-sym-{label}"), spec, cfg);
        for (tier, tier_args) in CHECK_TIERS {
            let tlc = run_tlx(&dir, "MsgCountSymSafety.tla", &[tier_args[0], "-tlc"]);
            let def = run_tlx(&dir, "MsgCountSymSafety.tla", &[tier_args[0]]);
            assert_eq!(tlc.code, 12, "{label} {tier} tlc: {}", tlc.text());
            assert_eq!(def.code, 12, "{label} {tier} def: {}", def.text());
            assert!(def.stdout.contains("message-count-projection"), "{label} {tier}: {}", def.text());
            assert!(def.stdout.contains("composed with symmetry Permutations(Proc)"), "{label} {tier}: {}", def.text());
            assert!(def.text().contains("Invariant NoDecide is violated"), "{label} {tier}: {}", def.text());
            assert!(def.text().contains("sndr"), "{label} {tier}: concrete trace must keep concrete records:\n{}", def.text());
        }
    }
}

#[test]
fn composed_temporal_liveness_auto_and_declared_symmetry_and_lasso_lifting() {
    let consensus = r#"---- MODULE CompLiveCons ----
EXTENDS TLC, Naturals, FiniteSets
CONSTANTS Proc, Values
VARIABLES pc, val, bcast, rcvd
vars == <<pc, val, bcast, rcvd>>
Msg == [type : {"propose"}, v : Values, sndr : Proc]
Sym == Permutations(Proc) \cup Permutations(Values)
Init ==
  /\ val \in [Proc -> Values]
  /\ pc = [p \in Proc |-> "propose"]
  /\ bcast = {}
  /\ rcvd = [p \in Proc |-> {}]
Propose(p) ==
  /\ pc[p] = "propose"
  /\ bcast' = bcast \cup {[type |-> "propose", v |-> val[p], sndr |-> p]}
  /\ pc' = [pc EXCEPT ![p] = "wait"]
  /\ UNCHANGED <<val, rcvd>>
Recv(p) ==
  /\ \E m \in bcast \ rcvd[p] : rcvd' = [rcvd EXCEPT ![p] = @ \cup {m}]
  /\ UNCHANGED <<pc, val, bcast>>
Decide(p) ==
  /\ pc[p] = "wait"
  /\ \E v \in Values : Cardinality({m \in rcvd[p] : m.type = "propose" /\ m.v = v}) >= 2
  /\ pc' = [pc EXCEPT ![p] = "done"]
  /\ UNCHANGED <<val, bcast, rcvd>>
Next == \E p \in Proc : Propose(p) \/ Recv(p) \/ Decide(p)
Spec == Init /\ [][Next]_vars /\ WF_vars(Next)
TypeOK ==
  /\ val \in [Proc -> Values]
  /\ pc \in [Proc -> {"propose", "wait", "done"}]
  /\ bcast \subseteq Msg
  /\ rcvd \in [Proc -> SUBSET Msg]
  /\ \A p \in Proc : rcvd[p] \subseteq bcast
EventuallyDone == <>(\A p \in Proc : pc[p] = "done")
====
"#;

    for (label, cfg, has_decl) in [
        (
            "auto",
            "CONSTANTS\n  Proc = {p1, p2, p3}\n  Values = {v1, v2}\nSPECIFICATION Spec\nINVARIANT TypeOK\nPROPERTY EventuallyDone\nCHECK_DEADLOCK FALSE\n",
            false,
        ),
        (
            "declared",
            "CONSTANTS\n  Proc = {p1, p2, p3}\n  Values = {v1, v2}\nSYMMETRY Sym\nSPECIFICATION Spec\nINVARIANT TypeOK\nPROPERTY EventuallyDone\nCHECK_DEADLOCK FALSE\n",
            true,
        ),
    ] {
        let dir = tlx_testkit::TempDir::with_spec(&format!("msg-count-sym-live-{label}"), consensus, cfg);
        let proof_dir = dir.join("proofs");
        for (tier, tier_args) in CHECK_TIERS {
            let sym_only = run_tlx(&dir, "CompLiveCons.tla", &[tier_args[0], "-noproject"]);
            let def = run_tlx(&dir, "CompLiveCons.tla", &[tier_args[0]]);
            let opt = tlx_testkit::tlx_default!()
                .check("CompLiveCons.tla")
                .args(tier_args)
                .args(["-optimize", "-proofdir"])
                .arg(&proof_dir)
                .env("TLX_PARANOID", "1")
                .dir(&dir)
                .timeout(Duration::from_secs(60))
                .run();
            assert_eq!(sym_only.code, 0, "{label} {tier} sym_only: {}", sym_only.text());
            assert_eq!(def.code, 0, "{label} {tier} def: {}", def.text());
            assert_eq!(opt.code, 0, "{label} {tier} opt: {}", opt.text());
            assert!(def.stdout.contains("message-count-projection"), "{label} {tier}: {}", def.text());
            assert!(def.stdout.contains("safety and liveness checks"), "{label} {tier}: {}", def.text());
            assert!(def.stdout.contains("composed with symmetry"), "{label} {tier}: {}", def.text());
            let d_sym = distinct_states(&sym_only.stdout);
            let d_def = distinct_states(&def.stdout);
            let d_opt = distinct_states(&opt.stdout);
            assert!(d_def < d_sym, "{label} {tier}: composed ({d_def}) must beat symmetry-only ({d_sym})");
            assert_eq!(d_def, d_opt, "{label} {tier}: default and -optimize must match");
            if !has_decl {
                let proj_only = run_tlx(&dir, "CompLiveCons.tla", &[tier_args[0], "-noautosymmetry"]);
                assert_eq!(proj_only.code, 0, "{label} {tier} proj_only: {}", proj_only.text());
                assert!(d_def < distinct_states(&proj_only.stdout), "{label} {tier}: composed must beat projection-only");
            }
        }
        let lean = read_generated_lean(&proof_dir);
        assert!(lean.contains("namespace TlxOptimization.GeneratedMessageCountTemporalSymmetry"), "{label}");
        assert!(lean.contains("theorem temporal_optimization_correct"), "{label}");
        assert!(lean.contains("theorem quotient_lasso_lifts"), "{label}");
        assert!(lean.contains("theorem orbit_finite"), "{label}");
    }

    let cycling = r#"---- MODULE CompLiveCycle ----
EXTENDS TLC, Naturals, FiniteSets
CONSTANTS Proc
VARIABLES pc, tick, bcast, rcvd
vars == <<pc, tick, bcast, rcvd>>
Msg == [type : {"echo"}, sndr : Proc]
Sym == Permutations(Proc)
Init == pc = [p \in Proc |-> "init"] /\ tick = 0 /\ bcast = {} /\ rcvd = [p \in Proc |-> {}]
SendEcho(p) == pc[p] = "init" /\ bcast' = bcast \cup {[type |-> "echo", sndr |-> p]} /\ pc' = [pc EXCEPT ![p] = "sent"] /\ UNCHANGED <<tick, rcvd>>
Recv(p) == (\E m \in bcast \ rcvd[p] : rcvd' = [rcvd EXCEPT ![p] = @ \cup {m}]) /\ UNCHANGED <<pc, tick, bcast>>
Decide(p) == pc[p] = "sent" /\ Cardinality({m \in rcvd[p] : m.type = "echo"}) >= 2 /\ pc' = [pc EXCEPT ![p] = "done"] /\ UNCHANGED <<tick, bcast, rcvd>>
FlipTick == (\A p \in Proc : pc[p] = "done") /\ tick' = 1 - tick /\ UNCHANGED <<pc, bcast, rcvd>>
Next == (\E p \in Proc : SendEcho(p) \/ Recv(p) \/ Decide(p)) \/ FlipTick
Spec == Init /\ [][Next]_vars /\ WF_vars(Next)
AlwaysEventuallyInit == []<>(\E p \in Proc : pc[p] = "init")
====
"#;
    for (label, cfg) in [
        ("auto", "CONSTANTS Proc = {p1, p2}\nSPECIFICATION Spec\nPROPERTY AlwaysEventuallyInit\nCHECK_DEADLOCK FALSE\n"),
        ("declared", "CONSTANTS Proc = {p1, p2}\nSYMMETRY Sym\nSPECIFICATION Spec\nPROPERTY AlwaysEventuallyInit\nCHECK_DEADLOCK FALSE\n"),
    ] {
        let dir = tlx_testkit::TempDir::with_spec(&format!("msg-count-sym-cycle-{label}"), cycling, cfg);
        for (tier, tier_args) in CHECK_TIERS {
            let tlc = run_tlx(&dir, "CompLiveCycle.tla", &[tier_args[0], "-tlc"]);
            let def = run_tlx(&dir, "CompLiveCycle.tla", &[tier_args[0]]);
            assert_eq!(tlc.code, 13, "{label} {tier} tlc: {}", tlc.text());
            assert_eq!(def.code, 13, "{label} {tier} def: {}", def.text());
            assert!(def.stdout.contains("message-count-projection"), "{label} {tier}: {}", def.text());
            assert!(def.stdout.contains("composed with symmetry Permutations(Proc)"), "{label} {tier}: {}", def.text());
            assert!(def.text().contains("Temporal property AlwaysEventuallyInit was violated"), "{label} {tier}: {}", def.text());
            assert!(def.text().contains("Back to state"), "{label} {tier}: expected periodic lasso:\n{}", def.text());
        }
    }
}

#[test]
fn composed_tuple_two_tags_int_scalarsets_computed_fairness_and_negative_refusals() {
    // 1. Flat 3-tuple with 2 tags across both `1..N` and `0..(N - 1)` Int scalarsets.
    for (label, proc_def) in [("one-based", "1..N"), ("zero-based", "0..(N - 1)")] {
        let spec = format!(
            r#"---- MODULE TupleTwoTagsCli ----
EXTENDS Naturals, FiniteSets
CONSTANTS N
VARIABLES pc, bcast, rcvd
Proc == {proc_def}
Msg == {{"echo", "ready"}} \X Proc \X Proc
Init == pc = [p \in Proc |-> "init"] /\ bcast = {{}} /\ rcvd = [p \in Proc |-> {{}}]
SendEcho(p) == pc[p] = "init" /\ (\E q \in Proc : bcast' = bcast \cup {{<<"echo", q, p>>}}) /\ pc' = [pc EXCEPT ![p] = "sent"] /\ UNCHANGED rcvd
Recv(p) == (\E m \in bcast \ rcvd[p] : rcvd' = [rcvd EXCEPT ![p] = @ \cup {{m}}]) /\ UNCHANGED <<pc, bcast>>
Decide(p) == pc[p] = "sent" /\ (\E q \in Proc : Cardinality({{m \in rcvd[p] : m[1] = "echo" /\ m[2] = q}}) >= 2) /\ pc' = [pc EXCEPT ![p] = "done"] /\ UNCHANGED <<bcast, rcvd>>
Next == (\E p \in Proc : SendEcho(p) \/ Recv(p) \/ Decide(p)) \/ UNCHANGED <<<<bcast, rcvd>>, pc>>
TypeOK == pc \in [Proc -> {{"init", "sent", "done"}}] /\ bcast \subseteq Msg /\ rcvd \in [Proc -> SUBSET Msg] /\ \A p \in Proc : rcvd[p] \subseteq bcast
====
"#
        );
        let cfg = "CONSTANTS N = 2\nINIT Init\nNEXT Next\nINVARIANT TypeOK\nCHECK_DEADLOCK FALSE\n";
        let dir = tlx_testkit::TempDir::with_spec(&format!("msg-count-sym-tuple-{label}"), &spec, cfg);
        let proof_dir = dir.join("proofs");
        for (tier, tier_args) in CHECK_TIERS {
            let tlc = run_tlx(&dir, "TupleTwoTagsCli.tla", &[tier_args[0], "-tlc"]);
            let sym_only = run_tlx(&dir, "TupleTwoTagsCli.tla", &[tier_args[0], "-noproject"]);
            let proj_only = run_tlx(&dir, "TupleTwoTagsCli.tla", &[tier_args[0], "-noautosymmetry"]);
            let opt = tlx_testkit::tlx_default!()
                .check("TupleTwoTagsCli.tla")
                .args(tier_args)
                .args(["-optimize", "-proofdir"])
                .arg(&proof_dir)
                .env("TLX_PARANOID", "1")
                .dir(&dir)
                .timeout(Duration::from_secs(60))
                .run();
            assert_eq!(tlc.code, 0, "{label} {tier} tlc: {}", tlc.text());
            assert_eq!(opt.code, 0, "{label} {tier} opt: {}", opt.text());
            assert!(opt.stdout.contains("message-count-projection"), "{label} {tier}: {}", opt.text());
            assert!(opt.stdout.contains("composed with symmetry Permutations(Proc)"), "{label} {tier}: {}", opt.text());
            let d_opt = distinct_states(&opt.stdout);
            assert!(d_opt < distinct_states(&sym_only.stdout), "{label} {tier}: composed must beat sym-only");
            assert!(d_opt < distinct_states(&proj_only.stdout), "{label} {tier}: composed must beat proj-only");
        }
        let lean = read_generated_lean(&proof_dir);
        assert!(lean.contains("namespace TlxOptimization.GeneratedMessageCountSymmetry"), "{label}");
        assert!(lean.contains("theorem sorts_valid"), "{label}");
    }

    // 2. Computed fairness subscript `WF_<<Cardinality(rcvd[p1])>>(Next)`:
    //    - composes with automatic `Permutations(Workers)` when `Proc == {Leader} \cup Workers` (mixed SymDom),
    //    - composes with declared `SYMMETRY Permutations(Proc \ {p1})` (fixed `p1`),
    //    - fails closed under declared `SYMMETRY Permutations(Proc)` (moved `p1`),
    //    - equivariant `WF_<<[p \in Proc |-> Cardinality(rcvd[p])]>>(Next)` composes with `Permutations(Proc)`.
    let fair_sub_spec = r#"---- MODULE CompFairSub ----
EXTENDS TLC, Naturals, FiniteSets
CONSTANTS Proc, p1
VARIABLES pc, bcast, rcvd
vars == <<pc, bcast, rcvd>>
Msg == [type : {"echo"}, sndr : Proc]
SymAll == Permutations(Proc)
SymFixed == Permutations(Proc \ {p1})
Init == pc = [p \in Proc |-> "init"] /\ bcast = {} /\ rcvd = [p \in Proc |-> {}]
Send(p) == pc[p] = "init" /\ bcast' = bcast \cup {[type |-> "echo", sndr |-> p]} /\ pc' = [pc EXCEPT ![p] = "sent"] /\ UNCHANGED rcvd
Recv(p) == (\E m \in bcast \ rcvd[p] : rcvd' = [rcvd EXCEPT ![p] = @ \cup {m}]) /\ UNCHANGED <<pc, bcast>>
Decide(p) == pc[p] = "sent" /\ Cardinality({m \in rcvd[p] : m.type = "echo"}) >= 2 /\ pc' = [pc EXCEPT ![p] = "done"] /\ UNCHANGED <<bcast, rcvd>>
Next == \E p \in Proc : Send(p) \/ Recv(p) \/ Decide(p)
SpecFixed == Init /\ [][Next]_vars /\ WF_vars(Next) /\ WF_<<Cardinality(rcvd[p1])>>(Next)
SpecEquiv == Init /\ [][Next]_vars /\ WF_vars(Next) /\ WF_<<[p \in Proc |-> Cardinality(rcvd[p])]>>(Next)
EventuallyDone == <>(\A p \in Proc : pc[p] = "done")
====
"#;
    let fair_mixed_spec = r#"---- MODULE CompFairMixed ----
EXTENDS Naturals, FiniteSets
CONSTANTS Leader, Workers
VARIABLES pc, bcast, rcvd
vars == <<pc, bcast, rcvd>>
Proc == {Leader} \cup Workers
Msg == [type : {"echo"}, sndr : Proc]
Init == pc = [p \in Proc |-> "init"] /\ bcast = {} /\ rcvd = [p \in Proc |-> {}]
Send(p) == pc[p] = "init" /\ bcast' = bcast \cup {[type |-> "echo", sndr |-> p]} /\ pc' = [pc EXCEPT ![p] = "sent"] /\ UNCHANGED rcvd
Recv(p) == (\E m \in bcast \ rcvd[p] : rcvd' = [rcvd EXCEPT ![p] = @ \cup {m}]) /\ UNCHANGED <<pc, bcast>>
Decide(p) == pc[p] = "sent" /\ Cardinality({m \in rcvd[p] : m.type = "echo"}) >= 2 /\ pc' = [pc EXCEPT ![p] = "done"] /\ UNCHANGED <<bcast, rcvd>>
Next == \E p \in Proc : Send(p) \/ Recv(p) \/ Decide(p)
Spec == Init /\ [][Next]_vars /\ WF_vars(Next) /\ WF_<<Cardinality(rcvd[Leader])>>(Next)
EventuallyDone == <>(\A p \in Proc : pc[p] = "done")
====
"#;
    for (label, file, tla, cfg, expected_group) in [
        (
            "fixed-leader-auto",
            "CompFairMixed.tla",
            fair_mixed_spec,
            "CONSTANTS Leader = p1\n  Workers = {p2, p3}\nSPECIFICATION Spec\nPROPERTY EventuallyDone\nCHECK_DEADLOCK FALSE\n",
            Some("Permutations(Workers)"),
        ),
        (
            "fixed-p1-declared",
            "CompFairSub.tla",
            fair_sub_spec,
            "CONSTANTS Proc = {p1, p2, p3}\n  p1 = p1\nSYMMETRY SymFixed\nSPECIFICATION SpecFixed\nPROPERTY EventuallyDone\nCHECK_DEADLOCK FALSE\n",
            Some("Permutations({p2, p3})"),
        ),
        (
            "moved-p1-refuses",
            "CompFairSub.tla",
            fair_sub_spec,
            "CONSTANTS Proc = {p1, p2}\n  p1 = p1\nSYMMETRY SymAll\nSPECIFICATION SpecFixed\nPROPERTY EventuallyDone\nCHECK_DEADLOCK FALSE\n",
            None,
        ),
        (
            "equiv-map",
            "CompFairSub.tla",
            fair_sub_spec,
            "CONSTANTS Proc = {p1, p2}\n  p1 = p1\nSPECIFICATION SpecEquiv\nPROPERTY EventuallyDone\nCHECK_DEADLOCK FALSE\n",
            Some("Permutations(Proc)"),
        ),
    ] {
        let dir = tlx_testkit::TempDir::with_spec(&format!("msg-count-sym-fair-{label}"), tla, cfg);
        let proof_dir = dir.join("proofs");
        for (tier, tier_args) in CHECK_TIERS {
            let opt = tlx_testkit::tlx_default!()
                .check(file)
                .args(tier_args)
                .args(["-optimize", "-proofdir"])
                .arg(&proof_dir)
                .env("TLX_PARANOID", "1")
                .dir(&dir)
                .timeout(Duration::from_secs(60))
                .run();
            assert_eq!(opt.code, 0, "{label} {tier}: {}", opt.text());
            if let Some(group) = expected_group {
                assert!(opt.stdout.contains("message-count-projection"), "{label} {tier}: {}", opt.text());
                assert!(opt.stdout.contains(group), "{label} {tier}: expected {group} in:\n{}", opt.text());
            } else {
                assert!(!opt.stdout.contains("message-count-projection"), "{label} {tier} must fail closed:\n{}", opt.text());
            }
        }
        if expected_group.is_some() {
            let lean = read_generated_lean(&proof_dir);
            assert!(lean.contains("namespace TlxOptimization.GeneratedMessageCountTemporalSymmetry"), "{label}");
        }
    }

    // 3. Negative refusals under active symmetry (`ObsSndr`, `Routes`, `Pool`, `Pair`, `Sentinel`)
    //    must refuse `message-count-projection` and match `-tlc` exit codes on both tiers.
    let neg_cases: &[(&str, &str, &str, i32)] = &[
        (
            "ObsSndrSym",
            r#"---- MODULE ObsSndrSym ----
EXTENDS TLC, Naturals, FiniteSets
CONSTANTS Proc
VARIABLES bcast, rcvd
Sym == Permutations(Proc)
Init == bcast = {[type |-> "a", sndr |-> p] : p \in Proc} /\ rcvd = [p \in Proc |-> {}]
Next == (\E p \in Proc : \E m \in bcast \ rcvd[p] : m.sndr /= p /\ rcvd' = [rcvd EXCEPT ![p] = @ \cup {m}] /\ UNCHANGED bcast) \/ UNCHANGED <<bcast, rcvd>>
Inv == \A p \in Proc : \A m \in rcvd[p] : m.sndr /= p
====
"#,
            "CONSTANTS Proc = {p1, p2}\nSYMMETRY Sym\nINIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n",
            0,
        ),
        (
            "RoutesSym",
            r#"---- MODULE RoutesSym ----
EXTENDS TLC, Naturals, FiniteSets
CONSTANTS Proc
VARIABLES bcast, rcvd, route
Sym == Permutations(Proc)
Init == bcast = {[type |-> "a", sndr |-> p] : p \in Proc} /\ rcvd = [p \in Proc |-> {}] /\ route = [p \in Proc |-> p]
Next == \E m \in bcast : rcvd' = [j \in Proc |-> IF j = route[j] THEN rcvd[j] \cup {m} ELSE rcvd[j]] /\ UNCHANGED <<bcast, route>>
Inv == \A p \in Proc : Cardinality(rcvd[p]) <= 2
====
"#,
            "CONSTANTS Proc = {p1, p2}\nSYMMETRY Sym\nINIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n",
            0,
        ),
        (
            "PoolSym",
            r#"---- MODULE PoolSym ----
EXTENDS TLC, Naturals, FiniteSets
CONSTANTS Proc
VARIABLES flag, rcvd
Sym == Permutations(Proc)
StepFlag == flag = 0 /\ flag' = 1
DynPool == IF ENABLED StepFlag THEN {[type |-> "a", sndr |-> p] : p \in Proc} ELSE {}
Init == flag = 0 /\ rcvd = {}
Next == (\E m \in DynPool \ rcvd : rcvd' = rcvd \cup {m} /\ UNCHANGED flag) \/ (flag = 0 /\ flag' = 1 /\ UNCHANGED rcvd)
Inv == Cardinality(rcvd) <= 2
====
"#,
            "CONSTANTS Proc = {p1, p2}\nSYMMETRY Sym\nINIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n",
            0,
        ),
        (
            "PairSym",
            r#"---- MODULE PairSym ----
EXTENDS TLC, Naturals, FiniteSets
CONSTANTS Proc
VARIABLES pool, rcvd
Sym == Permutations(Proc)
Msg == (Proc \X Proc) \X {0}
Init == pool = Msg /\ rcvd = {}
Next == (\E m \in pool \ rcvd : rcvd' = rcvd \cup {m} /\ UNCHANGED pool) \/ UNCHANGED <<pool, rcvd>>
Inv == rcvd \in SUBSET Msg /\ Cardinality({m \in rcvd : m[2] = 0}) <= 4
====
"#,
            "CONSTANTS Proc = {p1, p2}\nSYMMETRY Sym\nINIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n",
            0,
        ),
        (
            "SentinelSym",
            r#"---- MODULE SentinelSym ----
EXTENDS Naturals, FiniteSets
CONSTANTS N
VARIABLES bcast, rcvd, stepped
Proc == 1..N
Init == bcast = {[type |-> "a", sndr |-> p] : p \in Proc} /\ rcvd = [p \in Proc |-> {}] /\ stepped = FALSE
Next == \E i \in 0..N, m \in bcast : rcvd' = [j \in Proc |-> IF j = i THEN rcvd[j] \cup {m} ELSE rcvd[j]] /\ stepped' = TRUE /\ UNCHANGED bcast
Inv == stepped => (Cardinality(rcvd[1]) + Cardinality(rcvd[2]) > 0)
====
"#,
            "CONSTANTS N = 2\nINIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n",
            12,
        ),
    ];
    for &(name, tla, cfg, expected_code) in neg_cases {
        let dir = tlx_testkit::TempDir::with_spec(&format!("msg-count-sym-neg-{name}"), tla, cfg);
        let file = format!("{name}.tla");
        for (tier, tier_args) in CHECK_TIERS {
            let tlc = run_tlx(&dir, &file, &[tier_args[0], "-tlc"]);
            let def = run_tlx(&dir, &file, &[tier_args[0]]);
            let opt = run_tlx(&dir, &file, &[tier_args[0], "-optimize"]);
            assert_eq!(tlc.code, expected_code, "{name} {tier} tlc: {}", tlc.text());
            assert_eq!(def.code, tlc.code, "{name} {tier} def vs tlc: {}", def.text());
            assert_eq!(opt.code, tlc.code, "{name} {tier} opt vs tlc: {}", opt.text());
            assert!(!def.stdout.contains("message-count-projection"), "{name} {tier} def must refuse:\n{}", def.text());
            assert!(!opt.stdout.contains("message-count-projection"), "{name} {tier} opt must refuse:\n{}", opt.text());
        }
    }
}

#[test]
fn composed_filtered_receive_spellings_activation_and_counts() {
    let single_cases: &[(&str, &str)] = &[
        ("guard-filter", r#"\E m \in bcast \ rcvd[p] : m.type = "echo" /\ rcvd' = [rcvd EXCEPT ![p] = @ \cup {m}]"#),
        ("diff-setfilter", r#"\E m \in {x \in bcast \ rcvd[p] : x.type = "echo"} : rcvd' = [rcvd EXCEPT ![p] = @ \cup {m}]"#),
        ("pool-setfilter-diff", r#"\E m \in {x \in bcast : x.type = "echo"} \ rcvd[p] : rcvd' = [rcvd EXCEPT ![p] = @ \cup {m}]"#),
        (
            "outer-msg-setfilter",
            r#"\E m \in {x \in Msg : x.type = "echo"} : m \in bcast \ rcvd[p] /\ rcvd' = [rcvd EXCEPT ![p] = @ \cup {m}]"#,
        ),
    ];
    let subset_case =
        ("subset-setfilter", r#"\E S \in SUBSET {x \in bcast \ rcvd[p] : x.type = "echo"} : rcvd' = [rcvd EXCEPT ![p] = @ \cup S]"#);
    let cfg = "CONSTANTS Proc = {p1, p2}\nINIT Init\nNEXT Next\nINVARIANT TypeOK\nCHECK_DEADLOCK FALSE\n";

    let run_case = |label: &str, recv_line: &str| -> (u64, u64, u64) {
        let tla = format!(
            "---- MODULE FilteredRecvCli ----\n\
             EXTENDS Naturals, FiniteSets\n\
             CONSTANTS Proc\n\
             VARIABLES pc, bcast, rcvd\n\
             Msg == [type : {{\"echo\", \"ready\"}}, sndr : Proc]\n\
             Init == pc = [p \\in Proc |-> \"init\"] /\\ bcast = {{}} /\\ rcvd = [p \\in Proc |-> {{}}]\n\
             Send(p) == pc[p] = \"init\" /\\ bcast' = bcast \\cup {{[type |-> \"echo\", sndr |-> p]}} /\\ pc' = [pc EXCEPT ![p] = \"sent\"] /\\ UNCHANGED rcvd\n\
             Recv(p) == ({recv_line}) /\\ UNCHANGED <<pc, bcast>>\n\
             Decide(p) == pc[p] = \"sent\" /\\ Cardinality({{m \\in rcvd[p] : m.type = \"echo\"}}) >= 2 /\\ bcast' = bcast \\cup {{[type |-> \"ready\", sndr |-> p]}} /\\ pc' = [pc EXCEPT ![p] = \"done\"] /\\ UNCHANGED rcvd\n\
             Next == (\\E p \\in Proc : Send(p) \\/ Recv(p) \\/ Decide(p)) \\/ UNCHANGED <<<<bcast, rcvd>>, pc>>\n\
             TypeOK == pc \\in [Proc -> {{\"init\", \"sent\", \"done\"}}] /\\ bcast \\subseteq Msg /\\ rcvd \\in [Proc -> SUBSET Msg] /\\ \\A p \\in Proc : rcvd[p] \\subseteq bcast\n\
             ====\n"
        );
        let dir = tlx_testkit::TempDir::with_spec(&format!("msg-count-sym-filt-cli-{label}"), &tla, cfg);
        let proof_dir = dir.join("proofs");
        let mut counts = None;
        for (tier, tier_args) in CHECK_TIERS {
            let sym_only = run_tlx(&dir, "FilteredRecvCli.tla", &[tier_args[0], "-noproject"]);
            let proj_only = run_tlx(&dir, "FilteredRecvCli.tla", &[tier_args[0], "-noautosymmetry"]);
            let opt = tlx_testkit::tlx_default!()
                .check("FilteredRecvCli.tla")
                .args(tier_args)
                .args(["-optimize", "-proofdir"])
                .arg(&proof_dir)
                .env("TLX_PARANOID", "1")
                .dir(&dir)
                .timeout(Duration::from_secs(60))
                .run();
            assert_eq!((sym_only.code, proj_only.code, opt.code), (0, 0, 0), "{label} {tier}: {}", opt.text());
            assert!(
                opt.stdout.contains("message-count-projection") && opt.stdout.contains("composed with symmetry Permutations(Proc)"),
                "{label} {tier}: {}",
                opt.text()
            );
            let c = (distinct_states(&opt.stdout), distinct_states(&sym_only.stdout), distinct_states(&proj_only.stdout));
            assert!(c.0 < c.1 && c.0 < c.2, "{label} {tier}: composed {} must beat sym-only {} and proj-only {}", c.0, c.1, c.2);
            if let Some(prev) = counts {
                assert_eq!(prev, c, "{label} {tier}: tier counts must match");
            }
            counts = Some(c);
        }
        assert!(read_generated_lean(&proof_dir).contains("namespace TlxOptimization.GeneratedMessageCountSymmetry"), "{label}");
        counts.unwrap()
    };

    let mut expected_single = None;
    for &(label, recv_line) in single_cases {
        let c = run_case(label, recv_line);
        if let Some(exp) = expected_single {
            assert_eq!(c, exp, "{label} must match baseline filtered-receive counts");
        }
        expected_single = Some(c);
    }
    let _ = run_case(subset_case.0, subset_case.1);
}
