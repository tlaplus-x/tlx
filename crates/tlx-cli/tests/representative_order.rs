//! Multi-worker `Order` candidate-buffering elision for Lean-certified
//! equivariant reductions and retention for uncertified `SYMMETRY`/`VIEW`,
//! `-tlc`, and `-coverage`.

use std::time::Duration;

const CAND_STATS_KEY: &str = "representative candidates (VIEW/SYMMETRY, peak)";

fn run_spec(name: &str, tla: &str, cfg: &str, args: &[&str], env: &[(&str, &str)]) -> tlx_testkit::cli::Run {
    let dir = tlx_testkit::TempDir::with_spec(name, tla, cfg);
    tlx_testkit::tlx_default!()
        .args(["check", &format!("{name}.tla")])
        .args(args)
        .env("TLX_PROOF_DIR", dir.join("proofs"))
        .envs(env.iter().copied())
        .dir(&dir)
        .timeout(Duration::from_secs(60))
        .run()
}

fn distinct_line(stdout: &str) -> &str {
    stdout.lines().find(|l| l.contains("distinct states found")).unwrap_or_else(|| panic!("missing distinct states line in:\n{stdout}"))
}

fn depth_line(stdout: &str) -> &str {
    stdout
        .lines()
        .find(|l| l.starts_with("The depth of the complete state graph search is "))
        .unwrap_or_else(|| panic!("missing depth line in:\n{stdout}"))
}

fn trace_state_count(stdout: &str) -> usize {
    stdout.lines().filter(|l| l.starts_with("State ")).count()
}

const AUTOSYM_SPEC: &str = r#"---- MODULE AutoSym ----
EXTENDS TLC, Naturals, FiniteSets
CONSTANT Proc
VARIABLE pc
Init == pc = [p \in Proc |-> 0]
Next == \E p \in Proc : pc[p] < 3 /\ pc' = [pc EXCEPT ![p] = @ + 1]
Inv == \A p \in Proc : pc[p] <= 3
Bad == Cardinality({p \in Proc : pc[p] = 2}) < 2
====
"#;

#[test]
fn certified_autosym_skips_order_preserves_counts_replay_and_coverage() {
    let ok_cfg = "CONSTANT Proc = {p1, p2, p3, p4}\nINIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";
    let bad_cfg = "CONSTANT Proc = {p1, p2, p3, p4}\nINIT Init\nNEXT Next\nINVARIANT Bad\nCHECK_DEADLOCK FALSE\n";

    for (tier, env) in [("-interp", &[][..]), ("-compile", &[("TLX_PARANOID", "1")][..])] {
        let one = run_spec("AutoSym", AUTOSYM_SPEC, ok_cfg, &[tier, "-workers", "1", "-stats"], env);
        assert_eq!(one.code, 0, "{tier} 1w: {}", one.text());
        assert!(one.stdout.contains("certificate generated"), "{tier} 1w: {}", one.text());

        let four = run_spec("AutoSym", AUTOSYM_SPEC, ok_cfg, &[tier, "-workers", "4", "-stats"], env);
        assert_eq!(four.code, 0, "{tier} 4w: {}", four.text());
        assert_eq!(distinct_line(&four.stdout), distinct_line(&one.stdout), "{tier} distinct mismatch");
        assert_eq!(depth_line(&four.stdout), depth_line(&one.stdout), "{tier} depth mismatch");
        assert!(
            !four.text().contains(CAND_STATS_KEY),
            "{tier} 4w certified autosym must bypass Order (0 B Component::Candidates):\n{}",
            four.text()
        );

        // Counterexample replay (`replay_classes`) still lifts a genuine concrete trace.
        let one_bad = run_spec("AutoSym", AUTOSYM_SPEC, bad_cfg, &[tier, "-workers", "1"], env);
        let four_bad = run_spec("AutoSym", AUTOSYM_SPEC, bad_cfg, &[tier, "-workers", "4", "-stats"], env);
        assert_eq!(one_bad.code, 12, "{tier} 1w bad: {}", one_bad.text());
        assert_eq!(four_bad.code, 12, "{tier} 4w bad: {}", four_bad.text());
        assert!(four_bad.stdout.contains("Error: Invariant Bad is violated."), "{}", four_bad.text());
        assert!(!four_bad.text().contains(CAND_STATS_KEY), "{}", four_bad.text());
        assert_eq!(trace_state_count(&four_bad.stdout), trace_state_count(&one_bad.stdout), "{tier} trace len");
        assert!(trace_state_count(&four_bad.stdout) > 1, "expected concrete trace:\n{}", four_bad.text());

        // `-coverage` still retains Order on multi-worker runs.
        let cov = run_spec("AutoSym", AUTOSYM_SPEC, ok_cfg, &[tier, "-workers", "4", "-coverage", "1", "-stats"], env);
        assert_eq!(cov.code, 0, "{tier} 4w coverage: {}", cov.text());
        assert!(cov.text().contains(CAND_STATS_KEY), "{tier} 4w -coverage must retain Order:\n{}", cov.text());
    }
}

const AUGMENT_SPEC: &str = r#"---- MODULE Augment ----
EXTENDS TLC, Naturals
CONSTANTS TxId, Key
VARIABLES tx, val
Init == tx = [t \in TxId |-> 0] /\ val = [k \in Key |-> 0]
Next == \/ \E t \in TxId : tx[t] < 2 /\ tx' = [tx EXCEPT ![t] = @ + 1] /\ UNCHANGED val
        \/ \E k \in Key : val[k] < 2 /\ val' = [val EXCEPT ![k] = @ + 1] /\ UNCHANGED tx
Inv == (\A t \in TxId : tx[t] <= 2) /\ (\A k \in Key : val[k] <= 2)
Sym == Permutations(TxId)
====
"#;

#[test]
fn certified_augmented_symmetry_skips_order_while_tlc_retains_it() {
    let cfg =
        "CONSTANTS\n  TxId = {t1, t2}\n  Key = {k1, k2, k3}\nSYMMETRY Sym\nINIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";

    for (tier, env) in [("-interp", &[][..]), ("-compile", &[("TLX_PARANOID", "1")][..])] {
        let one = run_spec("Augment", AUGMENT_SPEC, cfg, &[tier, "-workers", "1", "-stats"], env);
        let four = run_spec("Augment", AUGMENT_SPEC, cfg, &[tier, "-workers", "4", "-stats"], env);
        assert_eq!(one.code, 0, "{tier} 1w: {}", one.text());
        assert_eq!(four.code, 0, "{tier} 4w: {}", four.text());
        assert!(four.stdout.contains("certificate generated"), "{tier} 4w: {}", four.text());
        assert_eq!(distinct_line(&four.stdout), distinct_line(&one.stdout));
        assert_eq!(depth_line(&four.stdout), depth_line(&one.stdout));
        assert!(!four.text().contains(CAND_STATS_KEY), "{tier} 4w certified superset symmetry must bypass Order:\n{}", four.text());

        let tlc = run_spec("Augment", AUGMENT_SPEC, cfg, &[tier, "-tlc", "-workers", "4", "-stats"], env);
        assert_eq!(tlc.code, 0, "{tier} 4w -tlc: {}", tlc.text());
        assert!(tlc.text().contains(CAND_STATS_KEY), "{tier} 4w -tlc must retain Order:\n{}", tlc.text());
    }
}

const OPTIMIZE_SPEC: &str = r#"---- MODULE OptProj ----
EXTENDS Naturals
VARIABLES x, dead
Init == x = 0 /\ dead = 0
Next == \/ (x < 6 /\ x' = x + 1 /\ dead' = 1)
        \/ (x < 6 /\ x' = x + 1 /\ dead' = 2)
Inv == x <= 6
Bad == x < 5
====
"#;

#[test]
fn certified_optimize_projection_skips_order_and_replays_counterexamples() {
    let ok_cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";
    let bad_cfg = "INIT Init\nNEXT Next\nINVARIANT Bad\nCHECK_DEADLOCK FALSE\n";

    for (tier, env) in [("-interp", &[][..]), ("-compile", &[("TLX_PARANOID", "1")][..])] {
        let one = run_spec("OptProj", OPTIMIZE_SPEC, ok_cfg, &[tier, "-optimize", "-workers", "1", "-stats"], env);
        let four = run_spec("OptProj", OPTIMIZE_SPEC, ok_cfg, &[tier, "-optimize", "-workers", "4", "-stats"], env);
        assert_eq!(one.code, 0, "{tier} 1w: {}", one.text());
        assert_eq!(four.code, 0, "{tier} 4w: {}", four.text());
        assert!(four.stdout.contains("unobserved-state-projection"), "{tier} 4w: {}", four.text());
        assert_eq!(distinct_line(&four.stdout), distinct_line(&one.stdout));
        assert_eq!(depth_line(&four.stdout), depth_line(&one.stdout));
        assert!(!four.text().contains(CAND_STATS_KEY), "{tier} 4w certified -optimize projection must bypass Order:\n{}", four.text());

        let bad = run_spec("OptProj", OPTIMIZE_SPEC, bad_cfg, &[tier, "-optimize", "-workers", "4", "-stats"], env);
        assert_eq!(bad.code, 12, "{tier} 4w bad: {}", bad.text());
        assert!(bad.stdout.contains("Error: Invariant Bad is violated."), "{}", bad.text());
        assert!(!bad.text().contains(CAND_STATS_KEY), "{}", bad.text());
        assert_eq!(trace_state_count(&bad.stdout), 6, "expected 6-state trace:\n{}", bad.text());
    }
}

const TUPLE_VIEW_SPEC: &str = r#"---- MODULE TupleView ----
EXTENDS TLC, Naturals
CONSTANT Proc
VARIABLES pc, dead
Init == pc = [p \in Proc |-> 0] /\ dead = 0
Next == \/ (\E p \in Proc : pc[p] < 2 /\ pc' = [pc EXCEPT ![p] = @ + 1] /\ dead' = 0)
        \/ (\E p \in Proc : pc[p] < 2 /\ pc' = [pc EXCEPT ![p] = @ + 1] /\ dead' = 1)
Inv == \A p \in Proc : pc[p] <= 2
BijView == <<pc, dead>>
OmitView == <<pc>>
CompView == IF dead = 0 THEN pc ELSE [p \in Proc |-> 0]
====
"#;

#[test]
fn certified_tuple_views_skip_order_while_computed_view_retains_it() {
    let bij_cfg = "CONSTANT Proc = {p1, p2, p3}\nINIT Init\nNEXT Next\nINVARIANT Inv\nVIEW BijView\nCHECK_DEADLOCK FALSE\n";
    let omit_cfg = "CONSTANT Proc = {p1, p2, p3}\nINIT Init\nNEXT Next\nINVARIANT Inv\nVIEW OmitView\nCHECK_DEADLOCK FALSE\n";
    let comp_cfg = "CONSTANT Proc = {p1, p2, p3}\nINIT Init\nNEXT Next\nINVARIANT Inv\nVIEW CompView\nCHECK_DEADLOCK FALSE\n";

    for (tier, env) in [("-interp", &[][..]), ("-compile", &[("TLX_PARANOID", "1")][..])] {
        for (label, cfg) in [("bijective", bij_cfg), ("omitting", omit_cfg)] {
            let one = run_spec("TupleView", TUPLE_VIEW_SPEC, cfg, &[tier, "-workers", "1", "-stats"], env);
            let four = run_spec("TupleView", TUPLE_VIEW_SPEC, cfg, &[tier, "-workers", "4", "-stats"], env);
            assert_eq!(one.code, 0, "{tier} {label} 1w: {}", one.text());
            assert_eq!(four.code, 0, "{tier} {label} 4w: {}", four.text());
            assert!(four.stdout.contains("certificate generated"), "{tier} {label} 4w: {}", four.text());
            assert_eq!(distinct_line(&four.stdout), distinct_line(&one.stdout));
            assert_eq!(depth_line(&four.stdout), depth_line(&one.stdout));
            assert!(!four.text().contains(CAND_STATS_KEY), "{tier} {label} 4w certified tuple VIEW must bypass Order:\n{}", four.text());
        }

        let comp = run_spec("TupleView", TUPLE_VIEW_SPEC, comp_cfg, &[tier, "-workers", "4", "-stats"], env);
        assert_eq!(comp.code, 0, "{tier} computed 4w: {}", comp.text());
        assert!(comp.text().contains(CAND_STATS_KEY), "{tier} 4w uncertified computed VIEW must retain Order:\n{}", comp.text());
    }
}

const ASYM_SYMMETRY_SPEC: &str = r#"---- MODULE AsymSym ----
EXTENDS TLC, Naturals
CONSTANTS Server, InitServer
VARIABLES active, step
Init == active = InitServer /\ step = 0
Next == /\ step < 3
        /\ step' = step + 1
        /\ active' \in {active \cup {s} : s \in Server}
Inv == step <= 3
Sym == Permutations(Server)
====
"#;

#[test]
fn uncertified_asymmetric_cfg_symmetry_retains_order() {
    let cfg = "CONSTANTS\n  Server = {s1, s2, s3}\n  InitServer = {s1, s2}\nSYMMETRY Sym\nINIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";

    for (tier, env) in [("-interp", &[][..]), ("-compile", &[("TLX_PARANOID", "1")][..])] {
        let one = run_spec("AsymSym", ASYM_SYMMETRY_SPEC, cfg, &[tier, "-workers", "1", "-stats"], env);
        let four = run_spec("AsymSym", ASYM_SYMMETRY_SPEC, cfg, &[tier, "-workers", "4", "-stats"], env);
        assert_eq!(one.code, 0, "{tier} 1w: {}", one.text());
        assert_eq!(four.code, 0, "{tier} 4w: {}", four.text());
        assert_eq!(distinct_line(&four.stdout), distinct_line(&one.stdout));
        assert_eq!(depth_line(&four.stdout), depth_line(&one.stdout));
        assert!(four.text().contains(CAND_STATS_KEY), "{tier} 4w uncertified .cfg SYMMETRY must retain Order:\n{}", four.text());
    }
}
