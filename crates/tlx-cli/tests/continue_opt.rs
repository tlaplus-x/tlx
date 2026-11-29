//! `-continue` option tests: BFS (`-interp` and `-compile`, 1 and N workers),
//! compiled-tier layout-miss rollback with unarchived targets, `-view` /
//! `-difftrace` composition, checkpoint/recovery, `TLX_VALUE_STORE` GC,
//! liveness/POSTCONDITION interaction, and `-simulate` / `-generate`.

use std::time::Duration;

use tlx_testkit::cli::TIERS;

fn run_tlx(dir: &std::path::Path, args: &[&str], env: &[(&str, &str)]) -> tlx_testkit::cli::Run {
    let mut cmd = tlx_testkit::tlx_default!();
    cmd.args(args).dir(dir).envs(env.iter().copied());
    cmd.timeout(Duration::from_secs(90)).run()
}

fn write_spec(dir: &std::path::Path, name: &str, tla: &str, cfg: &str) {
    std::fs::write(dir.join(format!("{name}.tla")), tla).unwrap();
    std::fs::write(dir.join(format!("{name}.cfg")), cfg).unwrap();
}

#[test]
fn bfs_init_and_transition_invariants_and_action_properties() {
    let tla = r#"---- MODULE ContBfs ----
EXTENDS Naturals
VARIABLE x

\* Duplicate initial state x = 0, plus out-of-constraint initial state x = 10.
Init == x \in {0, 0, 10}
Next ==
    \/ (x = 0 /\ x' = 1)
    \/ (x = 1 /\ x' = 2)
    \/ (x = 1 /\ x' = 10)   \* out-of-constraint successor violating InvA & InvB
    \/ (x = 2 /\ x' = 10)   \* second generation of out-of-constraint successor x = 10
    \/ (x = 2 /\ x' = 0)    \* transition back to seen state 0 violating AProp

Constr == x < 10
InvA == x \notin {0, 2, 10}
InvB == x \notin {0, 2, 10}
AProp == [][~(x = 2 /\ x' = 0) /\ ~(x = 1 /\ x' = 2)]_x
====
"#;
    let cfg = "\
INIT Init
NEXT Next
CONSTRAINT Constr
INVARIANT InvA
INVARIANT InvB
PROPERTY AProp
CHECK_DEADLOCK FALSE
";
    let dir = tlx_testkit::TempDir::new("cont-bfs");
    write_spec(&dir, "ContBfs", tla, cfg);

    for (name, tier_args, tier_env) in TIERS.iter().copied() {
        for workers in ["1", "4"] {
            let mut args = vec!["check", "ContBfs.tla", "-tlc", "-continue", "-workers", workers];
            args.extend_from_slice(tier_args);
            let mut env: Vec<(&str, &str)> = vec![("TLX_PARANOID", "1")];
            env.extend_from_slice(tier_env);
            let out = run_tlx(&dir, &args, &env);
            let text = out.text();
            assert_eq!(out.code, 12, "{name} -workers {workers}:\n{text}");
            assert!(!text.contains("No error has been found."), "{name} -workers {workers}:\n{text}");
            // Initial state x = 0 (once, deduped) and x = 10 (!in_model) each report BOTH InvA and InvB.
            assert_eq!(
                text.matches("Error: Invariant InvA is violated by the initial state:").count(),
                2,
                "{name} -workers {workers}:\n{text}"
            );
            assert_eq!(
                text.matches("Error: Invariant InvB is violated by the initial state:").count(),
                2,
                "{name} -workers {workers}:\n{text}"
            );
            // Transition states: x = 2 (in_model) + x = 10 from x = 1 + x = 10 from x = 2 => 3 InvA violations,
            // and 0 transition InvB violations (transitions stop at first violated invariant).
            assert_eq!(text.matches("Error: Invariant InvA is violated.").count(), 3, "{name} -workers {workers}:\n{text}");
            assert_eq!(text.matches("Error: Invariant InvB is violated.").count(), 0, "{name} -workers {workers}:\n{text}");
            // Action properties: (1 -> 2) and (2 -> 0, back to seen state) => 2 AProp violations.
            assert_eq!(text.matches("Error: Action property AProp is violated.").count(), 2, "{name} -workers {workers}:\n{text}");
            // Complete graph stats + depth + outdegree are printed.
            assert!(text.contains("3 distinct states found, 0 states left on queue."), "{name} -workers {workers}:\n{text}");
            assert!(text.contains("The depth of the complete state graph search is 3."), "{name} -workers {workers}:\n{text}");
            assert!(text.contains("The average outdegree of the complete state graph is"), "{name} -workers {workers}:\n{text}");
        }
    }
}

#[test]
fn bfs_deadlock_eval_error_and_init_property_still_stop() {
    // 1. Deadlock after continued invariant violation still stops (exit 11).
    let dir1 = tlx_testkit::TempDir::new("cont-deadlock");
    write_spec(
        &dir1,
        "ContDeadlock",
        r#"---- MODULE ContDeadlock ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x < 2 /\ x' = x + 1
Inv == x /= 1
====
"#,
        "INIT Init\nNEXT Next\nINVARIANT Inv\n",
    );
    for (name, tier_args, tier_env) in TIERS.iter().copied() {
        let mut args = vec!["check", "ContDeadlock.tla", "-tlc", "-continue"];
        args.extend_from_slice(tier_args);
        let out = run_tlx(&dir1, &args, tier_env);
        let text = out.text();
        assert_eq!(out.code, 11, "{name}:\n{text}");
        assert!(text.contains("Error: Invariant Inv is violated."), "{name}:\n{text}");
        assert!(text.contains("Error: Deadlock reached."), "{name}:\n{text}");
    }

    // 2. Evaluation error after continued invariant violation still stops (exit 75).
    let dir2 = tlx_testkit::TempDir::new("cont-eval");
    write_spec(
        &dir2,
        "ContEval",
        r#"---- MODULE ContEval ----
EXTENDS Integers
VARIABLE x
Init == x = 0
Next ==
    \/ (x = 0 /\ x' = 1)
    \/ (x = 1 /\ x' = (1 \div 0))
    \/ (x = 2 /\ x' = 2)
Inv == x /= 1
====
"#,
        "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n",
    );
    for (name, tier_args, tier_env) in TIERS.iter().copied() {
        let mut args = vec!["check", "ContEval.tla", "-tlc", "-continue"];
        args.extend_from_slice(tier_args);
        let out = run_tlx(&dir2, &args, tier_env);
        let text = out.text();
        assert_eq!(out.code, 255, "{name}:\n{text}");
        assert!(text.contains("Error: Invariant Inv is violated."), "{name}:\n{text}");
        assert!(text.contains("The second argument of \\div is 0"), "{name}:\n{text}");
    }

    // 3. Initial-state PROPERTY violation still stops immediately (exit 13).
    let dir3 = tlx_testkit::TempDir::new("cont-initprop");
    write_spec(
        &dir3,
        "ContInitProp",
        r#"---- MODULE ContInitProp ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x < 2 /\ x' = x + 1
Inv == x /= 0
InitProp == x = 1
====
"#,
        "INIT Init\nNEXT Next\nINVARIANT Inv\nPROPERTY InitProp\nCHECK_DEADLOCK FALSE\n",
    );
    for (name, tier_args, tier_env) in TIERS.iter().copied() {
        let mut args = vec!["check", "ContInitProp.tla", "-tlc", "-continue"];
        args.extend_from_slice(tier_args);
        let out = run_tlx(&dir3, &args, tier_env);
        let text = out.text();
        assert_eq!(out.code, 13, "{name}:\n{text}");
        assert!(text.contains("Error: Invariant Inv is violated by the initial state:"), "{name}:\n{text}");
        assert!(text.contains("Error: Property InitProp is violated by the initial state:"), "{name}:\n{text}");
    }
}

#[test]
fn bfs_liveness_and_postcondition_run_after_continued_violations() {
    let dir = tlx_testkit::TempDir::new("cont-live-post");
    write_spec(
        &dir,
        "ContLive",
        r#"---- MODULE ContLive ----
EXTENDS Naturals, TLC
VARIABLE x
Init == x = 0
Next == x' = (x + 1) % 3
Spec == Init /\ [][Next]_x /\ WF_x(Next)
Inv == x /= 1
LiveFail == <>(x = 5)
PostFalse == TLCGet("stats").distinct = 99
====
"#,
        "SPECIFICATION Spec\nINVARIANT Inv\nPROPERTY LiveFail\nCHECK_DEADLOCK FALSE\n",
    );
    for (name, tier_args, tier_env) in TIERS.iter().copied() {
        let mut args = vec!["check", "ContLive.tla", "-tlc", "-continue"];
        args.extend_from_slice(tier_args);
        let out = run_tlx(&dir, &args, tier_env);
        let text = out.text();
        assert_eq!(out.code, 13, "{name}:\n{text}");
        assert!(text.contains("Error: Invariant Inv is violated."), "{name}:\n{text}");
        assert!(text.contains("Error: Temporal property LiveFail was violated."), "{name}:\n{text}");
    }

    std::fs::write(dir.join("ContPost.cfg"), "INIT Init\nNEXT Next\nINVARIANT Inv\nPOSTCONDITION PostFalse\nCHECK_DEADLOCK FALSE\n")
        .unwrap();
    for (name, tier_args, tier_env) in TIERS.iter().copied() {
        let mut args = vec!["check", "ContLive.tla", "-config", "ContPost.cfg", "-tlc", "-continue"];
        args.extend_from_slice(tier_args);
        let out = run_tlx(&dir, &args, tier_env);
        let text = out.text();
        assert_eq!(out.code, 10, "{name}:\n{text}");
        assert!(text.contains("Error: Invariant Inv is violated."), "{name}:\n{text}");
        assert!(text.contains("Postcondition PostFalse"), "{name}:\n{text}");
    }
}

#[test]
fn compile_layout_miss_rollback_preserves_unarchived_and_deduplicates_rolled_back() {
    // TLX_PRERUN=1 sees only x=0, y=0 (int). At depth 3, y widens to a string,
    // forcing a layout miss and rollback to level 3 while:
    // - level 1->2 recorded an archived invariant violation (x=1),
    // - level 1->2 recorded an unarchived out-of-constraint violation (x=10),
    // - level 2->1 recorded an unarchived action property violation targeting seen x=0,
    // - level 3 records an invariant violation (x=3) BEFORE the state that misses (x=4).
    let tla = r#"---- MODULE ContWidening ----
EXTENDS Naturals
VARIABLE x, y

Init == x = 0 /\ y = 0
Next ==
    \/ (x = 0 /\ x' = 1 /\ y' = 0)
    \/ (x = 0 /\ x' = 10 /\ y' = 0)
    \/ (x = 1 /\ x' = 0 /\ y' = 0)
    \/ (x = 1 /\ x' = 2 /\ y' = 0)
    \/ (x = 2 /\ x' = 3 /\ y' = 0)
    \/ (x = 2 /\ x' = 4 /\ y' = "wide")
    \/ (x = 4 /\ x' = 5 /\ y' = "wide")

Constr == x < 10
Inv == x \notin {1, 3, 5, 10}
AProp == [][~(x = 1 /\ x' = 0)]_<<x, y>>
====
"#;
    let cfg = "\
INIT Init
NEXT Next
CONSTRAINT Constr
INVARIANT Inv
PROPERTY AProp
CHECK_DEADLOCK FALSE
";
    let dir = tlx_testkit::TempDir::new("cont-widen");
    write_spec(&dir, "ContWidening", tla, cfg);

    let interp = run_tlx(&dir, &["check", "ContWidening.tla", "-tlc", "-continue", "-interp"], &[]);
    assert_eq!(interp.code, 12, "interp:\n{}", interp.text());

    for workers in ["1", "4"] {
        let comp = run_tlx(
            &dir,
            &["check", "ContWidening.tla", "-tlc", "-continue", "-compile", "-workers", workers],
            &[("TLX_PRERUN", "1"), ("TLX_PARANOID", "1")],
        );
        let text = comp.text();
        assert_eq!(comp.code, 12, "-compile -workers {workers}:\n{text}");
        // Exact same violation counts as interpreter (no lost unarchived trace, no duplicate rolled-back violation).
        assert_eq!(text.matches("Error: Invariant Inv is violated.").count(), 4, "-workers {workers}:\n{text}");
        assert_eq!(text.matches("Error: Action property AProp is violated.").count(), 1, "-workers {workers}:\n{text}");
        // Every violation has a reconstructed behavior (5 behaviors total).
        assert_eq!(text.matches("Error: The behavior up to this point is:").count(), 5, "-workers {workers}:\n{text}");
        assert!(text.contains("/\\ x = 10"), "unarchived out-of-constraint state trace intact:\n{text}");
        assert!(text.contains("/\\ x = 5\n/\\ y = \"wide\""), "post-widening trace intact:\n{text}");
        assert!(text.contains("6 distinct states found, 0 states left on queue."), "-workers {workers}:\n{text}");
    }
}

#[test]
fn continue_composes_with_view_and_difftrace() {
    let tla = r#"---- MODULE ContView ----
EXTENDS Naturals
VARIABLE x, y, hidden

Init == x = 0 /\ y = 0 /\ hidden = 0
Next ==
    \/ (x = 0 /\ x' = 1 /\ y' = 0 /\ hidden' = 1)
    \/ (x = 1 /\ x' = 2 /\ y' = 1 /\ hidden' = 2)

View == <<x, y>>
InvA == x /= 0
InvB == x /= 0
InvStep == x /= 2
====
"#;
    let cfg = "\
INIT Init
NEXT Next
VIEW View
INVARIANT InvA
INVARIANT InvB
INVARIANT InvStep
CHECK_DEADLOCK FALSE
";
    let dir = tlx_testkit::TempDir::new("cont-view");
    write_spec(&dir, "ContView", tla, cfg);

    for (name, tier_args, tier_env) in TIERS.iter().copied() {
        for workers in ["1", "4"] {
            let mut args = vec!["check", "ContView.tla", "-tlc", "-continue", "-view", "-difftrace", "-workers", workers];
            args.extend_from_slice(tier_args);
            let out = run_tlx(&dir, &args, tier_env);
            let text = out.text();
            assert_eq!(out.code, 12, "{name} -workers {workers}:\n{text}");
            assert!(text.contains("Error: Invariant InvA is violated by the initial state:"), "{name}:\n{text}");
            assert!(text.contains("Error: Invariant InvB is violated by the initial state:"), "{name}:\n{text}");
            assert!(text.contains("Error: Invariant InvStep is violated."), "{name}:\n{text}");
            // `-view` omits `hidden` from all rendered states.
            assert!(!text.contains("hidden ="), "{name}:\n{text}");
            // `-difftrace` omits unchanged `y = 0` on State 2 of the InvStep trace.
            let step_section = text.split("Error: Invariant InvStep is violated.").nth(1).unwrap();
            let state2 = step_section.split("State 2:").nth(1).unwrap().split("State 3:").next().unwrap();
            assert!(state2.contains("x = 1") && !state2.contains("y = 0"), "{name}:\n{step_section}");
        }
    }
}

#[test]
fn continue_checkpoint_and_recover_preserve_violations_and_check_identity() {
    let tla = r#"---- MODULE ContCkpt ----
EXTENDS Naturals
VARIABLE x

Init == x = 0
Next ==
    \/ (x < 5 /\ x' = x + 1)
    \/ (x = 1 /\ x' = 99)

Constr == x < 99
Inv == x \notin {1, 4, 99}
====
"#;
    let cfg = "\
INIT Init
NEXT Next
CONSTRAINT Constr
INVARIANT Inv
CHECK_DEADLOCK FALSE
";
    let dir = tlx_testkit::TempDir::new("cont-ckpt");
    write_spec(&dir, "ContCkpt", tla, cfg);

    for (name, tier_args, tier_env) in TIERS.iter().copied() {
        let meta = dir.join(format!("meta-{name}"));
        let meta_s = meta.to_str().unwrap();

        // Take a checkpoint mid-run (after x=1 and x=99 violations) and abort.
        let mut args1 = vec!["check", "ContCkpt.tla", "-tlc", "-continue", "-metadir", meta_s, "-checkpoint", "1"];
        args1.extend_from_slice(tier_args);
        let mut env1 = vec![("TLX_CHECKPOINT_STATES", "2"), ("TLX_CHECKPOINT_ABORT", "1")];
        env1.extend_from_slice(tier_env);
        let out1 = run_tlx(&dir, &args1, &env1);
        assert_ne!(out1.code, 0, "{name}: expected abort after checkpoint:\n{}", out1.text());

        // Identity mismatch: recovering without `-continue` must fail cleanly.
        let mut args_bad = vec!["check", "ContCkpt.tla", "-tlc", "-recover", meta_s];
        args_bad.extend_from_slice(tier_args);
        let out_bad = run_tlx(&dir, &args_bad, tier_env);
        assert_eq!(out_bad.code, 255, "{name}:\n{}", out_bad.text());
        assert!(out_bad.text().contains("-continue was on"), "{name}:\n{}", out_bad.text());

        // Recover with `-continue` (and different worker count) and complete.
        let mut args2 = vec!["check", "ContCkpt.tla", "-tlc", "-continue", "-recover", meta_s, "-workers", "2"];
        args2.extend_from_slice(tier_args);
        let out2 = run_tlx(&dir, &args2, tier_env);
        let text = out2.text();
        assert_eq!(out2.code, 12, "{name}:\n{text}");
        assert_eq!(text.matches("Error: Invariant Inv is violated.").count(), 3, "{name}:\n{text}");
        assert_eq!(text.matches("Error: The behavior up to this point is:").count(), 3, "{name}:\n{text}");
        assert!(text.contains("x = 1"), "{name}:\n{text}");
        assert!(text.contains("x = 99"), "{name}:\n{text}");
        assert!(text.contains("x = 4"), "{name}:\n{text}");
        assert!(text.contains("6 distinct states found, 0 states left on queue."), "{name}:\n{text}");
    }
}

#[test]
fn continue_value_store_gc_preserves_traces_across_liveness_and_dump() {
    let tla = r#"---- MODULE ContStore ----
EXTENDS Naturals, Sequences
VARIABLE x, s

Init == x = 0 /\ s = <<1, 2>>
Next == x < 3 /\ x' = x + 1 /\ s' = Append(s, x + 3)
Spec == Init /\ [][Next]_<<x, s>> /\ WF_<<x, s>>(Next)
Inv == x \notin {1, 2}
LiveOk == <>(x = 3)
====
"#;
    let cfg = "\
SPECIFICATION Spec
INVARIANT Inv
PROPERTY LiveOk
CHECK_DEADLOCK FALSE
";
    let dir = tlx_testkit::TempDir::new("cont-store");
    write_spec(&dir, "ContStore", tla, cfg);
    let dump_path = dir.join("states");
    let out = run_tlx(
        &dir,
        &["check", "ContStore.tla", "-tlc", "-continue", "-compile", "-maxmem", "4M", "-dump", dump_path.to_str().unwrap()],
        &[("TLX_VALUE_STORE", "all")],
    );
    let text = out.text();
    assert_eq!(out.code, 12, "{text}");
    assert_eq!(text.matches("Error: Invariant Inv is violated.").count(), 2, "{text}");
    assert!(text.contains("s = <<1, 2, 3>>"), "{text}");
    assert!(text.contains("s = <<1, 2, 3, 4>>"), "{text}");
    assert!(dir.join("states.dump").exists(), "dump file written");
}

#[test]
fn continue_value_store_gc_across_layout_miss_resume_and_liveness() {
    // Regression: `finish::finalize` -> `live_graph_of` -> `record_archived_gc`
    // must keep handles inside `continued` traces rooted when `pre` is non-empty
    // after a layout-miss resume under `TLX_VALUE_STORE`.
    // `s` holds mixed-type elements so `TLX_VALUE_STORE=1` gives it a `Ref` slot
    // (activating value-store GC), while `y` starts as an inline int and widens
    // to a string at depth 3 to force a layout-miss resume (`!pre.is_empty()`).
    let tla = r#"---- MODULE ContStoreResumeLive ----
EXTENDS Naturals, Sequences
VARIABLE x, y, s

Init == x = 0 /\ y = 0 /\ s = <<1, "a">>
Next ==
    \/ (x = 0 /\ x' = 1 /\ y' = 0 /\ s' = Append(s, 2))
    \/ (x = 1 /\ x' = 2 /\ y' = "wide" /\ s' = Append(s, 3))
    \/ (x = 2 /\ x' = 3 /\ y' = "wide" /\ s' = Append(s, 4))
    \/ (x = 3 /\ x' = 3 /\ y' = "wide" /\ s' = s)

Spec == Init /\ [][Next]_<<x, y, s>> /\ WF_<<x, y, s>>(Next)
Inv == x /= 3
LiveOk == <>(x = 3)
====
"#;
    let cfg = "\
SPECIFICATION Spec
INVARIANT Inv
PROPERTY LiveOk
CHECK_DEADLOCK FALSE
";
    let dir = tlx_testkit::TempDir::new("cont-store-resume-live");
    write_spec(&dir, "ContStoreResumeLive", tla, cfg);
    let out = run_tlx(
        &dir,
        &["check", "ContStoreResumeLive.tla", "-tlc", "-continue", "-compile", "-maxmem", "4M", "-stats"],
        &[("TLX_PRERUN", "1"), ("TLX_VALUE_STORE", "1")],
    );
    let text = out.text();
    assert_eq!(out.code, 12, "{text}");
    assert!(text.contains("resuming the search at depth"), "expected layout-miss resume:\n{text}");
    assert!(text.contains("liveness: edges of the levels before the resume point"), "expected record_archived:\n{text}");
    assert_eq!(text.matches("Error: Invariant Inv is violated.").count(), 1, "{text}");
    assert!(text.contains("y = \"wide\""), "{text}");
    assert!(text.contains("s = <<1, \"a\", 2, 3, 4>>"), "{text}");
}

#[test]
fn continue_value_store_gc_with_early_firing_liveness() {
    // Regression: `live::find_error` -> `Fired::result` sweeps dead handles on
    // `m`, so `found.report.continued` must be captured before lasso replay.
    // `EarlyFail == [](x = 1 => [](x /= 2))` is fairness-free with a PEM-free
    // accepting sink (`reports_early == true`), triggering `live::find_error`
    // and `Fired::result` after `Inv` was already recorded as continued.
    let tla = r#"---- MODULE ContStoreEarlyLive ----
EXTENDS Naturals, Sequences
VARIABLE x, s

Init == x = 0 /\ s = <<1>>
Next ==
    \/ (x = 0 /\ x' = 1 /\ s' = Append(s, 2))
    \/ (x = 1 /\ x' = 2 /\ s' = Append(s, 3))
    \/ (x = 2 /\ x' = 3 /\ s' = Append(s, 4))
    \/ (x = 3 /\ x' = 3 /\ s' = s)

Inv == x /= 1
EarlyFail == [](x = 1 => [](x /= 2))
====
"#;
    let cfg = "\
INIT Init
NEXT Next
INVARIANT Inv
PROPERTY EarlyFail
CHECK_DEADLOCK FALSE
";
    let dir = tlx_testkit::TempDir::new("cont-store-early-live");
    write_spec(&dir, "ContStoreEarlyLive", tla, cfg);
    let out = run_tlx(
        &dir,
        &["check", "ContStoreEarlyLive.tla", "-tlc", "-continue", "-compile", "-maxmem", "4M", "-stats"],
        &[("TLX_VALUE_STORE", "all")],
    );
    let text = out.text();
    assert_eq!(out.code, 12, "{text}");
    assert!(text.contains("liveness: search again"), "expected live::find_error path:\n{text}");
    assert_eq!(text.matches("Error: Invariant Inv is violated.").count(), 1, "{text}");
    assert!(text.contains("s = <<1, 2>>"), "{text}");
    assert!(text.contains("Error: Temporal property EarlyFail was violated."), "{text}");
}

#[test]
fn simulate_continue_and_non_continuable_errors() {
    // 1. Simulation with invariant violations + forced layout widening restart (-compile TLX_PRERUN=1).
    let dir = tlx_testkit::TempDir::new("cont-sim");
    write_spec(
        &dir,
        "ContSim",
        r#"---- MODULE ContSim ----
EXTENDS Naturals
VARIABLE x, y
Init == x = 0 /\ y = 0
Next ==
    \/ (x = 0 /\ x' = 1 /\ y' = 0)
    \/ (x = 1 /\ x' = 2 /\ y' = "wide")
    \/ (x = 2 /\ x' = 2 /\ y' = "wide")
Inv == x /= 2
====
"#,
        "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n",
    );
    for (name, tier_args, tier_env) in TIERS.iter().copied() {
        let mut args = vec!["check", "ContSim.tla", "-tlc", "-continue", "-simulate", "num=4", "-depth", "5", "-seed", "7"];
        args.extend_from_slice(tier_args);
        let mut env = vec![("TLX_PRERUN", "1")];
        env.extend_from_slice(tier_env);
        let out = run_tlx(&dir, &args, &env);
        let text = out.text();
        assert_eq!(out.code, 12, "{name}:\n{text}");
        // All 4 behaviors hit Inv; compiled layout-miss restart must not duplicate earlier behaviors.
        assert_eq!(text.matches("Error: Invariant Inv is violated.").count(), 4, "{name}:\n{text}");
        assert!(text.contains("4 traces generated"), "{name}:\n{text}");
    }

    // 2. Simulation with deadlock under -continue keeps running all behaviors.
    let dir_dl = tlx_testkit::TempDir::new("cont-sim-dl");
    write_spec(
        &dir_dl,
        "ContSimDl",
        r#"---- MODULE ContSimDl ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x = 0 /\ x' = 1
====
"#,
        "INIT Init\nNEXT Next\n",
    );
    let out_dl = run_tlx(&dir_dl, &["check", "ContSimDl.tla", "-tlc", "-continue", "-simulate", "num=3", "-depth", "5", "-seed", "1"], &[]);
    assert_eq!(out_dl.code, 11, "{}", out_dl.text());
    assert_eq!(out_dl.text().matches("Error: Deadlock reached.").count(), 3, "{}", out_dl.text());

    // 3. Simulation initial-state invariant violation ALWAYS stops immediately.
    let dir_init = tlx_testkit::TempDir::new("cont-sim-init");
    write_spec(
        &dir_init,
        "ContSimInit",
        r#"---- MODULE ContSimInit ----
EXTENDS Naturals
VARIABLE x
Init == x \in {0, 1}
Next == x' = x
Inv == x = 99
====
"#,
        "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n",
    );
    let out_init =
        run_tlx(&dir_init, &["check", "ContSimInit.tla", "-tlc", "-continue", "-simulate", "num=3", "-depth", "5", "-seed", "1"], &[]);
    assert_eq!(out_init.code, 12, "{}", out_init.text());
    assert_eq!(out_init.text().matches("Error: Invariant Inv is violated by the initial state:").count(), 1, "{}", out_init.text());

    // 4. Simulation evaluation error ALWAYS stops immediately.
    let dir_err = tlx_testkit::TempDir::new("cont-sim-err");
    write_spec(
        &dir_err,
        "ContSimErr",
        r#"---- MODULE ContSimErr ----
EXTENDS Integers
VARIABLE x
Init == x = 0
Next == x' = (1 \div 0)
====
"#,
        "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n",
    );
    let out_err =
        run_tlx(&dir_err, &["check", "ContSimErr.tla", "-tlc", "-continue", "-simulate", "num=3", "-depth", "5", "-seed", "1"], &[]);
    assert_eq!(out_err.code, 255, "{}", out_err.text());
    assert_eq!(out_err.text().matches("The second argument of \\div is 0").count(), 1, "{}", out_err.text());
}

#[test]
fn continue_disables_autosym_and_rejects_optimize() {
    let tla = r#"---- MODULE ContSym ----
CONSTANT Nodes
VARIABLE s
Init == s = {}
Next == \E n \in Nodes : s' = s \cup {n}
Inv == s = {}
====
"#;
    let cfg = "CONSTANT Nodes = {n1, n2, n3}\nINIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";
    let dir = tlx_testkit::TempDir::new("cont-sym");
    write_spec(&dir, "ContSym", tla, cfg);

    let out_opt = run_tlx(&dir, &["check", "ContSym.tla", "-continue", "-optimize"], &[]);
    assert_eq!(out_opt.code, 2, "{}", out_opt.text());
    assert!(out_opt.text().contains("-optimize"), "{}", out_opt.text());

    let out_def = run_tlx(&dir, &["check", "ContSym.tla", "-continue"], &[]);
    let text = out_def.text();
    assert_eq!(out_def.code, 12, "{text}");
    assert!(text.contains("Optimizations: none applicable."), "{text}");
    // Full unreduced cube of 2^3 = 8 states, 7 non-empty states violate Inv.
    assert!(text.contains("8 distinct states found, 0 states left on queue."), "{text}");
    assert_eq!(text.matches("Error: Invariant Inv is violated.").count(), 7, "{text}");
}
