//! End-to-end CLI tests for fixed-schema record-field erasure across `@@`/`:>`,
//! `EXCEPT`, `Record`, `IF`, `CASE/OTHER`, certified `GeneratedErasedEquivSymmetry`
//! composition, uncertified `.cfg` `SYMMETRY` composition with representative
//! ordering and concrete counterexample replay, and soundness negative controls.

use std::time::Duration;

const REC_SPEC: &str = include_str!("../../../proofs/symmetry/ErasedRecordFields.tla");
const REC_CFG: &str = include_str!("../../../proofs/symmetry/ErasedRecordFields.cfg");
const NESTED_REC_SPEC: &str = include_str!("../../../proofs/symmetry/ErasedNestedRecordFields.tla");
const NESTED_REC_CFG: &str = include_str!("../../../proofs/symmetry/ErasedNestedRecordFields.cfg");
const REC_SYM_SPEC: &str = include_str!("../../../proofs/symmetry/ErasedRecordFieldsSym.tla");
const REC_SYM_CFG: &str = include_str!("../../../proofs/symmetry/ErasedRecordFieldsSym.cfg");

#[test]
fn fixed_schema_record_field_erasure_matches_tlc_and_preserves_deadlock() {
    for (label, spec, cfg, code, expect_opt_states) in [
        ("safe", REC_SPEC.to_owned(), REC_CFG.to_owned(), 0, Some(9)),
        ("failure", REC_SPEC.replace("rec.cnt \\in 0..2", "rec.cnt < 2"), REC_CFG.to_owned(), 12, None),
        ("deadlock", REC_SPEC.replace("\\/ StepBranch", ""), REC_CFG.replace("CHECK_DEADLOCK FALSE", "CHECK_DEADLOCK TRUE"), 11, None),
    ] {
        let dir = tlx_testkit::TempDir::with_spec(&format!("rec-erasure-{label}"), &spec, &cfg);
        let tlc = tlx_testkit::tlx_default!()
            .check("ErasedRecordFields.tla")
            .args(["-tlc", "-interp", "-workers", "1"])
            .dir(&dir)
            .timeout(Duration::from_secs(60))
            .run();
        assert_eq!(tlc.code, code, "{label}/tlc: {}", tlc.text());

        for (tier, args, env) in tlx_testkit::cli::TIERS {
            let run = tlx_testkit::tlx_default!()
                .check("ErasedRecordFields.tla")
                .args(args)
                .args(["-workers", "1", "-noautosymmetry"])
                .envs(env.iter().copied())
                .env("TLX_PARANOID", "1")
                .dir(&dir)
                .timeout(Duration::from_secs(60))
                .run();
            assert_eq!(run.code, code, "{label}/{tier}: {}", run.text());
            assert!(run.stdout.contains("unobserved-state-projection (rec.pc, rec.trace;"), "{label}/{tier}: {}", run.text());
            if let Some(states) = expect_opt_states {
                assert!(run.stdout.contains(&format!("{states} distinct states found")), "{label}/{tier}: {}", run.text());
            } else {
                // Concrete counterexample trace must still render erased fields.
                assert!(run.stdout.contains("pc |->"), "{label}/{tier}: {}", run.text());
                assert!(run.stdout.contains("trace |->"), "{label}/{tier}: {}", run.text());
            }
        }
    }
}

#[test]
fn partial_record_erasure_composes_with_certified_autosym_across_tiers() {
    let dir = tlx_testkit::TempDir::with_spec("rec-erasure-autosym", REC_SYM_SPEC, REC_SYM_CFG);
    let tlc = tlx_testkit::tlx_default!()
        .check("ErasedRecordFieldsSym.tla")
        .args(["-tlc", "-interp", "-workers", "1"])
        .dir(&dir)
        .timeout(Duration::from_secs(60))
        .run();
    assert_eq!(tlc.code, 0, "{}", tlc.text());

    for (idx, (tier, args, env)) in tlx_testkit::cli::TIERS.iter().enumerate() {
        let proof_dir = dir.join(format!("proofs-{idx}"));
        let run = tlx_testkit::tlx_default!()
            .check("ErasedRecordFieldsSym.tla")
            .args(*args)
            .args(["-workers", "1"])
            .envs(env.iter().copied())
            .env("TLX_PARANOID", "1")
            .env("TLX_SYMMETRY_PARANOID", "1")
            .env("TLX_PROOF_DIR", &proof_dir)
            .dir(&dir)
            .timeout(Duration::from_secs(60))
            .run();
        assert_eq!(run.code, 0, "{tier}: {}", run.text());
        assert!(run.stdout.contains("unobserved-state-projection (meta.pc, meta.step;"), "{tier}: {}", run.text());
        assert!(run.stdout.contains("composed with symmetry Permutations(Server)"), "{tier}: {}", run.text());
        assert!(run.stdout.contains("erasure/equivariant-symmetry composition certificate"), "{tier}: {}", run.text());
        let lean =
            std::fs::read_to_string(std::fs::read_dir(&proof_dir).unwrap().next().unwrap().unwrap().path().join("Optimization.lean"))
                .unwrap();
        assert!(lean.contains("namespace TlxOptimization.GeneratedErasedEquivSymmetry"));
    }
}

#[test]
fn uncertified_declared_symmetry_composition_reports_trust_boundary_and_replays_trace() {
    // `RECURSIVE` helper forces `SYMMETRY Sym` to stay uncertified while `rec.pc` is erased
    // by `GeneratedErasure`, exercising `GeneratedErasure` + declared `SYMMETRY` composition.
    let spec = r#"---- MODULE DeclSymRec ----
EXTENDS Naturals, FiniteSets, TLC
CONSTANT Server
VARIABLES active, rec
RECURSIVE CountCard(_)
CountCard(S) == IF S = {} THEN 0 ELSE 1 + CountCard(S \ {CHOOSE s \in S : TRUE})
Sym == Permutations(Server)
Init == active = {} /\ rec = [seen |-> {}, pc |-> "init"]
Next ==
    \/ \E s \in Server : active' = active \union {s} /\ rec' = ("pc" :> "add") @@ [rec EXCEPT !.seen = @ \union {s}]
    \/ (active' = {} /\ rec' = [seen |-> {}, pc |-> "reset"])
Inv == CountCard(active) <= Cardinality(Server) /\ rec.seen \subseteq Server
====
"#;
    let cfg = "CONSTANT Server = {s1, s2, s3}\nINIT Init\nNEXT Next\nINVARIANT Inv\nSYMMETRY Sym\nCHECK_DEADLOCK FALSE\n";
    let dir = tlx_testkit::TempDir::with_spec("rec-decl-sym", spec, cfg);

    for (tier, args, env) in tlx_testkit::cli::TIERS {
        let run = tlx_testkit::tlx_default!()
            .check("DeclSymRec.tla")
            .args(args)
            .args(["-workers", "2", "-stats"])
            .envs(env.iter().copied())
            .env("TLX_PARANOID", "1")
            .dir(&dir)
            .timeout(Duration::from_secs(60))
            .run();
        assert_eq!(run.code, 0, "{tier}: {}", run.text());
        assert!(run.stdout.contains("unobserved-state-projection (rec.pc;"), "{tier}: {}", run.text());
        assert!(
            run.stdout.contains(
                "parametric unobserved-state rule-IR certificate composed with declared cfg SYMMETRY; declared SYMMETRY, lowering and runtime remain trusted"
            ),
            "{tier}: {}",
            run.text()
        );
        assert!(run.text().contains("representative order (VIEW/SYMMETRY)"), "{tier}: {}", run.text());
    }

    // Invariant violation must still replay a concrete counterexample with erased field `pc`.
    let bad_spec = spec.replace("CountCard(active) <= Cardinality(Server)", "CountCard(active) < 2");
    let bad_dir = tlx_testkit::TempDir::with_spec("rec-decl-sym-bad", &bad_spec, cfg);
    for (tier, args, env) in tlx_testkit::cli::TIERS {
        let run = tlx_testkit::tlx_default!()
            .check("DeclSymRec.tla")
            .args(args)
            .args(["-workers", "2"])
            .envs(env.iter().copied())
            .env("TLX_PARANOID", "1")
            .dir(&bad_dir)
            .timeout(Duration::from_secs(60))
            .run();
        assert_eq!(run.code, 12, "{tier}: {}", run.text());
        assert!(run.stdout.contains("unobserved-state-projection (rec.pc;"), "{tier}: {}", run.text());
        assert!(run.stdout.contains("pc |-> \"add\""), "{tier}: concrete trace missing erased field:\n{}", run.text());
    }
}

#[test]
fn dead_field_runtime_errors_and_out_of_schema_keys_are_never_suppressed() {
    let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";
    let cases = [
        (
            "div-zero",
            r#"---- MODULE ErrRec ----
EXTENDS Integers, TLC
VARIABLES x, rec
Init == x = 0 /\ rec = [live |-> 0, dead |-> 0]
Next == x' = x /\ rec' = ("dead" :> (1 \div x)) @@ rec
Inv == x = 0 /\ rec.live = 0
====
"#,
            true,
        ),
        (
            "bad-fn-app",
            r#"---- MODULE ErrRec ----
EXTENDS Naturals, TLC
VARIABLES x, rec
Init == x = 0 /\ rec = [live |-> 0, dead |-> 0]
Next == x' = x /\ rec' = [rec EXCEPT !.dead = [k \in {1} |-> k][x]]
Inv == x = 0 /\ rec.live = 0
====
"#,
            true,
        ),
        (
            "out-of-schema-key",
            r#"---- MODULE ErrRec ----
EXTENDS Naturals, TLC
VARIABLES x, rec
Init == x = 0 /\ rec = [live |-> 0, dead |-> 0]
Next == x' = 1 - x /\ rec' = ("extra" :> x) @@ rec
Inv == x \in {0, 1} /\ rec.live = 0
====
"#,
            false,
        ),
    ];
    for (label, spec, expect_error) in cases {
        let dir = tlx_testkit::TempDir::with_spec(&format!("neg-rec-{label}"), spec, cfg);
        let run = tlx_testkit::tlx_default!()
            .check("ErrRec.tla")
            .args(["-workers", "1", "-noautosymmetry", "-interp"])
            .dir(&dir)
            .timeout(Duration::from_secs(60))
            .run();
        assert!(!run.stdout.contains("unobserved-state-projection"), "{label} unexpectedly erased:\n{}", run.text());
        if expect_error {
            assert_ne!(run.code, 0, "{label} must preserve runtime error:\n{}", run.text());
        } else {
            assert_eq!(run.code, 0, "{label} should succeed unreduced:\n{}", run.text());
        }
    }
}

#[test]
fn constant_record_domain_folding_erases_guarded_fields_and_refuses_partial_siblings() {
    // Constant record forms: Record, :> / @@, EXCEPT, DotDot, homogeneous SetEnum, FnConstruct.
    let spec = r#"---- MODULE DomainFold ----
EXTENDS Naturals, TLC
VARIABLES x, recorder
ParamsRec == [mode |-> "fast", range |-> 1..3, tags |-> {"a", "b"}]
ParamsAt == ("mode" :> "fast") @@ ("limit" :> 2)
ParamsExc == [ParamsRec EXCEPT !.mode = "safe"]
ParamsFn == [k \in {"mode", "limit"} |-> 1]
Init == x = 0 /\ recorder = [live |-> 0, maxEpoch |-> 0]
Next ==
  /\ x' = 1 - x
  /\ recorder' = [live |-> x', maxEpoch |-> IF "MaxEpoch" \in DOMAIN ParamsRec THEN recorder.maxEpoch + 1 ELSE 0]
Inv ==
  /\ x \in {0, 1}
  /\ recorder.live \in {0, 1}
  /\ ("MaxEpoch" \in DOMAIN ParamsRec => recorder.maxEpoch <= 1)
  /\ ("MaxEpoch" \in DOMAIN ParamsAt => recorder.maxEpoch <= 1)
  /\ ("MaxEpoch" \in DOMAIN ParamsExc => recorder.maxEpoch <= 1)
  /\ ("MaxEpoch" \in DOMAIN ParamsFn => recorder.maxEpoch <= 1)
  /\ ("mode" \in DOMAIN ParamsRec)
====
"#;
    let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";
    let dir = tlx_testkit::TempDir::with_spec("domain-fold", spec, cfg);
    for tier in ["-interp", "-compile"] {
        let proof_dir = dir.join(format!("proofs-{tier}"));
        let run = tlx_testkit::tlx_default!()
            .check("DomainFold.tla")
            .args([tier, "-optimize", "-noautosymmetry"])
            .env("TLX_PROOF_DIR", &proof_dir)
            .env("TLX_PARANOID", "1")
            .dir(&dir)
            .run();
        assert_eq!(run.code, 0, "{tier}: {}", run.text());
        assert!(run.stdout.contains("unobserved-state-projection (recorder.maxEpoch;"), "{tier}: {}", run.text());
        assert!(run.stdout.contains("2 distinct states found"), "{tier}: {}", run.text());
    }

    // Negative: sibling field has a partial `1 \div 0` -> must NOT fold DOMAIN away and must preserve error!
    let bad_spec = r#"---- MODULE BadDomainFold ----
EXTENDS Naturals
VARIABLES x, dead
BadParams == [mode |-> "fast", boom |-> 1 \div 0]
Init == x = 0 /\ dead = 0
Next == x' = 1 - x /\ dead' = x
Inv == x \in {0, 1} /\ ("MaxEpoch" \in DOMAIN BadParams => dead = 0)
====
"#;
    let bad_dir = tlx_testkit::TempDir::with_spec("bad-domain-fold", bad_spec, cfg);
    let base = tlx_testkit::tlx_default!().check("BadDomainFold.tla").args(["-interp", "-tlc"]).dir(&bad_dir).run();
    let opt = tlx_testkit::tlx_default!().check("BadDomainFold.tla").args(["-interp", "-optimize", "-noautosymmetry"]).dir(&bad_dir).run();
    assert_ne!(base.code, 0, "baseline must fail on 1 \\div 0:\n{}", base.text());
    assert_eq!(opt.code, base.code, "opt must preserve sibling eval error:\n{}", opt.text());
}

fn parse_distinct_states(stdout: &str) -> u64 {
    for line in stdout.lines() {
        if let Some(pos) = line.find(" distinct states found") {
            let prefix = &line[..pos];
            if let Some(num) = prefix.split_whitespace().last() {
                if let Ok(n) = num.replace(',', "").parse::<u64>() {
                    return n;
                }
            }
        }
    }
    panic!("could not parse distinct states count from:\n{stdout}");
}

#[test]
fn nested_fixed_record_erasure_matches_tlc_preserves_traces_and_deadlock_across_tiers() {
    for (label, spec, cfg, code) in [
        ("safe", NESTED_REC_SPEC.to_owned(), NESTED_REC_CFG.to_owned(), 0),
        ("failure", NESTED_REC_SPEC.replace("rec.cfg.live \\in 0..2", "rec.cfg.live < 2"), NESTED_REC_CFG.to_owned(), 12),
        (
            "deadlock",
            NESTED_REC_SPEC.replace("\\/ StepShadowedMerge", ""),
            NESTED_REC_CFG.replace("CHECK_DEADLOCK FALSE", "CHECK_DEADLOCK TRUE"),
            11,
        ),
    ] {
        let dir = tlx_testkit::TempDir::with_spec(&format!("nested-rec-{label}"), &spec, &cfg);
        let tlc = tlx_testkit::tlx_default!()
            .check("ErasedNestedRecordFields.tla")
            .args(["-tlc", "-interp", "-workers", "1"])
            .dir(&dir)
            .timeout(Duration::from_secs(60))
            .run();
        assert_eq!(tlc.code, code, "{label}/tlc: {}", tlc.text());
        let tlc_distinct = (code == 0).then(|| parse_distinct_states(&tlc.stdout));

        for (tier, args, env) in tlx_testkit::cli::TIERS {
            let run = tlx_testkit::tlx_default!()
                .check("ErasedNestedRecordFields.tla")
                .args(args)
                .args(["-workers", "1", "-noautosymmetry"])
                .envs(env.iter().copied())
                .env("TLX_PARANOID", "1")
                .dir(&dir)
                .timeout(Duration::from_secs(60))
                .run();
            assert_eq!(run.code, code, "{label}/{tier}: {}", run.text());
            assert!(
                run.stdout.contains("unobserved-state-projection (rec.cfg.dbg.tag, rec.cfg.trace, rec.note;"),
                "{label}/{tier}: {}",
                run.text()
            );
            if let Some(base_n) = tlc_distinct {
                let opt_n = parse_distinct_states(&run.stdout);
                assert!(opt_n < base_n, "{label}/{tier}: expected strictly fewer distinct states ({opt_n} < {base_n})");
            } else {
                // Concrete counterexample and deadlock traces must still render erased nested leaves.
                assert!(run.stdout.contains("trace |->"), "{label}/{tier}: {}", run.text());
                assert!(run.stdout.contains("tag |->"), "{label}/{tier}: {}", run.text());
                assert!(run.stdout.contains("note |->"), "{label}/{tier}: {}", run.text());
            }
        }
    }
}

#[test]
fn nested_record_erasure_negative_controls_preserve_errors_and_decline_unsound_cases() {
    let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";

    // 1. Guard mutated to read hidden nested leaf -> must NOT erase that leaf.
    let guard_reads_hidden = r#"---- MODULE GuardHidden ----
EXTENDS Naturals
VARIABLES x, rec
Init == x = 0 /\ rec = [cfg |-> [live |-> 0, trace |-> "init"]]
Next == rec.cfg.trace = "init" /\ x' = 1 - x /\ rec' = [rec EXCEPT !.cfg.live = x, !.cfg.trace = "done"]
Inv == x \in {0, 1} /\ rec.cfg.live \in {0, 1}
====
"#;
    let dir_g = tlx_testkit::TempDir::with_spec("nested-neg-guard", guard_reads_hidden, cfg);
    let base_g = tlx_testkit::tlx_default!().check("GuardHidden.tla").args(["-tlc", "-interp", "-workers", "1"]).dir(&dir_g).run();
    let opt_g =
        tlx_testkit::tlx_default!().check("GuardHidden.tla").args(["-interp", "-noautosymmetry", "-workers", "1"]).dir(&dir_g).run();
    assert_eq!(base_g.code, 0, "{}", base_g.text());
    assert_eq!(opt_g.code, 0, "{}", opt_g.text());
    assert!(!opt_g.stdout.contains("unobserved-state-projection"), "must refuse guard-read leaf:\n{}", opt_g.text());
    assert_eq!(parse_distinct_states(&opt_g.stdout), parse_distinct_states(&base_g.stdout));

    // 2. Enclosing sub-record equality `rec.cfg = rec.cfg` -> must NOT erase leaves inside `rec.cfg`.
    let enclosing_eq = r#"---- MODULE EnclosingEq ----
EXTENDS Naturals
VARIABLES x, rec
Init == x = 0 /\ rec = [cfg |-> [live |-> 0, trace |-> "init"]]
Next == x' = 1 - x /\ rec' = [rec EXCEPT !.cfg.live = x, !.cfg.trace = "step"]
Inv == x \in {0, 1} /\ rec.cfg = rec.cfg
====
"#;
    let dir_e = tlx_testkit::TempDir::with_spec("nested-neg-enclosing", enclosing_eq, cfg);
    let opt_e =
        tlx_testkit::tlx_default!().check("EnclosingEq.tla").args(["-interp", "-noautosymmetry", "-workers", "1"]).dir(&dir_e).run();
    assert_eq!(opt_e.code, 0, "{}", opt_e.text());
    assert!(!opt_e.stdout.contains("unobserved-state-projection"), "must refuse enclosing read:\n{}", opt_e.text());

    // 3. Failing shadowed nested update -> must refuse erasure and preserve runtime error.
    let failing_shadow = r#"---- MODULE ShadowBoom ----
EXTENDS Integers, TLC
VARIABLES x, rec
Init == x = 0 /\ rec = [cfg |-> [live |-> 0, trace |-> 0]]
Next == x' = x /\ rec' = [rec EXCEPT !.cfg = ("trace" :> 1 @@ "trace" :> (1 \div x)) @@ @]
Inv == x = 0 /\ rec.cfg.live = 0
====
"#;
    let dir_s = tlx_testkit::TempDir::with_spec("nested-neg-shadow", failing_shadow, cfg);
    let base_s = tlx_testkit::tlx_default!().check("ShadowBoom.tla").args(["-tlc", "-interp", "-workers", "1"]).dir(&dir_s).run();
    let opt_s = tlx_testkit::tlx_default!().check("ShadowBoom.tla").args(["-interp", "-noautosymmetry", "-workers", "1"]).dir(&dir_s).run();
    assert_ne!(base_s.code, 0, "baseline must fail on div-by-zero:\n{}", base_s.text());
    assert_eq!(opt_s.code, base_s.code, "opt must preserve shadowed runtime error:\n{}", opt_s.text());
    assert!(!opt_s.stdout.contains("unobserved-state-projection"), "must refuse failing shadowed update:\n{}", opt_s.text());
}

#[test]
fn nested_record_erasure_composes_with_certified_symmetry_int_scalarset_and_declared_symmetry_across_tiers() {
    let sym_spec = r#"---- MODULE NestedSymCli ----
EXTENDS Naturals, TLC
CONSTANT Server
VARIABLES active, meta
Init == active = {} /\ meta = [cfg |-> [seen |-> {}, tag |-> "init"], note |-> 0]
Next ==
    \/ \E s \in Server :
        /\ active' = active \union {s}
        /\ meta' = [meta EXCEPT !.cfg.seen = @ \union {s}, !.cfg.tag = "add", !.note = 1]
    \/ /\ active' = {}
       /\ meta' = [cfg |-> [seen |-> {}, tag |-> "reset"], note |-> 0]
Inv == active \subseteq Server /\ meta.cfg.seen \subseteq Server
====
"#;
    for (label, cfg) in [
        ("model", "CONSTANT Server = {s1, s2, s3}\nINIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n"),
        ("int", "CONSTANT Server = {1, 2, 3}\nINIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n"),
    ] {
        let dir = tlx_testkit::TempDir::with_spec(&format!("nested-sym-{label}"), sym_spec, cfg);
        let tlc = tlx_testkit::tlx_default!()
            .check("NestedSymCli.tla")
            .args(["-tlc", "-interp", "-workers", "1"])
            .dir(&dir)
            .timeout(Duration::from_secs(60))
            .run();
        assert_eq!(tlc.code, 0, "{label}/tlc: {}", tlc.text());
        let base_n = parse_distinct_states(&tlc.stdout);

        for (idx, (tier, args, env)) in tlx_testkit::cli::TIERS.iter().enumerate() {
            let proof_dir = dir.join(format!("proofs-{idx}"));
            let run = tlx_testkit::tlx_default!()
                .check("NestedSymCli.tla")
                .args(*args)
                .args(["-workers", "1"])
                .envs(env.iter().copied())
                .env("TLX_PARANOID", "1")
                .env("TLX_SYMMETRY_PARANOID", "1")
                .env("TLX_PROOF_DIR", &proof_dir)
                .dir(&dir)
                .timeout(Duration::from_secs(60))
                .run();
            assert_eq!(run.code, 0, "{label}/{tier}: {}", run.text());
            assert!(run.stdout.contains("unobserved-state-projection (meta.cfg.tag, meta.note;"), "{label}/{tier}: {}", run.text());
            assert!(run.stdout.contains("composed with symmetry Permutations(Server)"), "{label}/{tier}: {}", run.text());
            let opt_n = parse_distinct_states(&run.stdout);
            assert!(opt_n < base_n, "{label}/{tier}: expected fewer distinct states ({opt_n} < {base_n})");
            let lean =
                std::fs::read_to_string(std::fs::read_dir(&proof_dir).unwrap().next().unwrap().unwrap().path().join("Optimization.lean"))
                    .unwrap();
            assert!(lean.contains("namespace TlxOptimization.GeneratedErasedEquivSymmetry"), "{label}/{tier}");
        }
    }

    // Uncertified declared SYMMETRY + nested record erasure: safe run and concrete counterexample replay.
    let decl_spec = r#"---- MODULE NestedDeclSym ----
EXTENDS Naturals, FiniteSets, TLC
CONSTANT Server
VARIABLES active, rec
RECURSIVE CountCard(_)
CountCard(S) == IF S = {} THEN 0 ELSE 1 + CountCard(S \ {CHOOSE s \in S : TRUE})
Sym == Permutations(Server)
Init == active = {} /\ rec = [cfg |-> [seen |-> {}, tag |-> "init"]]
Next ==
    \/ \E s \in Server : active' = active \union {s} /\ rec' = [rec EXCEPT !.cfg.seen = @ \union {s}, !.cfg.tag = "add"]
    \/ (active' = {} /\ rec' = [cfg |-> [seen |-> {}, tag |-> "reset"]])
Inv == CountCard(active) < 2 /\ rec.cfg.seen \subseteq Server
====
"#;
    let decl_cfg = "CONSTANT Server = {s1, s2, s3}\nINIT Init\nNEXT Next\nINVARIANT Inv\nSYMMETRY Sym\nCHECK_DEADLOCK FALSE\n";
    let dir_d = tlx_testkit::TempDir::with_spec("nested-decl-sym", decl_spec, decl_cfg);
    for (tier, args, env) in tlx_testkit::cli::TIERS {
        let run = tlx_testkit::tlx_default!()
            .check("NestedDeclSym.tla")
            .args(args)
            .args(["-workers", "1"])
            .envs(env.iter().copied())
            .env("TLX_PARANOID", "1")
            .dir(&dir_d)
            .timeout(Duration::from_secs(60))
            .run();
        assert_eq!(run.code, 12, "{tier}: {}", run.text());
        assert!(run.stdout.contains("unobserved-state-projection (rec.cfg.tag;"), "{tier}: {}", run.text());
        assert!(run.stdout.contains("tag |-> \"add\""), "{tier}: concrete trace missing erased nested leaf:\n{}", run.text());
    }
}

#[test]
fn checkpoint_recovery_rejects_incompatible_restored_projection_plan() {
    let spec = r#"---- MODULE CkNestedProj ----
EXTENDS Naturals
VARIABLES x, rec
Init == x = 0 /\ rec = [cfg |-> [live |-> 0, trace |-> 0]]
Next ==
    /\ x < 20
    /\ x' = x + 1
    /\ rec' = [rec EXCEPT !.cfg.live = x', !.cfg.trace = x' * 2]
Inv == x \in 0..20 /\ rec.cfg.live \in 0..20
====
"#;
    let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";
    let dir = tlx_testkit::TempDir::with_spec("ck-nested-proj", spec, cfg);
    let md = dir.join("md");

    // Take checkpoint with nested record erasure active.
    let ck = tlx_testkit::tlx_default!()
        .check("CkNestedProj.tla")
        .args(["-interp", "-workers", "1", "-noautosymmetry", "-metadir", md.to_str().unwrap()])
        .env("TLX_CHECKPOINT_STATES", "5")
        .env("TLX_CHECKPOINT_ABORT", "1")
        .dir(&dir)
        .timeout(Duration::from_secs(60))
        .run();
    assert_eq!(ck.code, 134, "expected checkpoint abort:\n{}", ck.text());
    assert!(md.join("checkpoint/MANIFEST").is_file(), "expected checkpoint MANIFEST:\n{}", ck.text());

    // Recovering with an incompatible projection plan (`-noproject`) must be refused.
    let bad_recover = tlx_testkit::tlx_default!()
        .check("CkNestedProj.tla")
        .args(["-interp", "-workers", "1", "-noautosymmetry", "-noproject", "-recover", md.to_str().unwrap()])
        .dir(&dir)
        .timeout(Duration::from_secs(60))
        .run();
    assert_ne!(bad_recover.code, 0, "incompatible projection recovery must be refused:\n{}", bad_recover.text());
    assert!(
        bad_recover.text().contains("projection differs") && bad_recover.text().contains("rec.cfg.trace"),
        "expected projection identity mismatch citing rec.cfg.trace:\n{}",
        bad_recover.text()
    );

    // Recovering with the matching projection plan succeeds cleanly.
    let ok_recover = tlx_testkit::tlx_default!()
        .check("CkNestedProj.tla")
        .args(["-interp", "-workers", "1", "-noautosymmetry", "-recover", md.to_str().unwrap()])
        .dir(&dir)
        .timeout(Duration::from_secs(60))
        .run();
    assert_eq!(ok_recover.code, 0, "matching projection recovery must succeed:\n{}", ok_recover.text());
    assert!(ok_recover.stdout.contains("21 distinct states found"), "{}", ok_recover.text());
}
