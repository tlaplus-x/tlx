//! End-to-end CLI tests for fixed-schema record-field erasure across `@@`/`:>`,
//! `EXCEPT`, `Record`, `IF`, `CASE/OTHER`, certified `GeneratedErasedEquivSymmetry`
//! composition, uncertified `.cfg` `SYMMETRY` composition with representative
//! ordering and concrete counterexample replay, and soundness negative controls.

use std::time::Duration;

const REC_SPEC: &str = include_str!("../../../proofs/symmetry/ErasedRecordFields.tla");
const REC_CFG: &str = include_str!("../../../proofs/symmetry/ErasedRecordFields.cfg");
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
