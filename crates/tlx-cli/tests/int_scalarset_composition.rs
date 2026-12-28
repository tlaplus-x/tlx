//! End-to-end tests for `SymGroupKind::Int` composition closure across
//! `ErasedEquivCertificate`, `FieldSymCertificate`, and `ThresholdSymCertificate`
//! in both `-interp` and `-compile` (`TLX_PARANOID=1`) tiers.

use std::time::Duration;

fn read_single_lean(proof_dir: &std::path::Path) -> String {
    let entries: Vec<_> = std::fs::read_dir(proof_dir).unwrap().map(|e| e.unwrap().path().join("Optimization.lean")).collect();
    assert_eq!(entries.len(), 1, "expected 1 certificate under {}, found {entries:?}", proof_dir.display());
    std::fs::read_to_string(&entries[0]).unwrap()
}

fn parse_distinct(stdout: &str) -> u64 {
    for line in stdout.lines() {
        if let Some(idx) = line.find(" distinct states found") {
            let prefix = line[..idx].trim_end();
            if let Some(num) = prefix.rsplit(|c: char| !c.is_ascii_digit()).next() {
                if let Ok(v) = num.parse::<u64>() {
                    return v;
                }
            }
        }
    }
    panic!("missing distinct state count in:\n{stdout}");
}

#[test]
fn int_scalarset_erased_equiv_whole_and_partial_record_match_across_tiers() {
    // 1. Whole-variable erasure + Int scalarset (`Proc = {1, 2, 3}`, plain `Int` `pc[p].n`).
    let erased_tla = include_str!("../../../proofs/symmetry/Erased.tla");
    let erased_cfg = "CONSTANTS Proc = {1, 2, 3}\n  Limit = 2\nINIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";
    let dir1 = tlx_testkit::TempDir::with_spec("int-erased-whole", erased_tla, erased_cfg);
    let mut counts = Vec::new();
    for tier in ["-interp", "-compile"] {
        let proof_dir = dir1.join(format!("proofs-{tier}"));
        let r = tlx_testkit::tlx_default!()
            .check("Erased.tla")
            .args([tier, "-optimize", "-workers", "1"])
            .env("TLX_PARANOID", "1")
            .env("TLX_SYMMETRY_PARANOID", "1")
            .env("TLX_PROOF_DIR", &proof_dir)
            .dir(&dir1)
            .timeout(Duration::from_secs(120))
            .run();
        assert_eq!(r.code, 0, "whole/{tier}: {}", r.text());
        assert!(r.stdout.contains("composed with symmetry Permutations(Proc)"), "whole/{tier}: {}", r.text());
        let lean = read_single_lean(&proof_dir);
        assert!(lean.contains("namespace TlxOptimization.GeneratedErasedEquivSymmetry"), "whole/{tier}");
        assert!(lean.contains("theorem sorts_valid"), "whole/{tier}");
        assert!(!lean.contains("sorry"), "whole/{tier}");
        counts.push(parse_distinct(&r.stdout));
    }
    assert_eq!(counts[0], counts[1], "-interp and -compile distinct counts must match");

    // 2. Partial fixed-schema record field erasure + Int scalarset + plain Int counter.
    let partial_tla = r#"---- MODULE IntPartialRec ----
EXTENDS Naturals
CONSTANTS Proc
VARIABLES st, ts
Init == st = [owner |-> [p \in Proc |-> p], debug |-> 0] /\ ts = 0
Step == \E p, q \in Proc :
          /\ p # q /\ ts < 2
          /\ st' = [owner |-> [st.owner EXCEPT ![p] = q], debug |-> ts + 1]
          /\ ts' = ts + 1
Next == Step
Inv == (\A p \in Proc : st.owner[p] \in Proc) /\ ts \in 0..2
====
"#;
    let partial_cfg = "CONSTANT Proc = {1, 2, 3}\nINIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";
    let dir2 = tlx_testkit::TempDir::with_spec("int-erased-partial", partial_tla, partial_cfg);
    let base = tlx_testkit::tlx_default!().check("IntPartialRec.tla").args(["-interp", "-tlc"]).dir(&dir2).run();
    assert_eq!(base.code, 0, "baseline: {}", base.text());
    let base_distinct = parse_distinct(&base.stdout);

    let mut partial_counts = Vec::new();
    for tier in ["-interp", "-compile"] {
        let proof_dir = dir2.join(format!("proofs-{tier}"));
        let r = tlx_testkit::tlx_default!()
            .check("IntPartialRec.tla")
            .args([tier, "-optimize", "-workers", "1"])
            .env("TLX_PARANOID", "1")
            .env("TLX_SYMMETRY_PARANOID", "1")
            .env("TLX_PROOF_DIR", &proof_dir)
            .dir(&dir2)
            .timeout(Duration::from_secs(120))
            .run();
        assert_eq!(r.code, 0, "partial/{tier}: {}", r.text());
        assert!(r.stdout.contains("unobserved-state-projection (st.debug;"), "partial/{tier}: {}", r.text());
        assert!(r.stdout.contains("composed with symmetry Permutations(Proc)"), "partial/{tier}: {}", r.text());
        let lean = read_single_lean(&proof_dir);
        assert!(lean.contains("namespace TlxOptimization.GeneratedErasedEquivSymmetry"), "partial/{tier}");
        assert!(lean.contains("theorem sorts_valid"), "partial/{tier}");
        let d = parse_distinct(&r.stdout);
        assert!(d < base_distinct, "partial/{tier}: expected {d} < {base_distinct}");
        partial_counts.push(d);
    }
    assert_eq!(partial_counts[0], partial_counts[1], "partial record -interp/-compile distinct counts must match");
}

#[test]
fn int_scalarset_field_sym_avoids_zero_key_sentinel_and_matches_across_tiers() {
    let tla = include_str!("../../../proofs/field/ActionChecks.tla");
    // Actors = {0, 1, 2} includes 0 while r[a].buf initializes to 0, exercising
    // `avoid_ints` sentinel synthesis so the dead-field sentinel avoids moved key 0.
    let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\nCONSTANT Actors = {0, 1, 2}\nCONSTANT Rounds = 2\nCONSTANT Values = {5, 6}\nCHECK_DEADLOCK FALSE\n";
    let dir = tlx_testkit::TempDir::with_spec("int-field-sym", tla, cfg);
    let base = tlx_testkit::tlx_default!().check("ActionChecks.tla").args(["-interp", "-tlc"]).dir(&dir).run();
    assert_eq!(base.code, 0, "baseline: {}", base.text());
    let base_distinct = parse_distinct(&base.stdout);

    let mut counts = Vec::new();
    for tier in ["-interp", "-compile"] {
        let proof_dir = dir.join(format!("proofs-{tier}"));
        let r = tlx_testkit::tlx_default!()
            .check("ActionChecks.tla")
            .args([tier, "-optimize", "-workers", "1"])
            .env("TLX_PARANOID", "1")
            .env("TLX_SYMMETRY_PARANOID", "1")
            .env("TLX_PROOF_DIR", &proof_dir)
            .dir(&dir)
            .timeout(Duration::from_secs(120))
            .run();
        assert_eq!(r.code, 0, "field/{tier}: {}", r.text());
        assert!(r.stdout.contains("composed with symmetry Permutations(Actors)"), "field/{tier}: {}", r.text());
        let lean = read_single_lean(&proof_dir);
        assert!(lean.contains("namespace TlxOptimization.GeneratedFieldSymmetry"), "field/{tier}");
        assert!(lean.contains("theorem sorts_valid"), "field/{tier}");
        assert!(!lean.contains("sorry"), "field/{tier}");
        let d = parse_distinct(&r.stdout);
        assert!(d < base_distinct, "field/{tier}: expected {d} < {base_distinct}");
        counts.push(d);
    }
    assert_eq!(counts[0], counts[1], "FieldSym Int -interp/-compile distinct counts must match");
}

#[test]
fn int_scalarset_threshold_sym_composes_and_matches_across_tiers() {
    let tla = include_str!("../../../proofs/counter/ThresholdProtocol.tla");
    let cfg = "INIT Init\nNEXT Next\nCONSTANT Actor = {1, 2, 3}\nINVARIANTS\n  TypeOK\n  EscalatedImpliesRetries\n  DegradedImpliesFailure\nCONSTRAINT TypeOK\nCHECK_DEADLOCK TRUE\n";
    let dir = tlx_testkit::TempDir::with_spec("int-threshold-sym", tla, cfg);
    let mut counts = Vec::new();
    for tier in ["-interp", "-compile"] {
        let proof_dir = dir.join(format!("proofs-{tier}"));
        let r = tlx_testkit::tlx_default!()
            .check("ThresholdProtocol.tla")
            .args([tier, "-optimize", "-workers", "1"])
            .env("TLX_PARANOID", "1")
            .env("TLX_SYMMETRY_PARANOID", "1")
            .env("TLX_PROOF_DIR", &proof_dir)
            .dir(&dir)
            .timeout(Duration::from_secs(120))
            .run();
        assert_eq!(r.code, 0, "threshold/{tier}: {}", r.text());
        assert!(r.stdout.contains("composed with symmetry Permutations(Actor)"), "threshold/{tier}: {}", r.text());
        let lean = read_single_lean(&proof_dir);
        assert!(lean.contains("namespace TlxOptimization.GeneratedThresholdSymmetry"), "threshold/{tier}");
        assert!(lean.contains("theorem sorts_valid"), "threshold/{tier}");
        assert!(!lean.contains("sorry"), "threshold/{tier}");
        counts.push(parse_distinct(&r.stdout));
    }
    assert_eq!(counts[0], counts[1], "ThresholdSym Int -interp/-compile distinct counts must match");
}
