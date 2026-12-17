//! End-to-end CLI verification for certified partial equivariant symmetry (`PartialModel`)
//! across `-interp`, `-compile`, `-noautosymmetry`, `-tlc`, `TLX_SYMMETRY_PARANOID=1`,
//! `TLX_PARANOID=1`, counterexample lifting, and negative refusal cases.

use std::time::Duration;

const BASE_SPEC: &str = include_str!("../../../proofs/symmetry/PartialPointerTree.tla");
const BASE_CFG: &str = include_str!("../../../proofs/symmetry/PartialPointerTree.cfg");

fn distinct_count(stdout: &str) -> u64 {
    stdout
        .lines()
        .find_map(|l| l.split_once(" distinct states found"))
        .and_then(|(prefix, _)| prefix.split_whitespace().last())
        .unwrap_or_else(|| panic!("missing distinct state count in output:\n{stdout}"))
        .replace(',', "")
        .parse()
        .unwrap()
}

fn read_single_lean(proof_dir: &std::path::Path) -> String {
    let mut files: Vec<_> =
        std::fs::read_dir(proof_dir).unwrap().map(|e| e.unwrap().path().join("Optimization.lean")).filter(|p| p.exists()).collect();
    files.sort();
    assert_eq!(files.len(), 1, "expected 1 emitted Optimization.lean, got {files:?}");
    std::fs::read_to_string(&files[0]).unwrap()
}

#[test]
fn pointer_tree_certifies_reduces_and_matches_oracle_across_tiers() {
    let dir = tlx_testkit::TempDir::with_spec("PartialPointerTree", BASE_SPEC, BASE_CFG);

    // Unreduced baseline (`-noautosymmetry`) and `-tlc` suggestion.
    let base = tlx_testkit::tlx_default!()
        .args(["check", "PartialPointerTree.tla", "-interp", "-noautosymmetry", "-workers", "1"])
        .dir(&dir)
        .timeout(Duration::from_secs(60))
        .run();
    assert_eq!(base.code, 0, "baseline: {}", base.text());
    assert!(base.stdout.contains("Optimizations: none applicable."), "baseline:\n{}", base.text());
    let unreduced = distinct_count(&base.stdout);
    assert!(unreduced >= 50, "expected nontrivial state space, got {unreduced}");

    let tlc = tlx_testkit::tlx_default!()
        .args(["check", "PartialPointerTree.tla", "-tlc", "-interp", "-workers", "1"])
        .dir(&dir)
        .timeout(Duration::from_secs(60))
        .run();
    assert_eq!(tlc.code, 0, "-tlc: {}", tlc.text());
    assert_eq!(distinct_count(&tlc.stdout), unreduced, "-tlc must stay unreduced");
    assert!(!tlc.stdout.contains("(symmetry-reduced)"), "-tlc:\n{}", tlc.text());

    // Certified default-mode reduction across `-interp` and `-compile` under both paranoid flags.
    let mut reduced_counts = Vec::new();
    for (idx, tier) in ["-interp", "-compile"].iter().enumerate() {
        let proof_dir = dir.join(format!("proofs-{idx}"));
        let r = tlx_testkit::tlx_default!()
            .args(["check", "PartialPointerTree.tla", tier, "-workers", "1"])
            .env("TLX_PROOF_DIR", &proof_dir)
            .env("TLX_SYMMETRY_PARANOID", "1")
            .env("TLX_PARANOID", "1")
            .dir(&dir)
            .timeout(Duration::from_secs(90))
            .run();
        assert_eq!(r.code, 0, "{tier}: {}", r.text());
        assert!(r.stdout.contains("Optimizations: symmetry Permutations(Vals)"), "{tier}:\n{}", r.text());
        assert!(r.stdout.contains("certificate generated"), "{tier}:\n{}", r.text());
        assert!(r.stdout.contains("(symmetry-reduced)"), "{tier}:\n{}", r.text());
        let reduced = distinct_count(&r.stdout);
        assert!(reduced * 2 < unreduced, "{tier}: expected strong symmetry reduction, got {reduced} vs {unreduced}");
        reduced_counts.push(reduced);

        let lean = read_single_lean(&proof_dir);
        assert!(lean.contains("namespace TlxOptimization.GeneratedEquivSymmetry"), "{tier}");
        assert!(lean.contains("EquivRule.PartialModel"), "{tier}");
        assert!(lean.contains("theorem error_preserved"), "{tier}");
        assert!(lean.contains("theorem error_reachable_preserved"), "{tier}");
        assert!(!lean.contains("sorry"), "{tier}");
    }
    assert_eq!(reduced_counts[0], reduced_counts[1], "-interp and -compile reduced counts must match");
}

#[test]
fn pointer_tree_counterexample_lifts_under_partial_symmetry() {
    let broken_spec = BASE_SPEC.replace("ChildKeysValid ==", "NoSplits == lastOf[root] = Nil\nChildKeysValid ==");
    let broken_cfg = BASE_CFG.replace("  ChildKeysValid", "  ChildKeysValid\n  NoSplits");
    let dir = tlx_testkit::TempDir::with_spec("PartialPointerTree", &broken_spec, &broken_cfg);

    let unreduced = tlx_testkit::tlx_default!()
        .args(["check", "PartialPointerTree.tla", "-interp", "-noautosymmetry", "-workers", "1"])
        .dir(&dir)
        .timeout(Duration::from_secs(60))
        .run();
    assert_eq!(unreduced.code, 12, "unreduced: {}", unreduced.text());
    assert!(unreduced.stdout.contains("Invariant NoSplits is violated."), "{}", unreduced.text());

    let trace_len = |out: &str| out.lines().filter(|l| l.starts_with("State ")).count();

    for tier in ["-interp", "-compile"] {
        let r = tlx_testkit::tlx_default!()
            .args(["check", "PartialPointerTree.tla", tier, "-workers", "1"])
            .env("TLX_PROOF_DIR", dir.join(format!("proofs-{tier}")))
            .env("TLX_SYMMETRY_PARANOID", "1")
            .dir(&dir)
            .timeout(Duration::from_secs(90))
            .run();
        assert_eq!(r.code, 12, "{tier}: {}", r.text());
        assert!(r.stdout.contains("Optimizations: symmetry Permutations(Vals)"), "{tier}:\n{}", r.text());
        assert!(r.stdout.contains("Invariant NoSplits is violated."), "{tier}:\n{}", r.text());
        assert_eq!(trace_len(&r.stdout), trace_len(&unreduced.stdout), "{tier}: lifted trace length mismatch");
    }
}

#[test]
fn partial_symmetry_negative_cases_refuse_cli_reduction() {
    // 1. Permuting a sort inside CHOOSE (`CHOOSE v \in Vals : TRUE`) must NOT reduce.
    let key_choose = BASE_SPEC.replace("\\E k \\in Keys, v \\in Vals :", "\\E k \\in Keys : LET v == CHOOSE x \\in Vals : TRUE IN");
    // 2. Non-exhaustive CASE without OTHER must NOT reduce.
    let non_exhaustive_case = BASE_SPEC.replace(
        "CASE Cardinality(keysOf'[leaf]) >= KeyMax -> \"split\"\n                   [] OTHER -> \"ready\"",
        "CASE Cardinality(keysOf'[leaf]) >= KeyMax -> \"split\"",
    );

    for (label, spec_src) in [("key_choose", key_choose), ("non_exhaustive_case", non_exhaustive_case)] {
        let dir = tlx_testkit::TempDir::with_spec("PartialPointerTree", &spec_src, BASE_CFG);
        let base = tlx_testkit::tlx_default!()
            .args(["check", "PartialPointerTree.tla", "-interp", "-noautosymmetry", "-workers", "1"])
            .dir(&dir)
            .timeout(Duration::from_secs(60))
            .run();
        for tier in ["-interp", "-compile"] {
            let r = tlx_testkit::tlx_default!()
                .args(["check", "PartialPointerTree.tla", tier, "-workers", "1"])
                .dir(&dir)
                .timeout(Duration::from_secs(60))
                .run();
            assert_eq!(r.code, base.code, "{label} {tier}: verdict mismatch:\n{}\nvs\n{}", r.text(), base.text());
            assert!(!r.stdout.contains("(symmetry-reduced)"), "{label} {tier} must refuse symmetry:\n{}", r.text());
            assert!(r.stdout.contains("Optimizations: none applicable."), "{label} {tier}:\n{}", r.text());
        }
    }

    let extra_refusals: &[(&str, &str, &str)] = &[
        (
            "Point",
            "---- MODULE Point ----\nEXTENDS Naturals\nCONSTANT Vals\nVARIABLES x, i\n\
             Init == /\\ x \\in Vals /\\ i = 0\n\
             Entry(n) == <<1>>[n]\n\
             AtFirst == [n \\in 1..2 |-> Entry(n)][1]\n\
             Next == /\\ x' \\in Vals /\\ i' = AtFirst\n\
             Inv == i = 0\n====\n",
            "CONSTANT Vals = {a, b}\nINIT Init\nNEXT Next\nINVARIANT Inv\n",
        ),
        (
            "Sparse",
            "---- MODULE Sparse ----\nEXTENDS Naturals\nCONSTANTS Vals, Nil\nVARIABLES x, i\n\
             Init == /\\ x \\in Vals /\\ i = 0\n\
             Table == [k \\in {2, 4} |-> i]\n\
             Next == /\\ x' \\in Vals /\\ i' = IF [Table EXCEPT ![Nil] = 1] = Table THEN 1 ELSE 0\n\
             Inv == i = 0\n====\n",
            "CONSTANT Vals = {a, b}\nCONSTANT Nil = Nil\nINIT Init\nNEXT Next\nINVARIANT Inv\n",
        ),
    ];
    for &(name, spec_src, cfg_src) in extra_refusals {
        let dir = tlx_testkit::TempDir::with_spec(name, spec_src, cfg_src);
        let base = tlx_testkit::tlx_default!()
            .args(["check", &format!("{name}.tla"), "-interp", "-noautosymmetry", "-workers", "1"])
            .dir(&dir)
            .timeout(Duration::from_secs(60))
            .run();
        for tier in ["-interp", "-compile"] {
            let r = tlx_testkit::tlx_default!()
                .args(["check", &format!("{name}.tla"), tier, "-workers", "1"])
                .dir(&dir)
                .timeout(Duration::from_secs(60))
                .run();
            assert_eq!(r.code, base.code, "{name} {tier}: verdict mismatch:\n{}\nvs\n{}", r.text(), base.text());
            assert!(r.stdout.contains("Optimizations: none applicable."), "{name} {tier} must refuse:\n{}", r.text());
        }
    }
}

#[test]
fn action_disjunction_exists_and_constraint_errors_match_unreduced_runtime() {
    let cases: &[(&str, &str, &str, bool)] = &[
        (
            "ProbeDisj",
            "---- MODULE ProbeDisj ----\nEXTENDS Naturals\nCONSTANT Vals\nVARIABLES x, i\n\
             Init == /\\ x \\in Vals /\\ i = 0\n\
             Move == /\\ x' \\in Vals /\\ i' = IF i < 20 THEN i + 1 ELSE i\n\
             Next == Move \\/ (i = 20 /\\ Move /\\ (CHOOSE n \\in 1..2 : n > i) = 1)\n\
             Inv == x \\in Vals\n====\n",
            "CONSTANT Vals = {a, b}\nINIT Init\nNEXT Next\nINVARIANT Inv\n",
            false,
        ),
        (
            "ProbeExistsKF",
            "---- MODULE ProbeExistsKF ----\nEXTENDS Naturals\nCONSTANT Vals\nVARIABLES x, i\n\
             Init == /\\ x \\in Vals /\\ i = 0\n\
             Move == /\\ x' \\in Vals /\\ i' = IF i < 20 THEN i + 1 ELSE i\n\
             Next == \\E b \\in 1..2 : (b = 1 /\\ Move) \\/ (b = 2 /\\ i = 20 /\\ Move /\\ (CHOOSE n \\in 1..2 : n > i) = 1)\n\
             Inv == x \\in Vals\n====\n",
            "CONSTANT Vals = {a, b}\nINIT Init\nNEXT Next\nINVARIANT Inv\n",
            false,
        ),
        (
            "ProbeExistsMV",
            "---- MODULE ProbeExistsMV ----\nEXTENDS Naturals\nCONSTANT Vals\nVARIABLES x, i\n\
             Init == /\\ x \\in Vals /\\ i = 0\n\
             Move == /\\ x' \\in Vals /\\ i' = IF i < 20 THEN i + 1 ELSE i\n\
             Next == \\E v \\in Vals : (v = x /\\ Move) \\/ (v # x /\\ i = 20 /\\ Move /\\ (CHOOSE n \\in 1..2 : n > i) = 1)\n\
             Inv == x \\in Vals\n====\n",
            "CONSTANT Vals = {a, b}\nINIT Init\nNEXT Next\nINVARIANT Inv\n",
            false,
        ),
        (
            "ConstrainedErr",
            "---- MODULE ConstrainedErr ----\nEXTENDS Naturals\nCONSTANT Vals\nVARIABLES x, i\n\
             Init == /\\ x \\in Vals /\\ i = 0\n\
             Move == /\\ x' \\in Vals /\\ i' = IF i < 20 THEN i + 1 ELSE i\n\
             Next == Move\n\
             Keep == i < 20 \\/ (CHOOSE n \\in 1..2 : n > i) = 1\n\
             Inv == x \\in Vals\n====\n",
            "CONSTANT Vals = {a, b}\nINIT Init\nNEXT Next\nINVARIANT Inv\nCONSTRAINT Keep\n",
            true,
        ),
        (
            "ActionConstrainedErr",
            "---- MODULE ActionConstrainedErr ----\nEXTENDS Naturals\nCONSTANT Vals\nVARIABLES x, i\n\
             Init == /\\ x \\in Vals /\\ i = 0\n\
             Move == /\\ x' \\in Vals /\\ i' = IF i < 20 THEN i + 1 ELSE i\n\
             Next == Move\n\
             KeepStep == i' < 20 \\/ (CHOOSE n \\in 1..2 : n > i') = 1\n\
             Inv == x \\in Vals\n====\n",
            "CONSTANT Vals = {a, b}\nINIT Init\nNEXT Next\nINVARIANT Inv\nACTION_CONSTRAINT KeepStep\n",
            true,
        ),
    ];

    for &(name, spec_src, cfg_src, constrained) in cases {
        let dir = tlx_testkit::TempDir::with_spec(name, spec_src, cfg_src);
        let base = tlx_testkit::tlx_default!()
            .args(["check", &format!("{name}.tla"), "-interp", "-noautosymmetry", "-workers", "1"])
            .dir(&dir)
            .timeout(Duration::from_secs(60))
            .run();
        assert_eq!(base.code, 75, "{name} baseline should hit CHOOSE error:\n{}", base.text());
        assert!(base.text().contains("CHOOSE"), "{name} baseline:\n{}", base.text());

        for (idx, tier) in ["-interp", "-compile"].iter().enumerate() {
            let proof_dir = dir.join(format!("proofs-{idx}"));
            let r = tlx_testkit::tlx_default!()
                .args(["check", &format!("{name}.tla"), tier, "-workers", "1"])
                .env("TLX_PROOF_DIR", &proof_dir)
                .dir(&dir)
                .timeout(Duration::from_secs(60))
                .run();
            assert_eq!(r.code, base.code, "{name} {tier} must preserve CHOOSE runtime error:\n{}", r.text());
            assert!(r.text().contains("CHOOSE"), "{name} {tier}:\n{}", r.text());
            assert!(r.stdout.contains("Optimizations: symmetry Permutations(Vals)"), "{name} {tier}:\n{}", r.text());
            let lean = read_single_lean(&proof_dir);
            assert!(lean.contains("def evalActionP"), "{name} {tier}");
            assert!(lean.contains("theorem init_error_preserved"), "{name} {tier}");
            assert!(lean.contains("theorem error_reachable_preserved"), "{name} {tier}");
            if constrained {
                assert!(lean.contains("theorem constrained_error_reachable_preserved"), "{name} {tier}");
            }
        }
    }
}

#[test]
fn multi_bound_vs_nested_quantifier_domain_errors_match_runtime() {
    let cfg = "CONSTANT Vals = {a, b}\nINIT Init\nNEXT Next\nINVARIANT Inv\n";

    // Multi-bound existential: evaluates second domain eagerly even when first domain is empty -> runtime error (exit 75).
    let multi_spec = "\
        ---- MODULE BoundsMulti ----\nEXTENDS Naturals\nCONSTANT Vals\nVARIABLES x, i\n\
        Init == /\\ x \\in Vals /\\ i = 0\n\
        Move == /\\ x' \\in Vals /\\ i' = IF i < 20 THEN i + 1 ELSE i\n\
        Next == Move \\/ (i = 20 /\\ \\E a \\in 1..(20 - i), b \\in 1..(CHOOSE n \\in 1..2 : n > i) : a = b /\\ Move)\n\
        Inv == x \\in Vals\n====\n";

    // Explicitly nested existentials: empty outer domain keeps inner domain lazy -> succeeds (exit 0).
    let nested_spec = "\
        ---- MODULE BoundsNested ----\nEXTENDS Naturals\nCONSTANT Vals\nVARIABLES x, i\n\
        Init == /\\ x \\in Vals /\\ i = 0\n\
        Move == /\\ x' \\in Vals /\\ i' = IF i < 20 THEN i + 1 ELSE i\n\
        Next == Move \\/ (i = 20 /\\ \\E a \\in 1..(20 - i) : \\E b \\in 1..(CHOOSE n \\in 1..2 : n > i) : a = b /\\ Move)\n\
        Inv == x \\in Vals\n====\n";

    // Multi-bound SetMap: evaluates second domain eagerly even when first domain is empty -> runtime error (exit 75).
    let setmap_spec = "\
        ---- MODULE BoundsSetMap ----\nEXTENDS Naturals\nCONSTANT Vals\nVARIABLES x, i\n\
        Init == /\\ x \\in Vals /\\ i = 0\n\
        Move == /\\ x' \\in Vals /\\ i' = IF i < 20 THEN i + 1 ELSE i\n\
        Next == Move\n\
        Inv == x \\in Vals /\\ (i < 20 \\/ {a + b : a \\in 1..(20 - i), b \\in 1..(CHOOSE n \\in 1..2 : n > i)} = {})\n====\n";

    for (name, spec_src, expect_code, expect_let) in [
        ("BoundsMulti", multi_spec, 75, Some("(Form.letBind ")),
        ("BoundsNested", nested_spec, 0, None),
        ("BoundsSetMap", setmap_spec, 76, Some("(Expr.letBind ")),
    ] {
        let dir = tlx_testkit::TempDir::with_spec(name, spec_src, cfg);
        let base = tlx_testkit::tlx_default!()
            .args(["check", &format!("{name}.tla"), "-interp", "-noautosymmetry", "-workers", "1"])
            .dir(&dir)
            .timeout(Duration::from_secs(60))
            .run();
        assert_eq!(base.code, expect_code, "{name} baseline:\n{}", base.text());
        for (idx, tier) in ["-interp", "-compile"].iter().enumerate() {
            let proof_dir = dir.join(format!("proofs-{idx}"));
            let r = tlx_testkit::tlx_default!()
                .args(["check", &format!("{name}.tla"), tier, "-workers", "1"])
                .env("TLX_PROOF_DIR", &proof_dir)
                .dir(&dir)
                .timeout(Duration::from_secs(60))
                .run();
            assert_eq!(r.code, expect_code, "{name} {tier}:\n{}", r.text());
            assert!(r.stdout.contains("Optimizations: symmetry Permutations(Vals)"), "{name} {tier}:\n{}", r.text());
            let lean = read_single_lean(&proof_dir);
            if let Some(needle) = expect_let {
                assert!(lean.contains(needle), "{name} {tier} missing {needle}");
            } else {
                assert!(!lean.contains("(Form.letBind "), "{name} {tier} should keep nested quantifier lazy");
            }
        }
    }
}

#[test]
fn subseq_out_of_bounds_empty_slice_and_except_path_match_runtime() {
    let cfg = "CONSTANT Vals = {a, b}\nINIT Init\nNEXT Next\nINVARIANT Inv\n";
    let slice_hi = "\
        ---- MODULE SliceHi ----\nEXTENDS Naturals, Sequences\nCONSTANT Vals\nVARIABLES x, i\n\
        Init == /\\ x \\in Vals /\\ i = 0\n\
        Next == /\\ x' \\in Vals /\\ i' = IF i < 20 THEN i + 1 ELSE i\n\
        Inv == i < 20 \\/ SubSeq(<<x>>, 1, i) = <<x>>\n====\n";
    let slice_lo = "\
        ---- MODULE SliceLo ----\nEXTENDS Naturals, Sequences\nCONSTANT Vals\nVARIABLES x, i\n\
        Init == /\\ x \\in Vals /\\ i = 0\n\
        Next == /\\ x' \\in Vals /\\ i' = IF i < 20 THEN i + 1 ELSE i\n\
        Inv == i < 20 \\/ SubSeq(<<x>>, 0, 1) = << >>\n====\n";
    let slice_empty = "\
        ---- MODULE SliceEmpty ----\nEXTENDS Naturals, Sequences\nCONSTANT Vals\nVARIABLES x, i\n\
        Init == /\\ x \\in Vals /\\ i = 0\n\
        Next == /\\ x' \\in Vals /\\ i' = IF i < 20 THEN i + 1 ELSE i\n\
        Inv == i < 20 \\/ SubSeq(<<x>>, i, 1) = << >>\n====\n";
    let except_multi = "\
        ---- MODULE ExceptMulti ----\nEXTENDS Naturals\nCONSTANT Vals\nVARIABLES x, i, f\n\
        Init == /\\ x \\in Vals /\\ i = 0 /\\ f = [k \\in 1..1 |-> [m \\in 1..1 |-> 0]]\n\
        Next == /\\ x' \\in Vals /\\ i' = (IF i < 20 THEN i + 1 ELSE i) /\\ f' = f\n\
        Inv == i < 20 \\/ [f EXCEPT ![99][CHOOSE n \\in 1..2 : n > i] = 1] = f\n====\n";

    for (name, spec_src, expect_code, check_compile) in [
        ("SliceHi", slice_hi, 76, true),
        ("SliceLo", slice_lo, 76, true),
        ("SliceEmpty", slice_empty, 0, true),
        ("ExceptMulti", except_multi, 76, false),
    ] {
        let dir = tlx_testkit::TempDir::with_spec(name, spec_src, cfg);
        let base = tlx_testkit::tlx_default!()
            .args(["check", &format!("{name}.tla"), "-interp", "-noautosymmetry", "-workers", "1"])
            .dir(&dir)
            .timeout(Duration::from_secs(60))
            .run();
        assert_eq!(base.code, expect_code, "{name} baseline:\n{}", base.text());
        let tiers: &[&str] = if check_compile { &["-interp", "-compile"] } else { &["-interp"] };
        for tier in tiers {
            let r = tlx_testkit::tlx_default!()
                .args(["check", &format!("{name}.tla"), tier, "-workers", "1"])
                .dir(&dir)
                .timeout(Duration::from_secs(60))
                .run();
            assert_eq!(r.code, expect_code, "{name} {tier}:\n{}", r.text());
            assert!(r.stdout.contains("Optimizations: symmetry Permutations(Vals)"), "{name} {tier}:\n{}", r.text());
        }
    }
}

#[test]
fn init_post_assignment_guard_and_pre_assignment_disj_match_runtime() {
    // 1. PartialPointerTree with trailing post-assignment Init guard completes cleanly (223 distinct
    // reduced states) and emits short-circuiting Form.ofExpr (Expr.ofForm ...) in initForm.
    let base_src = include_str!("../../../proofs/symmetry/PartialPointerTree.tla");
    let guarded_src = base_src.replace("/\\ toSplit = <<>>", "/\\ toSplit = <<>>\n  /\\ (op = \"ready\" \\/ Head(toSplit) = root)");
    assert_ne!(guarded_src, base_src, "expected to patch PartialPointerTree Init");
    let tree_cfg = include_str!("../../../proofs/symmetry/PartialPointerTree.cfg");
    let tree_dir = tlx_testkit::TempDir::with_spec("PartialPointerTree", &guarded_src, tree_cfg);
    for tier in ["-interp", "-compile"] {
        let proof_dir = tlx_testkit::TempDir::new(&format!("init-post-guard-proof-{tier}"));
        let r = tlx_testkit::tlx_default!()
            .args(["check", "PartialPointerTree.tla", tier, "-workers", "1", "-proofdir", proof_dir.path().to_str().unwrap()])
            .dir(&tree_dir)
            .timeout(Duration::from_secs(60))
            .run();
        assert_eq!(r.code, 0, "PartialPointerTree guarded {tier}:\n{}", r.text());
        assert!(r.stdout.contains("Optimizations: symmetry Permutations(Vals)"), "PartialPointerTree guarded {tier}:\n{}", r.text());
        assert!(r.stdout.contains("223 distinct"), "PartialPointerTree guarded {tier}:\n{}", r.text());
        let lean = read_single_lean(&proof_dir);
        assert!(lean.contains("(Form.ofExpr (Expr.ofForm "), "PartialPointerTree guarded {tier} must emit short-circuiting Init guard");
    }

    // 2. Pre-assignment Init disjunction error fails consistently across unreduced, -interp, and -compile.
    let cfg = "CONSTANT Vals = {a, b}\nINIT Init\nNEXT Next\nINVARIANT Inv\n";
    let pre_disj = "\
        ---- MODULE InitPreDisj ----\nEXTENDS Naturals\nCONSTANT Vals\nVARIABLES x, i\n\
        Init == /\\ x \\in Vals /\\ (x \\in Vals \\/ (CHOOSE n \\in 1..2 : n > 2) = 1) /\\ i = 0\n\
        Next == /\\ x' \\in Vals /\\ i' = i\n\
        Inv == x \\in Vals /\\ i = 0\n====\n";
    let pre_dir = tlx_testkit::TempDir::with_spec("InitPreDisj", pre_disj, cfg);
    let base = tlx_testkit::tlx_default!()
        .args(["check", "InitPreDisj.tla", "-interp", "-noautosymmetry", "-workers", "1"])
        .dir(&pre_dir)
        .timeout(Duration::from_secs(60))
        .run();
    assert_eq!(base.code, 75, "InitPreDisj baseline:\n{}", base.text());
    for tier in ["-interp", "-compile"] {
        let r = tlx_testkit::tlx_default!()
            .args(["check", "InitPreDisj.tla", tier, "-workers", "1"])
            .dir(&pre_dir)
            .timeout(Duration::from_secs(60))
            .run();
        assert_eq!(r.code, 75, "InitPreDisj {tier}:\n{}", r.text());
    }
}
