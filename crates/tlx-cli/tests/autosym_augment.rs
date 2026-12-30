//! Certified supersets of a declared `.cfg` `SYMMETRY` in the default mode:
//! the declared group factors into full symmetric groups, disjoint proven
//! candidates extend it, and one connected Lean certificate covers the whole
//! product. `-tlc` and `-noautosymmetry` keep the declared group verbatim.

use std::time::Duration;

const TLA: &str = include_str!("../../../proofs/symmetry/DeclaredProduct.tla");
const CFG: &str = include_str!("../../../proofs/symmetry/DeclaredProduct.cfg");

/// Run the checked-in declared-product example (or a variant that keeps its
/// module name) with `args`.
fn run(src: &str, cfg: &str, args: &[&str], env: &[(&str, &str)]) -> (tlx_testkit::cli::Run, tlx_testkit::TempDir) {
    let dir = tlx_testkit::TempDir::with_spec("autosym-augment", src, cfg);
    let run = tlx_testkit::tlx_default!()
        .args(["check", "DeclaredProduct.tla"])
        .args(args)
        .env("TLX_PROOF_DIR", dir.join("proofs"))
        .envs(env.iter().copied())
        .dir(&dir)
        .timeout(Duration::from_secs(120))
        .run();
    (run, dir)
}

/// The distinct-state count of a run's final statistics line.
fn distinct(stdout: &str) -> u64 {
    stdout
        .lines()
        .find_map(|l| l.split_once(" distinct states found"))
        .and_then(|(prefix, _)| prefix.split_whitespace().last())
        .expect("a distinct-state statistics line")
        .replace(',', "")
        .parse()
        .unwrap()
}

const AUGMENTED: &str = "Optimizations: symmetry Permutations(TxId) x Permutations(Key) x Permutations(Val) (certificate generated";

#[test]
fn default_mode_certifies_the_declared_product_superset() {
    for tier in ["-interp", "-compile"] {
        for env in [vec![], vec![("TLX_SYMMETRY_PARANOID", "1")]] {
            let (r, dir) = run(TLA, CFG, &[tier], &env);
            assert_eq!(r.code, 0, "{tier} {env:?}: {}", r.text());
            assert!(r.stdout.contains(AUGMENTED), "{tier} {env:?}: {}", r.text());
            assert!(r.stdout.contains("Lean output:"), "{tier} {env:?}: {}", r.text());
            // 2^3 x 2^3 x 2^2 concrete states quotiented by S_3 x S_3 x S_2.
            assert_eq!(distinct(&r.stdout), 48, "{tier} {env:?}: {}", r.text());
            assert!(r.stdout.contains("48 distinct states found"), "{tier} {env:?}: {}", r.text());
            assert!(r.stdout.contains("(symmetry-reduced)"), "{tier} {env:?}: {}", r.text());
            // No suggestion line in the default mode: the group is applied.
            assert!(!r.stdout.contains("Symmetry: "), "{tier} {env:?}: {}", r.text());
            if tier == "-interp" && env.is_empty() {
                let proof = std::fs::read_dir(dir.join("proofs"))
                    .unwrap()
                    .map(|e| e.unwrap().path().join("Optimization.lean"))
                    .find(|p| p.exists())
                    .expect("a generated certificate");
                let lean = std::fs::read_to_string(proof).unwrap();
                assert!(lean.contains("namespace TlxOptimization.GeneratedEquivSymmetry"), "{lean}");
                assert!(lean.contains("theorem counterexample_lifts"), "{lean}");
                assert!(!lean.contains("sorry"), "{lean}");
            }
        }
    }
}

#[test]
fn tlc_and_noautosymmetry_keep_the_declared_group() {
    for args in [vec!["-tlc", "-interp"], vec!["-noautosymmetry", "-interp"], vec!["-tlc", "-compile"], vec!["-noautosymmetry", "-compile"]]
    {
        let (r, _) = run(TLA, CFG, &args, &[]);
        assert_eq!(r.code, 0, "{args:?}: {}", r.text());
        // Only TxIdSymmetric: 4 TxId classes x 2^3 Key states x 2^2 Val states.
        assert_eq!(distinct(&r.stdout), 128, "{args:?}: {}", r.text());
        assert!(!r.stdout.contains("(symmetry-reduced)"), "{args:?}: {}", r.text());
        assert!(!r.stdout.contains(AUGMENTED), "{args:?}: {}", r.text());
    }
}

#[test]
fn augmentation_preserves_counterexample_and_deadlock_verdicts() {
    let states = |s: &str| s.lines().filter(|l| l.starts_with("State ")).count();
    // A violated symmetric invariant.
    let bad = TLA.replace(
        "Inv == \\A t \\in TxId : tx[t] <= 1\n    /\\ \\A k \\in Key : key[k] <= 1\n    /\\ \\A v \\in Val : val[v] <= 1",
        "Inv == Cardinality({k \\in Key : key[k] = 1}) < 2",
    );
    assert_ne!(bad, TLA, "the invariant replacement must match");
    let (bad_tlc, _) = run(&bad, CFG, &["-tlc", "-interp"], &[]);
    assert_eq!(bad_tlc.code, 12, "{}", bad_tlc.text());
    for tier in ["-interp", "-compile"] {
        let (r, _) = run(&bad, CFG, &[tier], &[]);
        assert_eq!(r.code, 12, "{tier}: {}", r.text());
        assert!(r.stdout.contains(AUGMENTED), "{tier}: {}", r.text());
        assert!(r.stdout.contains("Error: Invariant Inv is violated."), "{tier}: {}", r.text());
        assert!(states(&r.stdout) > 0, "{tier}: {}", r.text());
    }
    // A reachable deadlock: every map is saturated, so no action is enabled.
    let deadlock = CFG.replace("CHECK_DEADLOCK FALSE", "CHECK_DEADLOCK TRUE");
    let (tlc, _) = run(TLA, &deadlock, &["-tlc", "-interp"], &[]);
    assert_eq!(tlc.code, 11, "{}", tlc.text());
    for tier in ["-interp", "-compile"] {
        let (r, _) = run(TLA, &deadlock, &[tier], &[]);
        assert_eq!(r.code, 11, "{tier}: {}", r.text());
        assert!(r.stdout.contains(AUGMENTED), "{tier}: {}", r.text());
        assert!(r.stdout.contains("Error: Deadlock reached."), "{tier}: {}", r.text());
    }
}

#[test]
fn an_asymmetric_constant_is_not_added() {
    // `key[k1]` singles out k1, so Permutations(Key) is not proven; Key is
    // left out while the independent Val group is still certified.
    let tla = TLA
        .replace("CONSTANTS TxId, Key, Val", "CONSTANTS TxId, Key, Val, k1")
        .replace("    /\\ \\A v \\in Val : val[v] <= 1", "    /\\ \\A v \\in Val : val[v] <= 1\n    /\\ key[k1] <= 1");
    let cfg = CFG.replace("  Val = {v1, v2}", "  Val = {v1, v2}\n  k1 = k1");
    for tier in ["-interp", "-compile"] {
        let (r, _) = run(&tla, &cfg, &[tier, "-stats"], &[]);
        assert_eq!(r.code, 0, "{tier}: {}", r.text());
        assert!(
            r.stdout.contains("Optimizations: symmetry Permutations(TxId) x Permutations(Val) (certificate generated"),
            "{tier}: {}",
            r.text()
        );
        assert!(!r.stdout.contains("Permutations(Key)"), "{tier}: {}", r.text());
        assert!(r.text().contains("Key: proven Permutations(Key \\ {k1})"), "{tier}: {}", r.text());
        // 4 TxId classes x 2^3 Key states x 3 Val classes.
        assert_eq!(distinct(&r.stdout), 96, "{tier}: {}", r.text());
    }
}

#[test]
fn a_non_factorized_declared_symmetry_falls_back_to_it() {
    // A three-cycle generates C_3, not a disjoint product of full symmetric
    // groups: the declared group is kept verbatim and no superset is claimed.
    let tla = TLA.replace("CONSTANTS TxId, Key, Val", "CONSTANTS TxId, Key, Val, t1, t2, t3").replace(
        "TxIdSymmetric == Permutations(TxId)",
        "Rotate == { [t \\in TxId |-> IF t = t1 THEN t2 ELSE IF t = t2 THEN t3 ELSE t1],\n\
             \x20          [t \\in TxId |-> IF t = t1 THEN t3 ELSE IF t = t2 THEN t1 ELSE t2] }",
    );
    let cfg = CFG
        .replace("SYMMETRY TxIdSymmetric", "SYMMETRY Rotate")
        .replace("  Val = {v1, v2}", "  Val = {v1, v2}\n  t1 = t1\n  t2 = t2\n  t3 = t3");
    for tier in ["-interp", "-compile"] {
        let (r, _) = run(&tla, &cfg, &[tier, "-stats"], &[]);
        assert_eq!(r.code, 0, "{tier}: {}", r.text());
        assert!(r.stdout.contains("Optimizations: none applicable."), "{tier}: {}", r.text());
        assert!(!r.stdout.contains("(symmetry-reduced)"), "{tier}: {}", r.text());
        assert!(
            r.text().contains("not applied: the declared SYMMETRY is not a disjoint product of full symmetric groups"),
            "{tier}: {}",
            r.text()
        );
        // The declared C_3 orbit has the same classes as S_3 on this spec.
        assert_eq!(distinct(&r.stdout), 128, "{tier}: {}", r.text());
    }
}

#[test]
fn an_uncertifiable_superset_keeps_the_declared_group() {
    // ALIAS is outside the certified checking subset: the superset must not
    // be applied, and the declared group stays in force unchanged.
    let tla = TLA.replace("\n====\n", "\nAlias == [tx_ |-> tx]\n====\n");
    let cfg = format!("{CFG}ALIAS Alias\n");
    for tier in ["-interp", "-compile"] {
        let (r, _) = run(&tla, &cfg, &[tier, "-stats"], &[]);
        assert_eq!(r.code, 0, "{tier}: {}", r.text());
        assert!(r.stdout.contains("Optimizations: none applicable."), "{tier}: {}", r.text());
        assert!(!r.stdout.contains("(symmetry-reduced)"), "{tier}: {}", r.text());
        assert!(r.text().contains("not applied: no connected Lean certificate for the declared SYMMETRY superset"), "{tier}: {}", r.text());
        assert_eq!(distinct(&r.stdout), 128, "{tier}: {}", r.text());
    }
}

const ORDER_STATS_KEY: &str = "representative order (VIEW/SYMMETRY)";

fn run_named(name: &str, src: &str, cfg: &str, args: &[&str], env: &[(&str, &str)]) -> (tlx_testkit::cli::Run, tlx_testkit::TempDir) {
    let dir = tlx_testkit::TempDir::with_spec(name, src, cfg);
    let run = tlx_testkit::tlx_default!()
        .args(["check", &format!("{name}.tla")])
        .args(args)
        .env("TLX_PROOF_DIR", dir.join("proofs"))
        .envs(env.iter().copied())
        .dir(&dir)
        .timeout(Duration::from_secs(120))
        .run();
    (run, dir)
}

#[test]
fn default_mode_certifies_declared_only_single_and_multi_factor_without_order() {
    let single_tla = r#"---- MODULE SingleDecl ----
EXTENDS TLC, Naturals
CONSTANT Server
VARIABLE pc
Sym == Permutations(Server)
Init == pc = [s \in Server |-> 0]
Next == \E s \in Server : pc[s] < 2 /\ pc' = [pc EXCEPT ![s] = @ + 1]
Inv == \A s \in Server : pc[s] <= 2
====
"#;
    let single_cfg = "CONSTANT Server = {s1, s2, s3}\nSYMMETRY Sym\nINIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";

    let multi_tla = r#"---- MODULE MultiDecl ----
EXTENDS TLC, Naturals
CONSTANTS Replicas, Writes
VARIABLES rep, wr
Sym == Permutations(Replicas) \cup Permutations(Writes)
Init == rep = [r \in Replicas |-> 0] /\ wr = [w \in Writes |-> 0]
Next == \/ \E r \in Replicas : rep[r] < 2 /\ rep' = [rep EXCEPT ![r] = @ + 1] /\ UNCHANGED wr
        \/ \E w \in Writes : wr[w] < 2 /\ wr' = [wr EXCEPT ![w] = @ + 1] /\ UNCHANGED rep
Inv == (\A r \in Replicas : rep[r] <= 2) /\ (\A w \in Writes : wr[w] <= 2)
====
"#;
    let multi_cfg =
        "CONSTANTS\n  Replicas = {r1, r2}\n  Writes = {w1, w2}\nSYMMETRY Sym\nINIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";

    for (name, tla, cfg, expect_opt) in [
        ("SingleDecl", single_tla, single_cfg, "Optimizations: symmetry Permutations(Server) (certificate generated"),
        ("MultiDecl", multi_tla, multi_cfg, "Optimizations: symmetry Permutations(Replicas) x Permutations(Writes) (certificate generated"),
    ] {
        for (tier, env) in
            [("-interp", &[("TLX_SYMMETRY_PARANOID", "1")][..]), ("-compile", &[("TLX_PARANOID", "1"), ("TLX_SYMMETRY_PARANOID", "1")][..])]
        {
            let (one, _) = run_named(name, tla, cfg, &[tier, "-workers", "1", "-stats"], env);
            let (four, _) = run_named(name, tla, cfg, &[tier, "-workers", "4", "-stats"], env);
            assert_eq!(one.code, 0, "{name} {tier} 1w: {}", one.text());
            assert_eq!(four.code, 0, "{name} {tier} 4w: {}", four.text());
            assert!(four.stdout.contains(expect_opt), "{name} {tier} 4w: {}", four.text());
            assert!(four.stdout.contains("Lean output:"), "{name} {tier} 4w: {}", four.text());
            assert_eq!(distinct(&four.stdout), distinct(&one.stdout), "{name} {tier}");
            assert!(!four.text().contains(ORDER_STATS_KEY), "{name} {tier} 4w must bypass Order:\n{}", four.text());

            for mode in ["-tlc", "-noautosymmetry"] {
                let (m, _) = run_named(name, tla, cfg, &[tier, mode, "-workers", "4", "-stats"], &[]);
                assert_eq!(m.code, 0, "{name} {tier} {mode}: {}", m.text());
                assert_eq!(distinct(&m.stdout), distinct(&one.stdout), "{name} {tier} {mode}");
                assert!(m.text().contains(ORDER_STATS_KEY), "{name} {tier} {mode} must retain Order:\n{}", m.text());
            }
        }
    }
}

#[test]
fn declared_symmetry_with_bijective_tuple_view_certifies_and_bypasses_order() {
    let tla = r#"---- MODULE BijDecl ----
EXTENDS TLC, Naturals, FiniteSets
CONSTANT Server
VARIABLES a, b
vars == <<a, b>>
Sym == Permutations(Server)
NestedView == <<vars>>
ReorderedView == <<b, a>>
Init == a = [s \in Server |-> 0] /\ b = 0
Next == \/ \E s \in Server : a[s] < 2 /\ a' = [a EXCEPT ![s] = @ + 1] /\ UNCHANGED b
        \/ b < 1 /\ b' = 1 /\ UNCHANGED a
Inv == b <= 1
Bad == Cardinality({s \in Server : a[s] = 2}) < 2
====
"#;
    for view in ["NestedView", "ReorderedView"] {
        let ok_cfg = format!(
            "CONSTANT Server = {{s1, s2, s3}}\nSYMMETRY Sym\nVIEW {view}\nINIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n"
        );
        let bad_cfg = format!(
            "CONSTANT Server = {{s1, s2, s3}}\nSYMMETRY Sym\nVIEW {view}\nINIT Init\nNEXT Next\nINVARIANT Bad\nCHECK_DEADLOCK FALSE\n"
        );

        for (tier, env) in
            [("-interp", &[("TLX_SYMMETRY_PARANOID", "1")][..]), ("-compile", &[("TLX_PARANOID", "1"), ("TLX_SYMMETRY_PARANOID", "1")][..])]
        {
            let (one, _) = run_named("BijDecl", tla, &ok_cfg, &[tier, "-workers", "1", "-stats"], env);
            let (four, _) = run_named("BijDecl", tla, &ok_cfg, &[tier, "-workers", "4", "-stats"], env);
            assert_eq!(one.code, 0, "{view} {tier} 1w: {}", one.text());
            assert_eq!(four.code, 0, "{view} {tier} 4w: {}", four.text());
            assert!(
                four.stdout.contains("Optimizations: tau-confluence-prioritization (Next (x3); certificate generated; safety checks only), composed with symmetry Permutations(Server)"),
                "{view} {tier}: {}",
                four.text()
            );
            assert!(four.stdout.contains("Lean output:"), "{view} {tier}: {}", four.text());
            assert_eq!(distinct(&four.stdout), distinct(&one.stdout), "{view} {tier}");
            assert!(!four.text().contains(ORDER_STATS_KEY), "{view} {tier} 4w must bypass Order:\n{}", four.text());

            // `-noproject` disables automatic default-mode prioritization while
            // still certifying standalone declared symmetry without Order.
            let (np, _) = run_named("BijDecl", tla, &ok_cfg, &[tier, "-noproject", "-workers", "4", "-stats"], env);
            assert_eq!(np.code, 0, "{view} {tier} -noproject: {}", np.text());
            assert!(
                np.stdout.contains("Optimizations: symmetry Permutations(Server) (certificate generated"),
                "{view} {tier} -noproject: {}",
                np.text()
            );
            assert!(!np.text().contains(ORDER_STATS_KEY), "{view} {tier} -noproject must bypass Order:\n{}", np.text());

            // Counterexample lifts cleanly on 4w without Order.
            let (bad, _) = run_named("BijDecl", tla, &bad_cfg, &[tier, "-workers", "4", "-stats"], env);
            assert_eq!(bad.code, 12, "{view} {tier} bad: {}", bad.text());
            assert!(bad.stdout.contains("Error: Invariant Bad is violated."), "{view} {tier} bad: {}", bad.text());
            assert!(!bad.text().contains(ORDER_STATS_KEY), "{view} {tier} bad must bypass Order:\n{}", bad.text());

            // `-tlc` retains Order.
            let (tlc, _) = run_named("BijDecl", tla, &ok_cfg, &[tier, "-tlc", "-workers", "4", "-stats"], &[]);
            assert_eq!(tlc.code, 0, "{view} {tier} -tlc: {}", tlc.text());
            assert!(tlc.text().contains(ORDER_STATS_KEY), "{view} {tier} -tlc must retain Order:\n{}", tlc.text());
        }
    }
}

#[test]
fn broken_declared_symmetry_mutations_keep_declared_search_and_order() {
    let cases = [
        (
            "NegChoose",
            r#"---- MODULE NegChoose ----
EXTENDS TLC, Naturals
CONSTANT Server
VARIABLE x
Sym == Permutations(Server)
Init == x \in Server
Next == x' = CHOOSE s \in Server : TRUE
Inv == x \in Server
====
"#,
            "CONSTANT Server = {s1, s2, s3}\nSYMMETRY Sym\nINIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n",
        ),
        (
            "NegPinned",
            r#"---- MODULE NegPinned ----
EXTENDS TLC, Naturals
CONSTANTS Server, s1
VARIABLE x
Sym == Permutations(Server)
Init == x = s1
Next == x' \in Server
Inv == x \in Server
====
"#,
            "CONSTANTS\n  Server = {s1, s2, s3}\n  s1 = s1\nSYMMETRY Sym\nINIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n",
        ),
        (
            "NegPrint",
            r#"---- MODULE NegPrint ----
EXTENDS TLC, Naturals
CONSTANT Server
VARIABLE x
Sym == Permutations(Server)
Init == x \in Server
Next == PrintT(x) /\ x' \in Server
Inv == x \in Server
====
"#,
            "CONSTANT Server = {s1, s2, s3}\nSYMMETRY Sym\nINIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n",
        ),
        (
            "NegOmitView",
            r#"---- MODULE NegOmitView ----
EXTENDS TLC, Naturals
CONSTANT Server
VARIABLES x, y
Sym == Permutations(Server)
View == <<x>>
Init == x \in Server /\ y = 0
Next == x' \in Server /\ y' = 1 - y
Inv == x \in Server
====
"#,
            "CONSTANT Server = {s1, s2, s3}\nSYMMETRY Sym\nVIEW View\nINIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n",
        ),
    ];

    for (name, tla, cfg) in cases {
        let (tlc, _) = run_named(name, tla, cfg, &["-interp", "-tlc", "-workers", "1"], &[]);
        assert_eq!(tlc.code, 0, "{name} -tlc: {}", tlc.text());
        for tier in ["-interp", "-compile"] {
            let (four, _) = run_named(name, tla, cfg, &[tier, "-workers", "4", "-stats"], &[]);
            assert_eq!(four.code, 0, "{name} {tier}: {}", four.text());
            assert!(four.stdout.contains("Optimizations: none applicable."), "{name} {tier}: {}", four.text());
            assert!(!four.stdout.contains("certificate generated"), "{name} {tier}: {}", four.text());
            assert!(four.text().contains(ORDER_STATS_KEY), "{name} {tier} must retain Order:\n{}", four.text());
            assert_eq!(distinct(&four.stdout), distinct(&tlc.stdout), "{name} {tier} must keep declared search verbatim");
        }
    }
}
