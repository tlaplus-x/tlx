//! End-to-end cross-tier paranoid regression tests for commutative-associative
//! finite folds and index-ordered sequence folds in `EquivSymCertificate` and
//! composed `ErasedEquivCertificate`.

use std::time::Duration;

const ALL_TIERS: [(&str, &[&str], &[(&str, &str)]); 4] = [
    ("interpreter", &["-interp"], &[]),
    ("compiled IR", &["-compile"], &[("TLX_PRERUN_REUSE", "0"), ("TLX_NO_NATIVE", "1")]),
    ("cranelift JIT", &["-compile"], &[("TLX_PRERUN_REUSE", "0"), ("TLX_JIT", "only"), ("TLX_JIT_VERIFY", "1")]),
    ("C backend", &["-compile"], &[("TLX_PRERUN_REUSE", "0"), ("TLX_JIT", "0"), ("TLX_NATIVE_SYNC", "1")]),
];

fn read_single_lean(proof_dir: &std::path::Path) -> String {
    let entries: Vec<_> = std::fs::read_dir(proof_dir).unwrap().map(|e| e.unwrap().path()).collect();
    assert_eq!(entries.len(), 1, "expected 1 certificate directory in {proof_dir:?}");
    std::fs::read_to_string(entries[0].join("Optimization.lean")).unwrap()
}

#[test]
fn ac_folds_and_helpers_certify_across_all_tiers() {
    let spec = r#"---- MODULE AcFolds ----
EXTENDS Integers, FiniteSets, Sequences, SequencesExt, Functions, FiniteSetsExt, Folds

CONSTANT Node
VARIABLES val, tags, flags, seq

Init ==
  /\ val = [n \in Node |-> 1]
  /\ tags = [n \in Node |-> {n}]
  /\ flags = [n \in Node |-> FALSE]
  /\ seq = <<>>

Next ==
  \/ \E n \in Node :
       /\ val[n] < 2
       /\ val' = [val EXCEPT ![n] = @ + 1]
       /\ flags' = [flags EXCEPT ![n] = TRUE]
       /\ UNCHANGED <<tags, seq>>
  \/ \E n \in Node :
       /\ Len(seq) < 2
       /\ seq' = Append(seq, n)
       /\ UNCHANGED <<val, tags, flags>>

Inv ==
  /\ FoldFunction(+, 0, [n \in Node |-> 1]) = Cardinality(Node)
  /\ FoldFunction(+, 0, val) >= Cardinality(Node)
  /\ FoldFunction(+, 0, val) <= 2 * Cardinality(Node)
  /\ FoldFunctionOnSet(+, 0, val, Node) = FoldFunction(+, 0, val)
  /\ FoldSet(+, 0, {val[n] : n \in Node}) <= 3
  /\ FoldSet(LAMBDA a, b : a * b, 1, {val[n] : n \in Node}) <= 2
  /\ FoldFunction(LAMBDA a, b : a * b, 1, val) <= 8
  /\ FoldFunction(LAMBDA a, b : a \cup b, {}, tags) = Node
  /\ FoldFunction(LAMBDA a, b : a \cap b, Node, tags) = {}
  /\ FoldFunction(LAMBDA a, b : a /\ b, TRUE, flags) = (\A n \in Node : flags[n])
  /\ FoldFunction(LAMBDA a, b : a \/ b, FALSE, flags) = (\E n \in Node : flags[n])
  /\ MapThenFoldSet(+, 0, LAMBDA x : val[x], LAMBDA s : CHOOSE y \in s : TRUE, Node) = FoldFunction(+, 0, val)
  /\ FoldSeq(+, 0, val) = FoldFunction(+, 0, val)
  /\ Quantify(Node, LAMBDA n : flags[n]) <= Cardinality(Node)
  /\ Range(seq) \subseteq Node
====
"#;
    let cfg = "CONSTANT Node = {n1, n2, n3}\nINIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";
    let dir = tlx_testkit::TempDir::with_spec("equiv-ac-folds", spec, cfg);

    let unreduced = tlx_testkit::tlx_default!()
        .check("AcFolds.tla")
        .args(["-interp", "-noautosymmetry", "-workers", "1"])
        .dir(&dir)
        .timeout(Duration::from_secs(120))
        .run();
    assert_eq!(unreduced.code, 0, "{}", unreduced.text());
    assert!(unreduced.stdout.contains("104 distinct states found"), "{}", unreduced.text());

    let tlc_mode = tlx_testkit::tlx_default!()
        .check("AcFolds.tla")
        .args(["-tlc", "-interp", "-workers", "1"])
        .dir(&dir)
        .timeout(Duration::from_secs(120))
        .run();
    assert_eq!(tlc_mode.code, 0, "{}", tlc_mode.text());
    assert!(tlc_mode.stdout.contains("104 distinct states found"), "{}", tlc_mode.text());
    assert!(!tlc_mode.stdout.contains("(symmetry-reduced)"), "{}", tlc_mode.text());

    for (idx, (tier, args, env)) in ALL_TIERS.iter().enumerate() {
        let proof_dir = dir.join(format!("proofs-{idx}"));
        let cache_dir = dir.join(format!("cache-{idx}"));
        let run = tlx_testkit::tlx_default!()
            .check("AcFolds.tla")
            .args(["-workers", "1"])
            .args(*args)
            .envs(env.iter().copied())
            .env("TLX_PARANOID", "1")
            .env("TLX_SYMMETRY_PARANOID", "1")
            .env("TLX_PROOF_DIR", &proof_dir)
            .env("TLX_CACHE", &cache_dir)
            .dir(&dir)
            .timeout(Duration::from_secs(120))
            .run();
        assert_eq!(run.code, 0, "{tier}: {}", run.text());
        assert!(run.stdout.contains("certificate generated"), "{tier}: {}", run.text());
        assert!(run.stdout.contains("24 distinct states found, 0 states left on queue (symmetry-reduced)."), "{tier}: {}", run.text());
        let lean = read_single_lean(&proof_dir);
        let gen = lean.split("namespace TlxOptimization.GeneratedEquivSymmetry").nth(1).expect("GeneratedEquivSymmetry");
        assert!(gen.contains("Expr.foldSetAC"), "{tier}: expected Expr.foldSetAC in generated certificate");
        assert!(!lean.contains("sorry"));
    }
}

#[test]
fn sequence_folds_certify_direction_domain_traces_and_deadlocks_across_all_tiers() {
    let base_spec = r#"---- MODULE SeqFolds ----
EXTENDS Integers, FiniteSets, Sequences, SequencesExt, Folds

CONSTANT Node
VARIABLE log

Init == log = <<>>

Push ==
  \E n \in Node :
    /\ Len(log) < 3
    /\ log' = Append(log, [who |-> n, w |-> IF Len(log) = 0 THEN 1 ELSE 2])

Pop ==
  /\ Len(log) > 0
  /\ log' = Tail(log)

Next == Push \/ Pop

LeftCode == FoldLeft(LAMBDA acc, e : 3 * acc + e.w, 0, log)
RightCode == FoldRight(LAMBDA e, acc : 3 * acc + e.w, log, 0)
SeqCode == FoldSeq(LAMBDA e, acc : 3 * acc + e.w, 0, log)
LeftDomSum == FoldLeftDomain(LAMBDA acc, i : acc + i * log[i].w, 0, log)
RightDomCode == FoldRightDomain(LAMBDA i, acc : 3 * acc + log[i].w, log, 0)

Inv ==
  /\ SeqCode = LeftCode
  /\ RightDomCode = RightCode
  /\ LeftDomSum >= 0
  /\ (Len(log) = 2 /\ log[1].w = 1 /\ log[2].w = 2 => LeftCode = 5 /\ RightCode = 7)
  /\ Len(log) <= 3
====
"#;
    let base_cfg = "CONSTANT Node = {n1, n2, n3}\nINIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";

    // Unreduced baseline on safe spec.
    let safe_dir = tlx_testkit::TempDir::with_spec("equiv-seq-safe", base_spec, base_cfg);
    let unreduced = tlx_testkit::tlx_default!()
        .check("SeqFolds.tla")
        .args(["-interp", "-noautosymmetry", "-workers", "1"])
        .dir(&safe_dir)
        .timeout(Duration::from_secs(120))
        .run();
    assert_eq!(unreduced.code, 0, "{}", unreduced.text());
    assert!(unreduced.stdout.contains("79 distinct states found"), "{}", unreduced.text());

    for (label, spec, cfg, expected_code) in [
        ("safe", base_spec.to_owned(), base_cfg.to_owned(), 0),
        ("violation", base_spec.replace("Len(log) <= 3", "Len(log) < 3"), base_cfg.to_owned(), 12),
        (
            "deadlock",
            base_spec.replace("Next == Push \\/ Pop", "Next == Push"),
            base_cfg.replace("CHECK_DEADLOCK FALSE", "CHECK_DEADLOCK TRUE"),
            11,
        ),
    ] {
        let dir = tlx_testkit::TempDir::with_spec(&format!("equiv-seq-{label}"), &spec, &cfg);
        for (idx, (tier, args, env)) in ALL_TIERS.iter().enumerate() {
            let proof_dir = dir.join(format!("proofs-{idx}"));
            let cache_dir = dir.join(format!("cache-{idx}"));
            let run = tlx_testkit::tlx_default!()
                .check("SeqFolds.tla")
                .args(["-workers", "1"])
                .args(*args)
                .envs(env.iter().copied())
                .env("TLX_PARANOID", "1")
                .env("TLX_SYMMETRY_PARANOID", "1")
                .env("TLX_PROOF_DIR", &proof_dir)
                .env("TLX_CACHE", &cache_dir)
                .dir(&dir)
                .timeout(Duration::from_secs(120))
                .run();
            assert_eq!(run.code, expected_code, "{label}/{tier}: {}", run.text());
            assert!(run.stdout.contains("certificate generated"), "{label}/{tier}: {}", run.text());
            if expected_code == 0 {
                assert!(
                    run.stdout.contains("17 distinct states found, 0 states left on queue (symmetry-reduced)."),
                    "{label}/{tier}: {}",
                    run.text()
                );
            } else {
                assert!(run.stdout.contains("State 4:"), "{label}/{tier} missing concrete lifted trace:\n{}", run.text());
                assert!(run.stdout.contains("log ="), "{label}/{tier} missing concrete state var:\n{}", run.text());
            }
            let lean = read_single_lean(&proof_dir);
            let gen = lean.split("namespace TlxOptimization.GeneratedEquivSymmetry").nth(1).expect("GeneratedEquivSymmetry");
            assert!(gen.contains("Expr.foldSeq"), "{label}/{tier}: expected Expr.foldSeq in generated certificate");
            assert!(!lean.contains("sorry"));
        }
    }
}

#[test]
fn recursive_choose_folds_and_erased_equiv_composition_across_all_tiers() {
    let base_spec = r#"---- MODULE RecFoldErased ----
EXTENDS Integers, FiniteSets, Sequences, SequencesExt

CONSTANT Node
VARIABLES weight, owned, log, audit

RECURSIVE SumOp(_, _)
SumOp(f, S) ==
  IF S = {} THEN 0
  ELSE LET x == CHOOSE y \in S : TRUE
       IN f[x] + SumOp(f, S \ {x})

RECURSIVE ProdOp(_, _)
ProdOp(f, S) ==
  IF S = {} THEN 1
  ELSE LET x == CHOOSE y \in S : TRUE
       IN f[x] * ProdOp(f, S \ {x})

RECURSIVE CupOp(_, _)
CupOp(f, S) ==
  IF S = {} THEN {}
  ELSE LET x == CHOOSE y \in S : TRUE
       IN f[x] \cup CupOp(f, S \ {x})

RECURSIVE CapOp(_, _)
CapOp(f, S) ==
  IF S = {} THEN Node
  ELSE LET x == CHOOSE y \in S : TRUE
       IN f[x] \cap CapOp(f, S \ {x})

FnSum(f, T) ==
  LET g[S \in SUBSET Node] ==
        IF S = {} THEN 0
        ELSE LET x == CHOOSE y \in S : TRUE
             IN f[x] + g[S \ {x}]
  IN g[T]

Init ==
  /\ weight = [n \in Node |-> 1]
  /\ owned = [n \in Node |-> {n}]
  /\ log = <<>>
  /\ audit = [steps |-> 0]

Grow ==
  \E n \in Node :
    /\ weight[n] < 2
    /\ weight' = [weight EXCEPT ![n] = @ + 1]
    /\ audit' = [steps |-> IF audit.steps < 5 THEN audit.steps + 1 ELSE audit.steps]
    /\ UNCHANGED <<owned, log>>

Record ==
  \E a, b \in Node :
    /\ Len(log) < 2
    /\ log' = Append(log, [src |-> a, dst |-> b])
    /\ audit' = [steps |-> IF audit.steps < 5 THEN audit.steps + 1 ELSE audit.steps]
    /\ UNCHANGED <<weight, owned>>

Reset ==
  /\ Len(log) > 0
  /\ log' = Tail(log)
  /\ audit' = [steps |-> 0]
  /\ UNCHANGED <<weight, owned>>

Next == Grow \/ Record \/ Reset

Inv ==
  /\ SumOp(weight, Node) = FnSum(weight, Node)
  /\ ProdOp(weight, Node) <= 8
  /\ CupOp(owned, Node) = Node
  /\ CapOp(owned, Node) = {}
  /\ FoldLeft(LAMBDA acc, e : acc + 1, 0, log) = Len(log)
  /\ SumOp(weight, Node) <= 2 * Cardinality(Node)
====
"#;
    let base_cfg = "CONSTANT Node = {n1, n2, n3}\nINIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";

    // Unreduced (-tlc) vs erasure-only (-optimize -noautosymmetry) vs composed (-optimize).
    let mode_dir = tlx_testkit::TempDir::with_spec("rec-fold-erased-modes", base_spec, base_cfg);
    let tlc_run = tlx_testkit::tlx_default!()
        .check("RecFoldErased.tla")
        .args(["-optimize", "-tlc", "-interp", "-workers", "1"])
        .dir(&mode_dir)
        .timeout(Duration::from_secs(120))
        .run();
    assert_eq!(tlc_run.code, 0, "{}", tlc_run.text());
    let erase_only = tlx_testkit::tlx_default!()
        .check("RecFoldErased.tla")
        .args(["-optimize", "-noautosymmetry", "-interp", "-workers", "1"])
        .env("TLX_PROOF_DIR", mode_dir.join("proofs-erase"))
        .dir(&mode_dir)
        .timeout(Duration::from_secs(120))
        .run();
    assert_eq!(erase_only.code, 0, "{}", erase_only.text());
    assert!(!erase_only.stdout.contains("composed with symmetry"), "{}", erase_only.text());

    for (label, spec, cfg, expected_code) in [
        ("safe", base_spec.to_owned(), base_cfg.to_owned(), 0),
        (
            "violation",
            base_spec.replace("SumOp(weight, Node) <= 2 * Cardinality(Node)", "SumOp(weight, Node) < 2 * Cardinality(Node)"),
            base_cfg.to_owned(),
            12,
        ),
        (
            "deadlock",
            base_spec.replace("Next == Grow \\/ Record \\/ Reset", "Next == Grow"),
            base_cfg.replace("CHECK_DEADLOCK FALSE", "CHECK_DEADLOCK TRUE"),
            11,
        ),
    ] {
        let dir = tlx_testkit::TempDir::with_spec(&format!("rec-fold-erased-{label}"), &spec, &cfg);
        for (idx, (tier, args, env)) in ALL_TIERS.iter().enumerate() {
            let proof_dir = dir.join(format!("proofs-{idx}"));
            let cache_dir = dir.join(format!("cache-{idx}"));
            let run = tlx_testkit::tlx_default!()
                .check("RecFoldErased.tla")
                .args(["-workers", "1", "-optimize", "-maxmem", "32"])
                .args(*args)
                .envs(env.iter().copied())
                .env("TLX_PARANOID", "1")
                .env("TLX_SYMMETRY_PARANOID", "1")
                .env("TLX_PROOF_DIR", &proof_dir)
                .env("TLX_CACHE", &cache_dir)
                .dir(&dir)
                .timeout(Duration::from_secs(120))
                .run();
            assert_eq!(run.code, expected_code, "{label}/{tier}: {}", run.text());
            assert!(run.stdout.contains("composed with symmetry Permutations(Node)"), "{label}/{tier}: {}", run.text());
            assert!(run.stdout.contains("erasure/equivariant-symmetry composition certificate"), "{label}/{tier}: {}", run.text());
            if expected_code != 0 {
                assert!(run.stdout.contains("audit ="), "{label}/{tier} missing concrete erased variable:\n{}", run.text());
            }
            let lean = read_single_lean(&proof_dir);
            let gen = lean.split("namespace TlxOptimization.GeneratedErasedEquivSymmetry").nth(1).expect("GeneratedErasedEquivSymmetry");
            assert!(gen.contains("theorem erasure_certificate"), "{label}/{tier}");
            assert!(gen.contains("Expr.foldSetAC"), "{label}/{tier}: expected Expr.foldSetAC");
            assert!(gen.contains("Expr.foldSeq"), "{label}/{tier}: expected Expr.foldSeq");
            assert!(!lean.contains("sorry"));
        }
    }
}

#[test]
fn fold_soundness_refusals_match_unreduced_across_tiers() {
    let cases: &[(&str, &str)] = &[
        (
            "non_ca_fold_set",
            "VARIABLE f\n\
             Init == f \\in {[n \\in Node |-> IF n = r THEN 1 ELSE 0] : r \\in Node}\n\
             Next == UNCHANGED f\n\
             Inv == FoldSet(LAMBDA x, y : x - y, 0, {f[n] : n \\in Node}) <= 10",
        ),
        (
            "non_ca_fold_function",
            "VARIABLE f\n\
             Init == f \\in {[n \\in Node |-> IF n = r THEN 1 ELSE 0] : r \\in Node}\n\
             Next == UNCHANGED f\n\
             Inv == FoldFunction(LAMBDA x, y : x - y, 0, f) <= 10",
        ),
        (
            "non_chooses_first_map_then_fold",
            "VARIABLE f\n\
             Init == f \\in {[n \\in Node |-> IF n = r THEN 1 ELSE 0] : r \\in Node}\n\
             Next == UNCHANGED f\n\
             Inv == MapThenFoldSet(+, 0, LAMBDA x : f[x], LAMBDA s : CHOOSE y \\in s : y = y, Node) <= 10",
        ),
        (
            "non_ca_fold_seq_on_non_sequence_map",
            "VARIABLE f\n\
             Init == f \\in {[n \\in Node |-> IF n = r THEN 1 ELSE 0] : r \\in Node}\n\
             Next == UNCHANGED f\n\
             Inv == FoldSeq(LAMBDA x, acc : acc - x, 0, f) <= 10",
        ),
        (
            "out_of_domain_fold_function_on_set",
            "VARIABLE f\n\
             Init == \\E r \\in Node : f = [n \\in {r} |-> 1]\n\
             Next == UNCHANGED f\n\
             Inv == FoldFunctionOnSet(+, 0, f, Node) >= 0",
        ),
        (
            "overflowing_partial_sum",
            "VARIABLE f\n\
             Init == \\E r \\in Node : f = [n \\in Node |-> IF n = r THEN 2147483647 ELSE 1]\n\
             Next == UNCHANGED f\n\
             Inv == FoldFunction(+, 0, f) >= 0",
        ),
        (
            "overflowing_partial_product",
            "VARIABLE f\n\
             Init == \\E r \\in Node : f = [n \\in Node |-> IF n = r THEN 0 ELSE 100000]\n\
             Next == UNCHANGED f\n\
             Inv == FoldFunction(LAMBDA a, b : a * b, 1, f) = 0",
        ),
        (
            "overflowing_product_i32_min_base",
            "VARIABLE f\n\
             Init == f = [n \\in Node |-> -1]\n\
             Next == UNCHANGED f\n\
             Inv == FoldFunction(LAMBDA a, b : a * b, -2147483648, f) <= 0",
        ),
    ];

    for (name, body) in cases {
        let spec = format!(
            "---- MODULE Refusal ----\nEXTENDS Integers, FiniteSets, Sequences, Functions, SequencesExt, FiniteSetsExt, Folds\nCONSTANT Node\n{body}\n====\n"
        );
        let cfg = "CONSTANT Node = {n1, n2, n3}\nINIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";
        let dir = tlx_testkit::TempDir::with_spec(&format!("fold-refusal-{name}"), &spec, cfg);
        for tier in ["-interp", "-compile"] {
            let unreduced = tlx_testkit::tlx_default!()
                .check("Refusal.tla")
                .args([tier, "-noautosymmetry", "-workers", "1"])
                .dir(&dir)
                .timeout(Duration::from_secs(60))
                .run();
            let default = tlx_testkit::tlx_default!()
                .check("Refusal.tla")
                .args([tier, "-workers", "1"])
                .env("TLX_PROOF_DIR", dir.join(format!("proofs-{tier}")))
                .dir(&dir)
                .timeout(Duration::from_secs(60))
                .run();
            assert_ne!(unreduced.code, 150, "{name}/{tier}: refusal fixture must parse cleanly:\n{}", unreduced.text());
            assert_eq!(
                default.code,
                unreduced.code,
                "{name}/{tier}: exit code mismatch:\nDEFAULT:\n{}\nUNREDUCED:\n{}",
                default.text(),
                unreduced.text()
            );
            assert!(!default.stdout.contains("(symmetry-reduced)"), "{name}/{tier}: must refuse automatic symmetry:\n{}", default.text());
        }
    }
}

#[test]
fn erasure_preserves_recursive_fold_domain_and_native_literal_operator_verdicts() {
    let cases: &[(&str, &str, &str, i32)] = &[
        (
            "FoldDomain",
            r#"---- MODULE FoldDomain ----
EXTENDS Integers
VARIABLES x, tick, audit
Read ==
  LET g[S \in SUBSET (IF tick < 2 THEN {1} ELSE {})] ==
        IF S = {} THEN 0
        ELSE LET k == CHOOSE y \in S : TRUE
             IN k + g[S \ {k}]
  IN g[{1}]
Init == x = 0 /\ tick = 0 /\ audit = 0
Next == x' = x /\ tick' = (IF tick < 2 THEN tick + 1 ELSE tick)
        /\ audit' = Read
Inv == x = 0
====
"#,
            "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n",
            75,
        ),
        (
            "ObservedDomain",
            r#"---- MODULE ObservedDomain ----
EXTENDS Integers
VARIABLES x, tick, audit
Read ==
  LET g[S \in SUBSET (IF tick < 2 THEN {1} ELSE {})] ==
        IF S = {} THEN 0
        ELSE LET k == CHOOSE y \in S : TRUE
             IN k + g[S \ {k}]
  IN g[{1}]
Init == x = 0 /\ tick = 0 /\ audit = 0
Next == x' = x /\ tick' = (IF tick < 2 THEN tick + 1 ELSE tick)
        /\ audit' = 0
Inv == x = 0 /\ Read = 1
====
"#,
            "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n",
            76,
        ),
        (
            "RecFnOutOfStaticDomain",
            r#"---- MODULE RecFnOutOfStaticDomain ----
EXTENDS Integers, SequencesExt, FiniteSets
VARIABLES live, ghost
G[S \in SUBSET {1}] ==
  IF S = {} THEN 0 ELSE LET x == CHOOSE t \in S : TRUE IN x + G[S \ {x}]

Init == /\ live = 0 /\ ghost = 0
Next == /\ UNCHANGED live /\ ghost' = IF ghost = 0 THEN 1 ELSE G[{2}]
Inv == live = 0
====
"#,
            "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n",
            75,
        ),
        (
            "RecFnDynamicInvariantDomain",
            r#"---- MODULE RecFnDynamicInvariantDomain ----
EXTENDS Integers, SequencesExt, FiniteSets
VARIABLES live, ghost
G[S \in SUBSET (IF ghost < 2 THEN {1} ELSE {})] ==
  IF S = {} THEN 0 ELSE LET x == CHOOSE t \in S : TRUE IN x + G[S \ {x}]

Init == /\ live = 0 /\ ghost = 0
Next == /\ UNCHANGED live /\ ghost' = IF ghost < 2 THEN ghost + 1 ELSE 2
Inv == live = 0 /\ G[{1}] = 1
====
"#,
            "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n",
            76,
        ),
        (
            "NativeLiteralFoldLeft",
            r#"---- MODULE NativeLiteralFoldLeft ----
EXTENDS Integers, SequencesExt, FiniteSets
VARIABLES live, ghost

Init == /\ live = 0 /\ ghost = 0
Next == /\ UNCHANGED live /\ ghost' = IF ghost = 0 THEN 1 ELSE FoldLeft(LAMBDA a, b : 2, 0, <<1>>)
Inv == live = 0
====
"#,
            "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n",
            255,
        ),
        (
            "NativeLiteralFoldLeftEmptySeq",
            r#"---- MODULE NativeLiteralFoldLeftEmptySeq ----
EXTENDS Integers, SequencesExt
VARIABLES live, ghost
ConstStr(a, b) == "x"
Init == /\ live = 0 /\ ghost = ""
Next == /\ UNCHANGED live /\ ghost' = IF ghost = "" THEN "ok" ELSE FoldSeq(ConstStr, "", <<>>)
Inv == live = 0
====
"#,
            "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n",
            255,
        ),
    ];

    for (name, spec, cfg, expected_code) in cases {
        let dir = tlx_testkit::TempDir::with_spec(&format!("erasure-fold-{name}"), spec, cfg);
        let tla = format!("{name}.tla");
        for tier in ["-interp", "-compile"] {
            let unreduced = tlx_testkit::tlx_default!()
                .check(&tla)
                .args([tier, "-noautosymmetry", "-workers", "1", "-maxmem", "32"])
                .dir(&dir)
                .timeout(Duration::from_secs(60))
                .run();
            assert_eq!(unreduced.code, *expected_code, "{name}/{tier} unreduced:\n{}", unreduced.text());

            let optimized = tlx_testkit::tlx_default!()
                .check(&tla)
                .args([tier, "-optimize", "-noautosymmetry", "-workers", "1", "-maxmem", "32"])
                .env("TLX_PROOF_DIR", dir.join(format!("proofs-{tier}")))
                .dir(&dir)
                .timeout(Duration::from_secs(60))
                .run();
            assert_eq!(
                optimized.code,
                unreduced.code,
                "{name}/{tier}: -optimize verdict must match unreduced:\nOPTIMIZED:\n{}\nUNREDUCED:\n{}",
                optimized.text(),
                unreduced.text()
            );
        }
    }
}

const PAXOS_COMMIT_MAX_SPEC: &str = r#"---- MODULE PaxosCommitMax ----
EXTENDS Integers, FiniteSets

CONSTANTS RM, Acceptor, Majority, Ballot
VARIABLES rmState, aState, msgs

Message ==
  [type : {"phase1a"}, ins : RM, bal : Ballot \ {0}]
  \cup
  [type : {"phase1b"}, ins : RM, mbal : Ballot \cup {-1},
   mval : {"prepared", "aborted", "none"}, bal : Ballot, acc : Acceptor]
  \cup
  [type : {"phase2a"}, ins : RM, bal : Ballot, val : {"prepared", "aborted"}]
  \cup
  [type : {"phase2b"}, acc : Acceptor, ins : RM, bal : Ballot,
   val : {"prepared", "aborted"}]
  \cup
  [type : {"Commit", "Abort"}]

Maximum(S) ==
  LET Max[T \in SUBSET S] ==
        IF T = {} THEN -1
                  ELSE LET n == CHOOSE n \in T : TRUE
                           rmax == Max[T \ {n}]
                       IN IF n >= rmax THEN n ELSE rmax
  IN Max[S]

Init ==
  /\ rmState = [rm \in RM |-> "working"]
  /\ aState = [ins \in RM |-> [acc \in Acceptor |-> [mbal |-> -1, mval |-> "none", bal |-> -1]]]
  /\ msgs = {}

Send(m) == msgs' = msgs \cup {m}

RMPrepare(rm) ==
  /\ rmState[rm] = "working"
  /\ rmState' = [rmState EXCEPT ![rm] = "prepared"]
  /\ Send([type |-> "phase2a", ins |-> rm, bal |-> 0, val |-> "prepared"])
  /\ UNCHANGED aState

Phase1a(rm, b) ==
  /\ b \in Ballot \ {0}
  /\ Send([type |-> "phase1a", ins |-> rm, bal |-> b])
  /\ UNCHANGED <<rmState, aState>>

Phase1b(acc) ==
  \E m \in msgs :
    /\ m.type = "phase1a"
    /\ aState[m.ins][acc].bal < m.bal
    /\ aState' = [aState EXCEPT ![m.ins][acc].bal = m.bal]
    /\ Send([type |-> "phase1b", ins |-> m.ins,
             mbal |-> aState[m.ins][acc].mbal,
             mval |-> aState[m.ins][acc].mval,
             bal |-> m.bal, acc |-> acc])
    /\ UNCHANGED rmState

Phase2a(rm, b) ==
  /\ b \in Ballot \ {0}
  /\ ~ \E m \in msgs : (m.type = "phase2a") /\ (m.bal = b) /\ (m.ins = rm)
  /\ \E Q \in Majority :
       LET S == {m \in msgs : /\ m.type = "phase1b"
                              /\ m.ins = rm
                              /\ m.bal = b
                              /\ m.acc \in Q}
       IN /\ \A a \in Q : \E m \in S : m.acc = a
          /\ LET maxbal == Maximum({m.mbal : m \in S})
             IN \E v \in {"prepared", "aborted"} :
                  /\ (maxbal = -1 => v = "aborted")
                  /\ (maxbal # -1 => \E m \in S : m.mbal = maxbal /\ m.mval = v)
                  /\ Send([type |-> "phase2a", ins |-> rm, bal |-> b, val |-> v])
  /\ UNCHANGED <<rmState, aState>>

Phase2b(acc) ==
  \E m \in msgs :
    /\ m.type = "phase2a"
    /\ aState[m.ins][acc].bal <= m.bal
    /\ aState' = [aState EXCEPT ![m.ins][acc].mbal = m.bal,
                                ![m.ins][acc].mval = m.val,
                                ![m.ins][acc].bal = m.bal]
    /\ Send([type |-> "phase2b", acc |-> acc, ins |-> m.ins, bal |-> m.bal, val |-> m.val])
    /\ UNCHANGED rmState

Decide ==
  \/ /\ \A rm \in RM :
          \E b \in Ballot, Q \in Majority :
            \A a \in Q : [type |-> "phase2b", acc |-> a, ins |-> rm, bal |-> b, val |-> "prepared"] \in msgs
     /\ Send([type |-> "Commit"])
     /\ UNCHANGED <<rmState, aState>>
  \/ /\ \E rm \in RM, b \in Ballot, Q \in Majority :
          \A a \in Q : [type |-> "phase2b", acc |-> a, ins |-> rm, bal |-> b, val |-> "aborted"] \in msgs
     /\ Send([type |-> "Abort"])
     /\ UNCHANGED <<rmState, aState>>

Next ==
  \/ \E rm \in RM : RMPrepare(rm)
  \/ \E rm \in RM, b \in Ballot : Phase1a(rm, b) \/ Phase2a(rm, b)
  \/ \E acc \in Acceptor : Phase1b(acc) \/ Phase2b(acc)
  \/ Decide

TypeOK ==
  /\ rmState \in [RM -> {"working", "prepared"}]
  /\ aState \in [RM -> [Acceptor -> [mbal : Ballot \cup {-1}, mval : {"prepared", "aborted", "none"}, bal : Ballot \cup {-1}]]]
  /\ msgs \subseteq Message

Consistent ==
  ~([type |-> "Commit"] \in msgs /\ [type |-> "Abort"] \in msgs)
====
"#;

fn assert_paxos_commit_max_symmetry(
    tag: &str,
    cfg: &str,
    expected_unreduced: u64,
    expected_reduced: u64,
    workers: &str,
    extra_env: &[(&str, &str)],
    verify_lean: bool,
) {
    let dir = tlx_testkit::TempDir::with_spec(tag, PAXOS_COMMIT_MAX_SPEC, cfg);

    let unreduced = tlx_testkit::tlx_default!()
        .check("PaxosCommitMax.tla")
        .args(["-compile", "-noautosymmetry", "-workers", "2"])
        .env("TLX_CACHE", dir.join("cache-unred"))
        .dir(&dir)
        .timeout(Duration::from_secs(120))
        .run();
    assert_eq!(unreduced.code, 0, "unreduced failed:\n{}", unreduced.text());

    let extract_distinct = |stdout: &str| -> u64 {
        stdout
            .lines()
            .find_map(|l| {
                let (_, rest) = l.split_once("states generated, ")?;
                rest.split_whitespace().next()?.parse::<u64>().ok()
            })
            .unwrap_or_else(|| panic!("missing distinct state count in:\n{stdout}"))
    };
    let unreduced_distinct = extract_distinct(&unreduced.stdout);
    assert_eq!(unreduced_distinct, expected_unreduced, "unexpected unreduced distinct state count:\n{}", unreduced.text());

    for (idx, (tier, args, env)) in [
        ("interpreter", &["-interp"][..], &[][..]),
        ("C backend", &["-compile"][..], &[("TLX_PRERUN_REUSE", "0"), ("TLX_JIT", "0"), ("TLX_NATIVE_SYNC", "1")][..]),
    ]
    .iter()
    .enumerate()
    {
        let proof_dir = dir.join(format!("proofs-{idx}"));
        let cache_dir = dir.join(format!("cache-{idx}"));
        let run = tlx_testkit::tlx_default!()
            .check("PaxosCommitMax.tla")
            .args(["-workers", workers])
            .args(*args)
            .envs(env.iter().copied())
            .envs(extra_env.iter().copied())
            .env("TLX_PROOF_DIR", &proof_dir)
            .env("TLX_CACHE", &cache_dir)
            .dir(&dir)
            .timeout(Duration::from_secs(120))
            .run();
        assert_eq!(run.code, 0, "{tier}: {}", run.text());
        assert!(run.stdout.contains("Permutations(RM) x Permutations(Acceptor)"), "{tier}: {}", run.text());
        assert!(run.stdout.contains("certificate generated"), "{tier}: {}", run.text());
        assert!(run.stdout.contains("(symmetry-reduced)"), "{tier}: {}", run.text());
        let reduced_distinct = extract_distinct(&run.stdout);
        assert_eq!(
            reduced_distinct, expected_reduced,
            "{tier}: expected exact Permutations(RM) x Permutations(Acceptor) quotient size (got {reduced_distinct} vs unreduced {unreduced_distinct})"
        );
        let lean = read_single_lean(&proof_dir);
        let gen = lean.split("namespace TlxOptimization.GeneratedEquivSymmetry").nth(1).expect("GeneratedEquivSymmetry");
        assert!(gen.contains("ACOp.intMax"), "{tier}: expected ACOp.intMax in certificate");
        if verify_lean && idx == 0 {
            tlx_testkit::lean::verify_standalone_if_available(
                tag,
                &lean,
                &["certificate", "optimization_correct", "specification_correct", "counterexample_lifts", "deadlock_preserved"],
            );
        }
    }
}

#[test]
fn paxos_commit_maximum_certifies_product_symmetry_and_verifies_lean() {
    // Full RM=2 / Acceptor=3 / 3-quorum config exercises non-abelian S_2 x S_3 product symmetry
    // and Lean verification. Sample symmetry-paranoid checks here so opt-level=1 CI stays well
    // below the 120s per-command deadline; exhaustive per-state TLX_PARANOID + TLX_SYMMETRY_PARANOID
    // cross-checking runs in `paxos_commit_maximum_paranoid_cross_check_across_tiers`.
    let cfg = "\
CONSTANTS
  RM = {r1, r2}
  Acceptor = {a1, a2, a3}
  Majority = {{a1, a2}, {a1, a3}, {a2, a3}}
  Ballot = {0, 1}
INIT Init
NEXT Next
INVARIANTS
  TypeOK
  Consistent
CHECK_DEADLOCK FALSE
";
    assert_paxos_commit_max_symmetry("paxos-commit-max", cfg, 235_329, 21_646, "2", &[("TLX_SYMMETRY_PARANOID", "100")], true);
}

#[test]
fn paxos_commit_maximum_paranoid_cross_check_across_tiers() {
    let cfg = "\
CONSTANTS
  RM = {r1, r2}
  Acceptor = {a1, a2}
  Majority = {{a1, a2}}
  Ballot = {0, 1}
INIT Init
NEXT Next
INVARIANTS
  TypeOK
  Consistent
CHECK_DEADLOCK FALSE
";
    assert_paxos_commit_max_symmetry(
        "paxos-commit-max-paranoid",
        cfg,
        2_322,
        686,
        "1",
        &[("TLX_PARANOID", "1"), ("TLX_SYMMETRY_PARANOID", "1")],
        false,
    );
}

#[test]
fn int_max_min_fold_builtins_and_bags_certify_across_all_tiers() {
    let spec = r#"---- MODULE ExtremaFolds ----
EXTENDS Integers, FiniteSets, Functions, FiniteSetsExt, Folds, Bags, BagsExt

CONSTANT Node
VARIABLES val, bag

Max2(a, b) == IF a >= b THEN a ELSE b
Min2(a, b) == IF a <= b THEN a ELSE b

Init ==
  /\ val = [n \in Node |-> 0]
  /\ bag = SetToBag({0, 1})

Next ==
  \E n \in Node :
    /\ val[n] < 2
    /\ BagCardinality(bag) < 8
    /\ val' = [val EXCEPT ![n] = @ + 1]
    /\ bag' = bag (+) SetToBag({val[n] + 1})

Inv ==
  /\ FoldSet(LAMBDA p, q : IF p >= q THEN p ELSE q, -1, {val[n] : n \in Node}) <= 2
  /\ FoldSet(LAMBDA p, q : IF p <= q THEN p ELSE q, 10, {val[n] : n \in Node}) >= 0
  /\ FoldFunction(Max2, -1, val) <= 2
  /\ FoldFunction(Min2, 10, val) >= 0
  /\ FoldFunctionOnSet(LAMBDA p, q : IF p > q THEN p ELSE q, -1, val, Node) = FoldFunction(Max2, -1, val)
  /\ FoldFunctionOnSet(LAMBDA p, q : IF p < q THEN p ELSE q, 10, val, Node) = FoldFunction(Min2, 10, val)
  /\ MapThenFoldSet(LAMBDA p, q : IF p >= q THEN p ELSE q, -1, LAMBDA x : val[x], LAMBDA s : CHOOSE y \in s : TRUE, Node) = FoldFunction(Max2, -1, val)
  /\ MapThenFoldSet(LAMBDA p, q : IF p <= q THEN p ELSE q, 10, LAMBDA x : val[x], LAMBDA s : CHOOSE y \in s : TRUE, Node) = FoldFunction(Min2, 10, val)
  /\ FoldBag(LAMBDA p, q : IF p >= q THEN p ELSE q, -1, bag) <= 2
  /\ FoldBag(LAMBDA p, q : IF p <= q THEN p ELSE q, 10, bag) >= 0
====
"#;
    let cfg = "CONSTANT Node = {n1, n2, n3}\nINIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";
    let dir = tlx_testkit::TempDir::with_spec("extrema-folds-builtins", spec, cfg);

    let unreduced = tlx_testkit::tlx_default!()
        .check("ExtremaFolds.tla")
        .args(["-interp", "-noautosymmetry", "-workers", "1"])
        .dir(&dir)
        .timeout(Duration::from_secs(120))
        .run();
    assert_eq!(unreduced.code, 0, "{}", unreduced.text());

    for (idx, (tier, args, env)) in ALL_TIERS.iter().enumerate() {
        let proof_dir = dir.join(format!("proofs-{idx}"));
        let cache_dir = dir.join(format!("cache-{idx}"));
        let run = tlx_testkit::tlx_default!()
            .check("ExtremaFolds.tla")
            .args(["-workers", "1"])
            .args(*args)
            .envs(env.iter().copied())
            .env("TLX_PARANOID", "1")
            .env("TLX_SYMMETRY_PARANOID", "1")
            .env("TLX_PROOF_DIR", &proof_dir)
            .env("TLX_CACHE", &cache_dir)
            .dir(&dir)
            .timeout(Duration::from_secs(120))
            .run();
        assert_eq!(run.code, 0, "{tier}: {}", run.text());
        assert!(run.stdout.contains("Permutations(Node)"), "{tier}: {}", run.text());
        assert!(run.stdout.contains("(symmetry-reduced)"), "{tier}: {}", run.text());
        let lean = read_single_lean(&proof_dir);
        let gen = lean.split("namespace TlxOptimization.GeneratedEquivSymmetry").nth(1).expect("GeneratedEquivSymmetry");
        assert!(gen.contains("ACOp.intMax"), "{tier}: expected ACOp.intMax");
        assert!(gen.contains("ACOp.intMin"), "{tier}: expected ACOp.intMin");
        if idx == 0 {
            tlx_testkit::lean::verify_standalone_if_available(
                "extrema-folds-builtins",
                &lean,
                &["certificate", "optimization_correct", "specification_correct", "counterexample_lifts", "deadlock_preserved"],
            );
        }
    }
}

#[test]
fn int_max_min_and_multi_let_syntactic_perturbation_invariance() {
    let cases: &[(&str, &str, &str, &str, &str)] = &[
        (
            "max_ge_2let",
            "0..2",
            "Agg(S) == LET M[T \\in SUBSET S] == IF T = {} THEN -1 ELSE LET n == CHOOSE y \\in T : TRUE\n rmax == M[T \\ {n}] IN IF n >= rmax THEN n ELSE rmax IN M[S]",
            "Agg({val[n] : n \\in Node}) <= 2",
            "ACOp.intMax",
        ),
        (
            "max_gt_2let",
            "0..2",
            "Agg(S) == LET M[T \\in SUBSET S] == IF T = {} THEN -1 ELSE LET n == CHOOSE y \\in T : TRUE\n rmax == M[T \\ {n}] IN IF n > rmax THEN n ELSE rmax IN M[S]",
            "Agg({val[n] : n \\in Node}) <= 2",
            "ACOp.intMax",
        ),
        (
            "max_le_swapped_2let",
            "1..3",
            "Agg(S) == LET M[T \\in SUBSET S] == IF T = {} THEN 0 ELSE LET n == CHOOSE y \\in T : TRUE\n rmax == M[T \\ {n}] IN IF rmax <= n THEN n ELSE rmax IN M[S]",
            "Agg({val[n] : n \\in Node}) <= 3",
            "ACOp.intMax",
        ),
        (
            "max_lt_swapped_branches_2let",
            "0..2",
            "Agg(S) == LET M[T \\in SUBSET S] == IF T = {} THEN -1 ELSE LET n == CHOOSE y \\in T : TRUE\n rmax == M[T \\ {n}] IN IF n < rmax THEN rmax ELSE n IN M[S]",
            "Agg({val[n] : n \\in Node}) <= 2",
            "ACOp.intMax",
        ),
        (
            "max_not_lt_2let",
            "0..2",
            "Agg(S) == LET M[T \\in SUBSET S] == IF T = {} THEN -1 ELSE LET n == CHOOSE y \\in T : TRUE\n rmax == M[T \\ {n}] IN IF ~(n < rmax) THEN n ELSE rmax IN M[S]",
            "Agg({val[n] : n \\in Node}) <= 2",
            "ACOp.intMax",
        ),
        (
            "min_le_2let",
            "0..2",
            "Agg(S) == LET M[T \\in SUBSET S] == IF T = {} THEN 100 ELSE LET n == CHOOSE y \\in T : TRUE\n rmin == M[T \\ {n}] IN IF n <= rmin THEN n ELSE rmin IN M[S]",
            "Agg({val[n] : n \\in Node}) >= 0",
            "ACOp.intMin",
        ),
        (
            "min_lt_2let",
            "1..3",
            "Agg(S) == LET M[T \\in SUBSET S] == IF T = {} THEN 100 ELSE LET n == CHOOSE y \\in T : TRUE\n rmin == M[T \\ {n}] IN IF n < rmin THEN n ELSE rmin IN M[S]",
            "Agg({val[n] : n \\in Node}) >= 1",
            "ACOp.intMin",
        ),
        (
            "min_ge_swapped_2let",
            "0..2",
            "Agg(S) == LET M[T \\in SUBSET S] == IF T = {} THEN 100 ELSE LET n == CHOOSE y \\in T : TRUE\n rmin == M[T \\ {n}] IN IF rmin >= n THEN n ELSE rmin IN M[S]",
            "Agg({val[n] : n \\in Node}) >= 0",
            "ACOp.intMin",
        ),
        (
            "min_gt_swapped_branches_2let",
            "0..2",
            "Agg(S) == LET M[T \\in SUBSET S] == IF T = {} THEN 100 ELSE LET n == CHOOSE y \\in T : TRUE\n rmin == M[T \\ {n}] IN IF n > rmin THEN rmin ELSE n IN M[S]",
            "Agg({val[n] : n \\in Node}) >= 0",
            "ACOp.intMin",
        ),
        (
            "max_1let_direct_rec_call",
            "0..2",
            "Agg(S) == LET M[T \\in SUBSET S] == IF T = {} THEN -1 ELSE LET x == CHOOSE y \\in T : TRUE IN IF val[x] >= M[T \\ {x}] THEN val[x] ELSE M[T \\ {x}] IN M[S]",
            "Agg(Node) <= 2",
            "ACOp.intMax",
        ),
        (
            "max_3let_with_helper_binding",
            "0..2",
            "Weight(x) == val[x] + 1\nAgg(S) == LET M[T \\in SUBSET S] == IF T = {} THEN 0 ELSE LET x == CHOOSE y \\in T : TRUE\n mapped == Weight(x)\n rmax == M[T \\ {x}] IN IF mapped >= rmax THEN mapped ELSE rmax IN M[S]",
            "Agg(Node) <= 3",
            "ACOp.intMax",
        ),
        (
            "max_recursive_op_extra_param",
            "0..2",
            "RECURSIVE MaxOp(_, _)\nMaxOp(k, T) == IF T = {} THEN k ELSE LET x == CHOOSE y \\in T : TRUE\n w == val[x]\n r == MaxOp(k, T \\ {x}) IN IF w >= r THEN w ELSE r",
            "MaxOp(-1, Node) <= 2",
            "ACOp.intMax",
        ),
        (
            "max_helper_op_call_in_let",
            "0..2",
            "Max2(a, b) == IF a >= b THEN a ELSE b\nAgg(S) == LET M[T \\in SUBSET S] == IF T = {} THEN -1 ELSE LET n == CHOOSE y \\in T : TRUE\n rmax == M[T \\ {n}] IN Max2(n, rmax) IN M[S]",
            "Agg({val[n] : n \\in Node}) <= 2",
            "ACOp.intMax",
        ),
        (
            "bool_and_multi_let_rec_op",
            "0..2",
            "RECURSIVE AllOk(_)\nAllOk(T) == IF T = {} THEN TRUE ELSE LET x == CHOOSE y \\in T : TRUE\n ok == val[x] <= 2\n rest == AllOk(T \\ {x}) IN ok /\\ rest",
            "AllOk(Node)",
            "ACOp.boolAnd",
        ),
        (
            "bool_or_multi_let_rec_fn",
            "0..2",
            "AnyOk(S) == LET F[T \\in SUBSET S] == IF T = {} THEN FALSE ELSE LET x == CHOOSE y \\in T : TRUE\n rest == F[T \\ {x}] IN (val[x] >= 0) \\/ rest IN F[S]",
            "AnyOk(Node)",
            "ACOp.boolOr",
        ),
    ];

    for (name, range, def_src, inv_src, expected_ctor) in cases {
        let init_val = range.split("..").next().unwrap();
        let max_val = range.split("..").nth(1).unwrap();
        let spec = format!(
            "---- MODULE Perturb ----\n\
             EXTENDS Integers, FiniteSets\n\
             CONSTANT Node\n\
             VARIABLE val\n\
             {def_src}\n\
             Init == val = [n \\in Node |-> {init_val}]\n\
             Next == \\E n \\in Node : val[n] < {max_val} /\\ val' = [val EXCEPT ![n] = @ + 1]\n\
             Inv == {inv_src}\n\
             ====\n"
        );
        let cfg = "CONSTANT Node = {n1, n2, n3}\nINIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";
        let dir = tlx_testkit::TempDir::with_spec(&format!("perturb-{name}"), &spec, cfg);
        let proof_dir = dir.join("proofs");
        let run = tlx_testkit::tlx_default!()
            .check("Perturb.tla")
            .args(["-interp", "-workers", "1"])
            .env("TLX_SYMMETRY_PARANOID", "1")
            .env("TLX_PROOF_DIR", &proof_dir)
            .dir(&dir)
            .timeout(Duration::from_secs(60))
            .run();
        assert_eq!(run.code, 0, "{name}: {}", run.text());
        assert!(run.stdout.contains("Permutations(Node)"), "{name}: expected Permutations(Node):\n{}", run.text());
        assert!(run.stdout.contains("10 distinct states found, 0 states left on queue (symmetry-reduced)."), "{name}: {}", run.text());
        let lean = read_single_lean(&proof_dir);
        let gen = lean.split("namespace TlxOptimization.GeneratedEquivSymmetry").nth(1).expect("GeneratedEquivSymmetry");
        assert!(gen.contains(expected_ctor), "{name}: expected `{expected_ctor}` in generated Lean");
        assert!(!lean.contains("sorry"), "{name}: generated Lean contains sorry");
    }
}

#[test]
fn int_max_min_and_multi_let_negative_soundness_and_totality_refusals() {
    let cases: &[(&str, &str, &str)] = &[
        (
            "asymmetric_conditional_then_plus_one",
            "VARIABLE val\n\
             BadMax(S) == LET M[T \\in SUBSET S] == IF T = {} THEN 0 ELSE LET n == CHOOSE y \\in T : TRUE\n rmax == M[T \\ {n}] IN IF n >= rmax THEN n + 1 ELSE rmax IN M[S]\n\
             Init == val \\in {[n \\in Node |-> IF n = r THEN 2 ELSE 1] : r \\in Node}\n\
             Next == UNCHANGED val\n\
             Inv == BadMax({val[n] : n \\in Node}) <= 10",
            "CONSTANT Node = {n1, n2, n3}\nINIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n",
        ),
        (
            "let_helper_mentions_remaining_set",
            "VARIABLE val\n\
             BadHelper(S) == LET M[T \\in SUBSET S] == IF T = {} THEN 0 ELSE LET n == CHOOSE y \\in T : TRUE\n k == Cardinality(T)\n rmax == M[T \\ {n}] IN IF val[n] + k >= rmax THEN val[n] + k ELSE rmax IN M[S]\n\
             Init == val \\in {[n \\in Node |-> IF n = r THEN 2 ELSE 1] : r \\in Node}\n\
             Next == UNCHANGED val\n\
             Inv == BadHelper(Node) <= 10",
            "CONSTANT Node = {n1, n2, n3}\nINIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n",
        ),
        (
            "term_references_rec_def",
            "VARIABLE val\n\
             BadRecTerm(S) == LET M[T \\in SUBSET S] == IF T = {} THEN 0 ELSE LET n == CHOOSE y \\in T : TRUE\n rmax == M[T \\ {n}]\n bad == val[n] + rmax IN IF bad >= rmax THEN bad ELSE rmax IN M[S]\n\
             Init == val \\in {[n \\in Node |-> IF n = r THEN 2 ELSE 1] : r \\in Node}\n\
             Next == UNCHANGED val\n\
             Inv == BadRecTerm(Node) <= 10",
            "CONSTANT Node = {n1, n2, n3}\nINIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n",
        ),
        (
            "subset_domain_overflow_card_31",
            "VARIABLE val\n\
             BigMax(S) == LET M[T \\in SUBSET S] == IF T = {} THEN -1 ELSE LET n == CHOOSE y \\in T : TRUE\n rmax == M[T \\ {n}] IN IF n >= rmax THEN n ELSE rmax IN M[S]\n\
             Init == val \\in {[n \\in Node |-> IF n = r THEN 1 ELSE 0] : r \\in Node}\n\
             Next == UNCHANGED val\n\
             Inv == BigMax(1..31) = 31",
            "CONSTANT Node = {n1, n2, n3}\nINIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n",
        ),
        (
            "int_scalarset_max_order_dependent",
            "VARIABLE s\n\
             MaxSet(S) == LET M[T \\in SUBSET S] == IF T = {} THEN 0 ELSE LET n == CHOOSE y \\in T : TRUE\n rmax == M[T \\ {n}] IN IF n >= rmax THEN n ELSE rmax IN M[S]\n\
             Init == s \\in {{x} : x \\in Node}\n\
             Next == UNCHANGED s\n\
             Inv == MaxSet(s) <= 3",
            "CONSTANT Node = {1, 2, 3}\nINIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n",
        ),
    ];

    for (name, body, cfg) in cases {
        let spec = format!("---- MODULE NegExtrema ----\nEXTENDS Integers, FiniteSets\nCONSTANT Node\n{body}\n====\n");
        let dir = tlx_testkit::TempDir::with_spec(&format!("neg-extrema-{name}"), &spec, cfg);
        let unreduced = tlx_testkit::tlx_default!()
            .check("NegExtrema.tla")
            .args(["-interp", "-noautosymmetry", "-workers", "1"])
            .dir(&dir)
            .timeout(Duration::from_secs(60))
            .run();
        let default = tlx_testkit::tlx_default!()
            .check("NegExtrema.tla")
            .args(["-interp", "-workers", "1"])
            .env("TLX_PROOF_DIR", dir.join("proofs"))
            .dir(&dir)
            .timeout(Duration::from_secs(60))
            .run();
        assert_ne!(unreduced.code, 150, "{name}: fixture must parse cleanly:\n{}", unreduced.text());
        assert_eq!(default.code, unreduced.code, "{name}: exit mismatch:\nDEFAULT:\n{}\nUNREDUCED:\n{}", default.text(), unreduced.text());
        assert!(!default.stdout.contains("(symmetry-reduced)"), "{name}: must refuse automatic symmetry:\n{}", default.text());
    }
}

#[test]
fn prime_mismatch_in_extrema_fold_preserves_violation_verdict() {
    let cases: &[(&str, &str)] = &[
        (
            "def_prime_mismatch",
            r#"---- MODULE PrimeFold ----
EXTENDS Integers
CONSTANT Node
VARIABLES score, plan, result
Weights == score
RECURSIVE Agg(_)
Agg(T) == IF T = {} THEN 0 ELSE LET x == CHOOSE n \in T : TRUE
                                    r == Agg(T \ {x})
                                IN IF Weights[x] >= r THEN Weights'[x] ELSE r
Init == /\ score = [n \in Node |-> 1]
        /\ plan \in {[n \in Node |-> IF n = a THEN 2 ELSE 3] : a \in Node}
        /\ result = 0
Next == /\ result = 0
        /\ score' = plan
        /\ result' = Agg(Node)
        /\ UNCHANGED plan
Inv == result # 2
====
"#,
        ),
        (
            "param_prime_mismatch",
            r#"---- MODULE PrimeFold ----
EXTENDS Integers
CONSTANT Node
VARIABLES score, plan, result
Agg(f, S) ==
  LET Max[T \in SUBSET S] ==
        IF T = {} THEN 0
                  ELSE LET x == CHOOSE n \in T : TRUE
                           r == Max[T \ {x}]
                       IN IF f[x] >= r THEN f'[x] ELSE r
  IN Max[S]
Init == /\ score = [n \in Node |-> 1]
        /\ plan \in {[n \in Node |-> IF n = a THEN 2 ELSE 3] : a \in Node}
        /\ result = 0
Next == /\ result = 0
        /\ score' = plan
        /\ result' = Agg(score, Node)
        /\ UNCHANGED plan
Inv == result # 2
====
"#,
        ),
    ];
    let cfg = "CONSTANT Node = {n1, n2}\nINIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";

    for (name, spec) in cases {
        let dir = tlx_testkit::TempDir::with_spec(&format!("prime-fold-{name}"), spec, cfg);
        for tier in ["-interp", "-compile"] {
            let unreduced = tlx_testkit::tlx_default!()
                .check("PrimeFold.tla")
                .args([tier, "-noautosymmetry", "-workers", "1"])
                .dir(&dir)
                .timeout(Duration::from_secs(60))
                .run();
            let default = tlx_testkit::tlx_default!()
                .check("PrimeFold.tla")
                .args([tier, "-workers", "1"])
                .env("TLX_SYMMETRY_PARANOID", "1")
                .env("TLX_PROOF_DIR", dir.join(format!("proofs-{tier}")))
                .dir(&dir)
                .timeout(Duration::from_secs(60))
                .run();
            assert_eq!(unreduced.code, 12, "{name}/{tier} unreduced must violate Inv:\n{}", unreduced.text());
            assert_eq!(default.code, 12, "{name}/{tier} default must match Inv violation:\n{}", default.text());
            assert!(default.stdout.contains("Invariant Inv is violated"), "{name}/{tier}:\n{}", default.text());
            assert!(default.stdout.contains("result = 2"), "{name}/{tier}:\n{}", default.text());
            assert!(!default.stdout.contains("(symmetry-reduced)"), "{name}/{tier}: must refuse symmetry:\n{}", default.text());
        }
    }
}
