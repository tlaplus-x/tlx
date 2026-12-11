//! Minimized end-to-end `tlx check` regressions for the four findings that the
//! external FuzzTLA campaign reported against tlx (upstream `#467`, `#471`,
//! `#473` and `#474`):
//!
//! - `#467`: nested folds whose innermost operator fails must report the error
//!   after one evaluation instead of re-evaluating the chain per fold step,
//!   including under a primed expression, an `ENABLED` shift and an `A \cdot B`
//!   right-hand side;
//! - `#471`: an action-level function application (`[x \in S |-> ...][a]`)
//!   checks domain membership, binder arity and tuple destructuring, both in
//!   `Next` and under `ENABLED`, and counts its branches under `-tlc`;
//! - `#473`: `IsFiniteSet` of a set literal holding functions over an infinite
//!   domain (and of symmetric `\cup` / heterogeneous literals) must stay lazy,
//!   while `Cardinality` and `ToString` keep refusing to normalize it;
//! - `#474`: a wide-value linear chain completes with the same results in the
//!   interpreter (also under `-maxmem` pressure with `-spill always`) and in the
//!   compiled tiers.
//!
//! The exhaustive per-operator `#471` matrix (out-of-domain `DefKind::Fn`,
//! multi-binder forms, recursion and depth guards) lives next to the compiled
//! point bugs in `compile_point_bugs.rs`; this suite keeps the minimized
//! upstream reproductions and the reported shapes.

use std::time::Duration;

use crate::common::{check_backends, check_backends_within, BACKENDS_WITH_PARANOID};
use tlx_testkit::cli::counts;
use tlx_testkit::TempDir;

/// One run of the nested-fold chain must finish well inside this deadline; the
/// reported regression was exponential in the nesting depth (minutes here).
const FOLD_DEADLINE: Duration = Duration::from_secs(120);

const FOLD_PREAMBLE: &str = r#"EXTENDS Naturals, Sequences, FiniteSets
VARIABLES x, y
RECURSIVE ApaFoldSet(_, _, _)
ApaFoldSet(Op(_, _), v, S) ==
    IF S = {} THEN v
    ELSE LET w == CHOOSE e \in S : TRUE
         IN LET T == S \ {w}
            IN ApaFoldSet(Op, Op(v, w), T)
RECURSIVE ApaFoldSeqLeft(_, _, _)
ApaFoldSeqLeft(Op(_, _), v, s) ==
    IF s = <<>> THEN v
    ELSE ApaFoldSeqLeft(Op, Op(v, Head(s)), Tail(s))
"#;

/// The reported `#467` shape: `NESTED_FOLD_DEPTH` levels of
/// `ApaFoldSet`/`ApaFoldSeqLeft` over three elements, each level either
/// using or ignoring the accumulator, with a failing innermost step.
fn nested_fold_spec(name: &str, depth: usize, reads: &str, innermost: &str, tail: &str) -> String {
    let mut spec = format!("---- MODULE {name} ----\n{FOLD_PREAMBLE}");
    spec += &format!("P0(a, b) == IF {reads} THEN {innermost} ELSE a\n");
    for k in 1..=depth {
        let call =
            if k % 2 == 0 { format!("ApaFoldSet(P{}, 0, 1..3)", k - 1) } else { format!("ApaFoldSeqLeft(P{}, 0, <<1, 2, 3>>)", k - 1) };
        spec += &format!("P{k}(a, b) == IF {reads} /\\ {call} = 0 THEN a ELSE a\n");
    }
    spec += &format!("NestedFail == ApaFoldSet(P{depth}, 0, 1..3)\n");
    spec += tail;
    spec
}

const INIT_ZERO: &str = "Init == x = 0 /\\ y = 0\n";

#[test]
fn nested_failing_folds_stay_linear_in_every_action_context() {
    // A primed expression and an `A \cdot B` right-hand side fail with `1 \div 0`
    // in every tier (a general evaluation error). The assignments come first so
    // the primed reads see determined successor variables.
    let next_surfaces = [
        ("FoldPrimed", "Next == x' = 0 /\\ y' = 0 /\\ (NestedFail)' = 0"),
        ("FoldCompose", "Next == (x' = 0 /\\ y' = 0) \\cdot (NestedFail = 0 /\\ x' = 0 /\\ y' = 0)"),
    ];
    for (name, next) in next_surfaces {
        let spec = nested_fold_spec(name, 12, "x >= 0", "1 \\div 0", &format!("{INIT_ZERO}{next}\n====\n"));
        check_backends_within(
            &BACKENDS_WITH_PARANOID,
            name,
            &spec,
            "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n",
            &[],
            Some(FOLD_DEADLINE),
            (255, "The second argument of \\div is 0."),
        );
    }

    // The reported `Init` `ENABLED` shape fails while computing the initial
    // states (evaluation-error status 75, no state generated), so the probe
    // really is in Init.
    let init = nested_fold_spec(
        "FoldInitEnabled",
        12,
        "x >= 0",
        "1 \\div 0",
        "Init == x = 0 /\\ y = 0 /\\ ENABLED (x' = 1 /\\ NestedFail = 0)\nNext == x' = 0 /\\ y' = 0\n====\n",
    );
    check_backends_within(
        &BACKENDS_WITH_PARANOID,
        "FoldInitEnabled",
        &init,
        "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n",
        &[],
        Some(FOLD_DEADLINE),
        (75, "0 states generated, 0 distinct states found"),
    );
}

#[test]
fn nested_folds_with_primed_reads_stay_linear() {
    // Every level reads `x'` inside an action, which used to disable
    // call-by-need for the whole chain; the innermost step then fails on a
    // sequence index. This is TLC's evaluation-error status.
    let spec =
        nested_fold_spec("FoldActionPrime", 12, "x' = 1", "<<>>[1]", "Init == x = 0 /\\ y = 0\nNext == x' = 1 /\\ NestedFail = 0\n====\n");
    check_backends_within(
        &BACKENDS_WITH_PARANOID,
        "FoldActionPrime",
        &spec,
        "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n",
        &[],
        Some(FOLD_DEADLINE),
        (75, "which is out of bounds"),
    );
}

#[test]
fn action_fn_app_checks_domain_and_arity_in_next_enabled_and_counted_branches() {
    let next_cfg = "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n";
    let inv_cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";

    // Upstream `#471` reproduction: the domain of the applied action function
    // was never checked, so tlx silently took `x' = 2`.
    let ood_next = r#"---- MODULE FuzzTlaFnAppNext ----
VARIABLE x
Init == x = 0
Next == x = 0 /\ [i \in {1} |-> x' = i][2]
====
"#;
    check_backends(
        &BACKENDS_WITH_PARANOID,
        "FuzzTlaFnAppNext",
        ood_next,
        next_cfg,
        &[],
        75,
        "Attempted to apply function to argument 2, which is not in its domain.",
    );

    let ood_enabled = r#"---- MODULE FuzzTlaFnAppEnabled ----
VARIABLE x
Init == x = 0
Next == UNCHANGED x
Inv == ENABLED ([i \in {1} |-> x' = i][2])
====
"#;
    check_backends(
        &BACKENDS_WITH_PARANOID,
        "FuzzTlaFnAppEnabled",
        ood_enabled,
        inv_cfg,
        &[],
        75,
        "Attempted to apply function to argument 2, which is not in its domain.",
    );

    // A tuple binder that matches the argument's membership but not its length.
    let tuple_arity = r#"---- MODULE FuzzTlaFnAppTuple ----
VARIABLE x
Init == x = 0
Next == [<<a, b>> \in {<<1, 2, 3>>} |-> x' = a][<<1, 2, 3>>]
====
"#;
    check_backends(
        &BACKENDS_WITH_PARANOID,
        "FuzzTlaFnAppTuple",
        tuple_arity,
        next_cfg,
        &[],
        75,
        "A tuple binder of length 2 was bound to <<1, 2, 3>>",
    );

    // `-tlc` counts the branches of a non-assigning conjunct; the applied
    // function's out-of-domain argument must be an error there too instead of
    // one more counted path.
    let counted = r#"---- MODULE FuzzTlaFnAppCounted ----
VARIABLE x
Init == x = 0
Next == x' = 0 /\ [i \in {1} |-> (i = 1 \/ i = 2)][2]
====
"#;
    check_backends(
        &BACKENDS_WITH_PARANOID,
        "FuzzTlaFnAppCounted",
        counted,
        next_cfg,
        &["-tlc"],
        75,
        "Attempted to apply function to argument 2, which is not in its domain.",
    );
}

#[test]
fn is_finite_set_keeps_infinite_function_sets_lazy() {
    let cfg = "CONSTANTS m1 = m1\nINIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";
    // Upstream `#473` plus the audit extensions: a set literal holding
    // functions over `Int`, a symmetric `\cup` with a model value in both
    // orders (the documented pinned-oracle difference D-38), incomparable
    // atoms, oversized intervals and a cross product with the empty set. The
    // invariant requires `b` after every transition, so a `FALSE` union result
    // fails the run instead of passing on the last step.
    let spec = r#"---- MODULE FuzzTlaInfFinite ----
EXTENDS Integers, FiniteSets, TLC
CONSTANTS m1
VARIABLES b, step
Init == b = FALSE /\ step = 0
InfPair == {[i \in Int |-> 1], [i \in Int |-> 2]}
Next ==
  \/ step = 0 /\ step' = 1 /\ b' = IsFiniteSet(InfPair)
  \/ step = 1 /\ step' = 2 /\ b' = IsFiniteSet({m1} \cup InfPair)
  \/ step = 2 /\ step' = 3 /\ b' = IsFiniteSet(InfPair \cup {m1})
  \/ step = 3 /\ step' = 4 /\ b' = IsFiniteSet({1, "a"})
  \/ step = 4 /\ step' = 5 /\ b' = IsFiniteSet({1..2147483647, 0..2147483647})
  \/ step = 5 /\ step' = 6 /\ b' = IsFiniteSet(InfPair \X {})
  \/ step = 6 /\ step' = 7 /\ b' = (m1 \in ({m1} \cup InfPair))
  \/ step = 7 /\ step' = 8 /\ b' = IsFiniteSet({m1, [i \in Int |-> 1], [i \in Int |-> 2]})
Inv == step = 0 \/ b
====
"#;
    check_backends(&BACKENDS_WITH_PARANOID, "FuzzTlaInfFinite", spec, cfg, &["-tlc"], 0, "9 states generated, 9 distinct states found");
    // The default tiers must reach the same verdict without the compatibility
    // flag (soundness, not only TLC parity).
    let dir = TempDir::with_spec("FuzzTlaInfFinite", spec, cfg);
    let out = tlx_default_run(&dir, "FuzzTlaInfFinite", &["-interp"]);
    assert_eq!(out.0, 0, "{}", out.1);
    assert_eq!(counts(&out.1)[0], "9 states generated, 9 distinct states found, 0 states left on queue.");

    // Normalizing operators still refuse the same literal on every tier.
    let inf_pair = "{[i \\in Int |-> 1], [i \\in Int |-> 2]}";
    let cardinality = format!(
        "---- MODULE FuzzTlaInfCard ----\nEXTENDS Integers, FiniteSets, TLC\nVARIABLE n\nInit == n = 0\nNext == n' = Cardinality({inf_pair})\n====\n"
    );
    check_backends(
        &BACKENDS_WITH_PARANOID,
        "FuzzTlaInfCard",
        &cardinality,
        "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n",
        &["-tlc"],
        75,
        "Attempted to compute the number of elements in the overridden value Int.",
    );
    let tostring = format!(
        "---- MODULE FuzzTlaInfString ----\nEXTENDS Integers, FiniteSets, TLC\nVARIABLE s\nInit == s = \"\"\nNext == s' = ToString({inf_pair})\n====\n"
    );
    check_backends(
        &BACKENDS_WITH_PARANOID,
        "FuzzTlaInfString",
        &tostring,
        "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n",
        &["-tlc"],
        75,
        "Attempted to compute the number of elements in the overridden value Int.",
    );
}

/// The count lines of a run, without the optional optimization-reduction
/// suffix (the default tier may project unobserved state away; the results are
/// still the reduced search's).
fn normalized_counts(out: &str) -> Vec<String> {
    counts(out).iter().map(|line| line.replace(" (optimization-reduced)", "")).collect()
}

/// A default-mode (no `-tlc`) run of `name.tla` in `dir`: exit code and output.
fn tlx_default_run(dir: &std::path::Path, name: &str, args: &[&str]) -> (i32, String) {
    let out = tlx_testkit::tlx_default!()
        .check(format!("{name}.tla"))
        .cfg(format!("{name}.cfg"))
        .args(["-workers", "1"])
        .args(args)
        .dir(dir)
        .run();
    (out.code, out.text())
}

#[test]
fn wide_state_chain_completes_across_tiers_and_spilled_interp() {
    // `#474`: a bounded (25-state) chain whose sequence, function and record
    // fields grow to 250 elements, then shrink through `SubSeq`. Layout word
    // caps, `StoreMode::Dyn` and the sequence reference operations must agree
    // with the interpreter and must not overflow a native stack frame.
    const WIDE: &str = r#"---- MODULE FuzzTlaWideChain ----
EXTENDS Naturals, Sequences
VARIABLES step, seq, fcn, rec
Init ==
  /\ step = 0
  /\ seq = << <<0>> >>
  /\ fcn = [i \in 1..250 |-> i % 7]
  /\ rec = [cnt |-> 0, log |-> << <<0>> >>]
Next ==
  /\ step < 24
  /\ step' = step + 1
  /\ seq' = IF step < 20 THEN seq \o [j \in 1..13 |-> <<step, j>>] ELSE SubSeq(seq, 2, Len(seq))
  /\ fcn' = [fcn EXCEPT ![((step % 250) + 1)] = step % 11]
  /\ rec' = [cnt |-> rec.cnt + 1,
             log |-> IF step < 20 THEN rec.log \o [j \in 1..13 |-> <<step>>] ELSE SubSeq(rec.log, 2, Len(rec.log))]
\* The chunked growth must reach 250 elements at step 20, before the shrink phase.
Inv == Len(seq) = Len(rec.log) /\ Len(seq) <= 261 /\ (step # 20 \/ Len(seq) >= 250) /\ rec.cnt = step
====
"#;
    const CFG: &str = "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";
    let want =
        ["25 states generated, 25 distinct states found, 0 states left on queue.", "The depth of the complete state graph search is 25."];
    let dir = TempDir::with_spec("FuzzTlaWideChain", WIDE, CFG);
    let interp = tlx_default_run(&dir, "FuzzTlaWideChain", &["-interp"]);
    assert_eq!(interp.0, 0, "{}", interp.1);
    assert_eq!(normalized_counts(&interp.1), want, "{}", interp.1);
    check_backends(&BACKENDS_WITH_PARANOID, "FuzzTlaWideChain", WIDE, CFG, &["-tlc"], 0, "25 states generated, 25 distinct states found");

    // The runtime half of `#474`: the interpreter's frontier queue spills to
    // disk under a tight budget and the results stay identical.
    let spilled = tlx_default_run(&dir, "FuzzTlaWideChain", &["-interp", "-maxmem", "1", "-spill", "always", "-stats"]);
    assert_eq!(spilled.0, 0, "{}", spilled.1);
    assert_eq!(normalized_counts(&spilled.1), want, "{}", spilled.1);
    assert!(spilled.1.contains("budget pressure stage                4"), "{}", spilled.1);
    assert!(spilled.1.contains("disk: spilled blocks"), "{}", spilled.1);
}
