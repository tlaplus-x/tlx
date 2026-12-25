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

#[test]
fn lazy_function_comparison_preserves_init_choose_error_and_runtime_semantics() {
    const CFG: &str = "SPECIFICATION Spec\nINVARIANT Inv\nPROPERTY Prop\n";

    // 1. Minimized witness of a failing CHOOSE in Init combined with an
    //    unreachable Next applying a concrete function-domain function to a
    //    lazy function over Seq(...). Must report the Init CHOOSE error with
    //    exit 75 and 0 states across all backends without panicking during setup.
    const MINIMIZED: &str = r#"---- MODULE LazyFcnInitChoose ----
EXTENDS Integers, Sequences, FiniteSets, TLC
VARIABLES var0, var1, step

Init ==
  /\ var0 = (\E q \in { (CHOOSE b \in { "" : m \in [a \in Int |-> { [f |-> <<TRUE>>], [f |-> <<FALSE>>] }][1] } : FALSE), "" } : FALSE)
  /\ var1 = FALSE
  /\ step = 0

Next ==
  (\E p \in (Head(<<
      [k1 \in {[k2 \in {<<{"v1"}>>} |-> TRUE]} |-> {{<<"v1">>}}],
      [k3 \in {[k4 \in {<<{"v2"}>>} |-> FALSE]} |-> {{<<"v2">>}}]
    >>))[[a \in Seq({{"v1"}, {"v2"}}) |-> FALSE]]:
      step < 5 /\ var0' = FALSE /\ UNCHANGED var1 /\ step' = step + 1)
  \/ UNCHANGED <<var0, var1, step>>

Inv == [field0 |-> var1]["field0"]
Spec == Init /\ [][Next]_<<var0, var1, step>>
Prop == TRUE
====
"#;
    check_backends(
        &BACKENDS_WITH_PARANOID,
        "LazyFcnInitChoose",
        MINIMIZED,
        CFG,
        &["-tlc"],
        75,
        "CHOOSE x \\in S: P, but no element of S satisfied P.",
    );
    check_backends(
        &BACKENDS_WITH_PARANOID,
        "LazyFcnInitChoose",
        MINIMIZED,
        CFG,
        &["-tlc"],
        75,
        "0 states generated, 0 distinct states found",
    );

    // 2. Syntactic perturbations: renamed binders, alternative non-enumerable
    //    domains (Nat / Int / Seq over equivalent sets), product-domain
    //    application, and EXCEPT with a lazy function key in unreachable Next.
    const PERTURBED: &str = r#"---- MODULE LazyFcnPerturbed ----
EXTENDS Integers, Sequences, FiniteSets, TLC
VARIABLES flag, step

Init ==
  /\ flag = (CHOOSE witness_alt \in {1, 2} : FALSE)
  /\ step = 0

Next ==
  \/ (\E elem \in ([dom_fn \in {(<<{"b"}>> :> TRUE)} |-> {{1}}])[[seq_arg \in Seq({{"b"}, {"a"}}) |-> FALSE]]:
        step' = step + 1 /\ flag' = FALSE)
  \/ (\E elem \in ([nat_fn \in {(1 :> TRUE)} |-> {1}])[[nat_arg \in Nat |-> FALSE]]:
        step' = step + 1 /\ flag' = FALSE)
  \/ (\E elem \in ([p \in {1} \X {(1 :> TRUE)} |-> {1}])[<<1, [i \in Int |-> FALSE]>>]:
        step' = step + 1 /\ flag' = FALSE)
  \/ (LET base == [k \in {(1 :> TRUE)} |-> 0]
          upd == [base EXCEPT ![[s \in Seq({1}) |-> FALSE]] = 1]
      IN upd[(1 :> TRUE)] = 0 /\ step' = step + 1 /\ flag' = FALSE)
  \/ UNCHANGED <<flag, step>>

Inv == flag = FALSE
Spec == Init /\ [][Next]_<<flag, step>>
Prop == TRUE
====
"#;
    check_backends(
        &BACKENDS_WITH_PARANOID,
        "LazyFcnPerturbed",
        PERTURBED,
        CFG,
        &["-tlc"],
        75,
        "0 states generated, 0 distinct states found",
    );

    // 3. Reachable genuine comparison error: Init succeeds and Next evaluates
    //    the concrete-vs-lazy-over-Seq function application (and EXCEPT). Must
    //    report the TLC non-enumerable Seq error, not panic or fabricate a value.
    const REACHABLE_APPLY: &str = r#"---- MODULE LazyFcnReachableApply ----
EXTENDS Integers, Sequences, TLC
VARIABLE x
Init == x = 0
Next ==
  \E y \in ([f \in {(<<{"a"}>> :> TRUE)} |-> {1}])[[s \in Seq({{"a"}, {"b"}}) |-> FALSE]]:
    x' = y
====
"#;
    check_backends(
        &BACKENDS_WITH_PARANOID,
        "LazyFcnReachableApply",
        REACHABLE_APPLY,
        "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n",
        &["-tlc"],
        75,
        "Attempted to compute the number of elements in the overridden value Seq(",
    );

    const REACHABLE_EXCEPT: &str = r#"---- MODULE LazyFcnReachableExcept ----
EXTENDS Integers, Sequences, TLC
VARIABLE f
Init == f = [k \in {(1 :> TRUE)} |-> 0]
Next == f' = [f EXCEPT ![[s \in Seq({1}) |-> FALSE]] = 1]
====
"#;
    check_backends(
        &BACKENDS_WITH_PARANOID,
        "LazyFcnReachableExcept",
        REACHABLE_EXCEPT,
        "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n",
        &["-tlc"],
        75,
        "Attempted to compute the number of elements in the overridden value Seq(",
    );

    // 4. Repaired passing input + comparable finite functions (both concrete
    //    and lazy finite function keys, matching Tuple/Fcn domain entries in
    //    application and EXCEPT).
    const FINITE_AND_REPAIRED: &str = r#"---- MODULE LazyFcnFiniteComparable ----
EXTENDS Integers, Sequences, TLC
VARIABLES var0, step

RecKey[i \in 1..2] == i

Init ==
  /\ var0 = (CHOOSE b \in {TRUE, FALSE} : b)
  /\ step = 0

Next ==
  LET f == [k \in {<<1, 2>>, (<<{"a"}>> :> TRUE)} |-> 10]
      v1 == f[RecKey]
      v2 == f[[k \in {<<{"a"}>>} |-> TRUE]]
      f2 == [f EXCEPT ![RecKey] = 20]
      v3 == f2[<<1, 2>>]
  IN /\ step < 2
     /\ v1 = 10 /\ v2 = 10 /\ v3 = 20
     /\ step' = step + 1
     /\ var0' = var0

Inv == var0 = TRUE
Spec == Init /\ [][Next]_<<var0, step>>
Prop == TRUE
====
"#;
    check_backends(
        &BACKENDS_WITH_PARANOID,
        "LazyFcnFiniteComparable",
        FINITE_AND_REPAIRED,
        "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n",
        &["-tlc"],
        0,
        "3 states generated, 3 distinct states found",
    );
    check_backends(
        &BACKENDS_WITH_PARANOID,
        "LazyFcnFiniteComparableDefault",
        &FINITE_AND_REPAIRED.replace("LazyFcnFiniteComparable", "LazyFcnFiniteComparableDefault"),
        "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n",
        &[],
        0,
        "3 states generated, 3 distinct states found",
    );

    // 5. Mixed untyped-model-value / integer enumerated domain and product
    //    EXCEPT with incomparable constant keys must preserve TLC comparison
    //    errors rather than silently leaving EXCEPT unchanged.
    const MIXED_MV_DOM_EXCEPT: &str = r#"---- MODULE MixedMvDomExcept ----
EXTENDS Integers, TLC
CONSTANT m1
VARIABLE f
Init == f = [k \in {m1, 1} |-> 10]
Next == f' = [f EXCEPT !["a"] = 20]
====
"#;
    check_backends(
        &BACKENDS_WITH_PARANOID,
        "MixedMvDomExcept",
        MIXED_MV_DOM_EXCEPT,
        "CONSTANT m1 = m1\nINIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n",
        &["-tlc"],
        75,
        "Attempted to check equality of integer 1 with non-integer",
    );

    const PRODUCT_EXCEPT_INCOMP: &str = r#"---- MODULE ProductExceptIncomp ----
EXTENDS Integers, TLC
VARIABLE f
Init == f = [p \in {1} \X {1, 2} |-> 0]
Next == f' = [f EXCEPT ![<<1, "bad">>] = 1]
====
"#;
    check_backends(
        &BACKENDS_WITH_PARANOID,
        "ProductExceptIncomp",
        PRODUCT_EXCEPT_INCOMP,
        "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n",
        &["-tlc"],
        75,
        "Attempted to check equality of integer 1 with non-integer",
    );

    // 6. Lazy function stored as a domain key of a constant or constructed
    //    function (`F == [s \in Seq({1}) |-> FALSE] :> 1`): shape fitting and
    //    function construction must decline fixed-domain fitting without
    //    forcing the stored key during setup, preserving Init's CHOOSE error
    //    when unreachable, reporting the Seq error when reachable, and keeping
    //    finite stored lazy keys working.
    const STORED_LAZY_KEY_UNREACHABLE: &str = r#"---- MODULE StoredLazyKeyUnreachable ----
EXTENDS Integers, Sequences, TLC
VARIABLE x
Init == x = (CHOOSE b \in {0} : FALSE)
F == [s \in Seq({1}) |-> FALSE] :> 1
Next ==
  \/ x' = F[x]
  \/ x' = ([k \in {[s \in Seq({1}) |-> FALSE]} |-> x])[x]
====
"#;
    check_backends(
        &BACKENDS_WITH_PARANOID,
        "StoredLazyKeyUnreachable",
        STORED_LAZY_KEY_UNREACHABLE,
        "INIT Init\nNEXT Next\n",
        &["-tlc"],
        75,
        "CHOOSE x \\in S: P, but no element of S satisfied P.",
    );
    check_backends(
        &BACKENDS_WITH_PARANOID,
        "StoredLazyKeyUnreachable",
        STORED_LAZY_KEY_UNREACHABLE,
        "INIT Init\nNEXT Next\n",
        &["-tlc"],
        75,
        "0 states generated, 0 distinct states found",
    );

    const STORED_LAZY_KEY_REACHABLE: &str = r#"---- MODULE StoredLazyKeyReachable ----
EXTENDS Integers, Sequences, TLC
VARIABLE x
Init == x = (1 :> TRUE)
F == [s \in Seq({1}) |-> FALSE] :> 1
Next == x' = F[x]
====
"#;
    check_backends(
        &BACKENDS_WITH_PARANOID,
        "StoredLazyKeyReachable",
        STORED_LAZY_KEY_REACHABLE,
        "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n",
        &["-tlc"],
        75,
        "Attempted to compute the number of elements in the overridden value Seq(",
    );

    const STORED_FINITE_LAZY_KEY: &str = r#"---- MODULE StoredFiniteLazyKey ----
EXTENDS Integers, Sequences, TLC
VARIABLE step
RecKey[i \in 1..2] == i
F == RecKey :> 10
Init == step = 0
Next == step < 2 /\ F[<<1, 2>>] = 10 /\ step' = step + 1
====
"#;
    check_backends(
        &BACKENDS_WITH_PARANOID,
        "StoredFiniteLazyKey",
        STORED_FINITE_LAZY_KEY,
        "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n",
        &["-tlc"],
        0,
        "3 states generated, 3 distinct states found",
    );
}

#[test]
fn equal_size_function_domain_comparison_cli_exit_codes() {
    const VALUE_STORE_BACKEND: crate::common::Backend =
        ("value-store", &["-compile"], &[("TLX_PRERUN_REUSE", "0"), ("TLX_VALUE_STORE", "all"), ("TLX_PARANOID", "1")]);
    let mut backends = BACKENDS_WITH_PARANOID.to_vec();
    backends.push(VALUE_STORE_BACKEND);

    let inv_cfg = "CONSTANTS m1 = m1 t_1 = t_1\nINIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";

    // All 6 equal-size tuple/record/set variants + reversed operand orders must
    // exit 75 (never 0 and never 150 constant-FALSE setup rejection) in both
    // default and `-tlc` modes.
    let error_cases = [
        ("TupleRecNeq", r#"<<1>> # [A |-> 1]"#, "integer 1"),
        ("RecTupleNeq", r#"[A |-> 1] # <<1>>"#, "string \"A\""),
        ("TupleRecEq", r#"<<1>> = [A |-> 1]"#, "integer 1"),
        ("RecTupleEq", r#"[A |-> 1] = <<1>>"#, "string \"A\""),
        ("TupleRecSet", r#"{<<1>>, [A |-> 1]} # {}"#, "Attempted to compare"),
        ("RecTupleSet", r#"{[A |-> 1], <<1>>} # {}"#, "Attempted to compare"),
        ("TupleStrFcnSet", r#"{<<1>>, [e \in {"A"} |-> 1]} # {}"#, "Attempted to compare"),
        ("TupleMixedSet", r#"{<<1>>, <<1, 2>>, [A |-> 1]} # {}"#, "Attempted to compare"),
        ("IntStrSet", r#"{1, "a"} # {}"#, "Attempted to compare"),
        ("TypedMvKeyEq", r#"[k \in {t_1} |-> 1] # <<1>>"#, "typed model value"),
    ];
    for (name, expr, expected_msg) in error_cases {
        let spec = format!(
            "---- MODULE {name} ----\nEXTENDS Integers, Sequences, FiniteSets\nCONSTANTS m1, t_1\nVARIABLE x\nInit == x = 0\nNext == UNCHANGED x\nInv == {expr}\n====\n"
        );
        for extra in [&[][..], &["-tlc"][..]] {
            check_backends(&backends, name, &spec, inv_cfg, extra, 75, expected_msg);
        }
    }

    // Successor-state invariant evaluation error exits 76 (matching TLC / SN21).
    let succ_spec = r#"---- MODULE EqualSizeSuccInv ----
EXTENDS Integers
VARIABLES n, f
Init == n = 0 /\ f = <<>>
Next == n = 0 /\ n' = 1 /\ f' = <<1>>
Inv == n = 0 \/ f # [A |-> 1]
====
"#;
    check_backends(
        &backends,
        "EqualSizeSuccInv",
        succ_spec,
        "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n",
        &["-tlc"],
        76,
        "integer 1",
    );

    // Deferred explicit-set literal in Next counts the generated successor before
    // failing during fingerprinting (2 states generated, 1 distinct, depth 1, exit 75).
    let fp_spec = r#"---- MODULE EqualSizeDeferredFp ----
VARIABLE y
Init == y = 0
Next == y = 0 /\ y' = {<<1>>, [A |-> 1]}
====
"#;
    let dir = TempDir::with_spec("EqualSizeDeferredFp", fp_spec, "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n");
    for &(backend, args, envs) in &backends {
        let mut cmd = tlx_testkit::tlx!();
        cmd.check("EqualSizeDeferredFp.tla")
            .cfg("EqualSizeDeferredFp.cfg")
            .args(["-workers", "1", "-tlc"])
            .args(args)
            .dir(&dir)
            .envs(envs.iter().copied());
        let out = cmd.run();
        let text = out.text();
        assert_eq!(out.code, 75, "EqualSizeDeferredFp ({backend}):\n{text}");
        assert_eq!(
            normalized_counts(&text),
            ["2 states generated, 1 distinct states found, 0 states left on queue.", "The depth of the complete state graph search is 1."],
            "EqualSizeDeferredFp ({backend}):\n{text}"
        );
    }

    // Positive controls: unequal-size domains in both directions, untyped
    // model-value domain keys, and deferred IsFiniteSet must exit 0.
    let ok_spec = r#"---- MODULE EqualSizePosControls ----
EXTENDS Integers, Sequences, FiniteSets
CONSTANTS m1, t_1
VARIABLE x
Init == x = 0
Next == UNCHANGED x
Inv ==
    /\ <<1, 2>> # [A |-> 1]
    /\ [A |-> 1] # <<1, 2>>
    /\ <<>> # [A |-> 1]
    /\ {<<1, 2>>, [A |-> 1]} # {}
    /\ {[A |-> 1, B |-> 2], <<1>>} # {}
    /\ [k \in {m1} |-> 1] # <<1>>
    /\ {[k \in {m1} |-> 1], <<1>>} # {}
    /\ IsFiniteSet({<<1>>, [A |-> 1]})
====
"#;
    for extra in [&[][..], &["-tlc"][..]] {
        check_backends(&backends, "EqualSizePosControls", ok_spec, inv_cfg, extra, 0, "No error has been found.");
    }
}

const D39_SIBLING_HEAD: &str = r#"---- MODULE ReplayInvariantSiblingHead ----
EXTENDS Sequences
VARIABLE x
Init == x = 0
Next == (x = 0 /\ x' = 1) \/ (x = 0 /\ x' \in {Head(<<>>)})
Inv == IF x = 0 THEN TRUE ELSE CHOOSE b \in {} : TRUE
====
"#;

const D39_SIBLING_DIV: &str = r#"---- MODULE ReplayInvariantSiblingDiv ----
EXTENDS Integers
VARIABLES x, y
Init == x = 0 /\ y = 0
Next == (x = 0 /\ x' = 1 /\ y' = 1) \/ (x = 0 /\ x' = 1 \div 0 /\ y' = 0)
Inv == x = 0 \/ CHOOSE b \in {} : TRUE
====
"#;

const D39_SIBLING_FN_APP: &str = r#"---- MODULE ReplayInvariantSiblingFnApp ----
VARIABLES x, y, z
Init == x = 0 /\ y = 0 /\ z = 0
Next == (x = 0 /\ x' = 1 /\ y' = 2 /\ z' = 3) \/ (x = 0 /\ x' = [i \in {1} |-> i][2] /\ y' = 0 /\ z' = 0)
Inv == x = 0 \/ CHOOSE b \in {} : TRUE
====
"#;

const D39_CONTROL: &str = r#"---- MODULE ReplayInvariantControl ----
VARIABLE x
Init == x = 0
Next == x = 0 /\ x' = 1
Inv == IF x = 0 THEN TRUE ELSE CHOOSE b \in {} : TRUE
====
"#;

const D27_INIT_LIVENESS: &str = r#"---- MODULE D27InitLivenessEnabled ----
VARIABLE x
Init == x = 0
Next == x' = 1
Spec == Init /\ [][Next]_x
Prop == <>(ENABLED (CASE x' -> TRUE))
====
"#;

const D27_INIT_LIVENESS_PERTURBED: &str = r#"---- MODULE D27InitLivenessEnabledPerturbed ----
VARIABLES var0
Init == var0 = 0
Next == var0' = 1
Spec == Init /\ [][Next]_var0
Prop == <>( (CHOOSE k \in {0} : ENABLED (<<(CASE var0 -> 1)>>'[1] = k)) = 0 )
====
"#;

const D27_INIT_INVARIANT: &str = r#"---- MODULE D27InitInvariantEnabled ----
VARIABLE x
Init == x = 0
Next == x' = 0
Inv == ENABLED (CASE x' -> TRUE)
====
"#;

const D27_SUCCESSOR_INVARIANT: &str = r#"---- MODULE D27SuccessorInvariantEnabled ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x < 1 /\ x' = x + 1
Inv == x = 0 \/ ENABLED (CASE x' -> TRUE)
====
"#;

const D27_STEP_LIVENESS: &str = r#"---- MODULE D27StepLivenessEnabled ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x < 1 /\ x' = x + 1
Spec == Init /\ [][Next]_x
Prop == []<>(x = 0 \/ ENABLED (CASE x' -> TRUE))
====
"#;

struct ReplayExpectation<'a> {
    name: &'a str,
    spec: &'a str,
    cfg: &'a str,
    code: i32,
    messages: &'a [&'a str],
    counts: &'a str,
    depth: &'a str,
}

/// Run one diagnostic-replay case in both default and `-tlc` modes on every
/// execution tier, asserting exit status, diagnostic, counts and depth.
fn check_diagnostic_replay(expect: &ReplayExpectation<'_>) {
    let dir = TempDir::with_spec(expect.name, expect.spec, expect.cfg);
    let tla = format!("{}.tla", expect.name);
    let cfg = format!("{}.cfg", expect.name);
    for mode in [&[][..], &["-tlc"][..]] {
        for &(backend, args, envs) in &BACKENDS_WITH_PARANOID {
            let mut cmd = tlx_testkit::tlx_default!();
            cmd.check(&tla).cfg(&cfg).args(["-workers", "1"]).args(mode).args(args).dir(&dir).envs(envs.iter().copied());
            let out = cmd.run();
            let text = out.text();
            let label = format!("{} ({backend}, mode={mode:?})", expect.name);
            assert_eq!(out.code, expect.code, "{label}: unexpected exit code\n{text}");
            for message in expect.messages {
                assert!(text.contains(message), "{label}: missing {message:?}\n{text}");
            }
            assert_eq!(
                normalized_counts(&text),
                [expect.counts.to_owned(), expect.depth.to_owned()],
                "{label}: unexpected counts or depth\n{text}"
            );
        }
    }
}

#[test]
fn tlc_diagnostic_replay_exit_codes_stay_uncorrupted() {
    const INV_CFG: &str = "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";
    const SPEC_CFG: &str = "SPECIFICATION Spec\nPROPERTY Prop\nCHECK_DEADLOCK FALSE\n";
    const TWO: &str = "2 states generated, 2 distinct states found, 0 states left on queue.";
    const TWO_DEPTH: &str = "The depth of the complete state graph search is 2.";
    const ONE: &str = "1 states generated, 1 distinct states found, 1 states left on queue.";
    const ONE_DEPTH: &str = "The depth of the complete state graph search is 1.";
    const UNDEFINED: &str = "is either undefined or not an operator";

    // D-39: a failing sibling `Next` disjunct that the search never reaches
    // must not be replayed after the successor's invariant evaluation error.
    for (name, spec) in [
        ("ReplayInvariantSiblingHead", D39_SIBLING_HEAD),
        ("ReplayInvariantSiblingDiv", D39_SIBLING_DIV),
        ("ReplayInvariantSiblingFnApp", D39_SIBLING_FN_APP),
    ] {
        check_diagnostic_replay(&ReplayExpectation {
            name,
            spec,
            cfg: INV_CFG,
            code: 76,
            messages: &["Evaluating invariant Inv failed."],
            counts: TWO,
            depth: TWO_DEPTH,
        });
    }
    // D-39 agreeing control: the same invariant failure without a failing
    // sibling disjunct has identical verdict, exit status and counts.
    check_diagnostic_replay(&ReplayExpectation {
        name: "ReplayInvariantControl",
        spec: D39_CONTROL,
        cfg: INV_CFG,
        code: 76,
        messages: &["Evaluating invariant Inv failed."],
        counts: TWO,
        depth: TWO_DEPTH,
    });

    // D-27: an initial-state liveness predicate reading an unassigned primed
    // variable inside `ENABLED` must keep exit 255 (never the raw 150/151 from
    // `EC.TLC_CONFIG_UNDEFINED_OR_NO_OPERATOR`) and the first error's counts.
    for (name, spec) in [("D27InitLivenessEnabled", D27_INIT_LIVENESS), ("D27InitLivenessEnabledPerturbed", D27_INIT_LIVENESS_PERTURBED)] {
        check_diagnostic_replay(&ReplayExpectation {
            name,
            spec,
            cfg: SPEC_CFG,
            code: 255,
            messages: &[UNDEFINED],
            counts: ONE,
            depth: ONE_DEPTH,
        });
    }
    // Agreeing controls for the same `ENABLED` expression: an initial
    // invariant reports 75, a successor invariant reports 76, and a step-level
    // liveness predicate reports 255.
    check_diagnostic_replay(&ReplayExpectation {
        name: "D27InitInvariantEnabled",
        spec: D27_INIT_INVARIANT,
        cfg: INV_CFG,
        code: 75,
        messages: &[UNDEFINED],
        counts: ONE,
        depth: ONE_DEPTH,
    });
    check_diagnostic_replay(&ReplayExpectation {
        name: "D27SuccessorInvariantEnabled",
        spec: D27_SUCCESSOR_INVARIANT,
        cfg: INV_CFG,
        code: 76,
        messages: &["Evaluating invariant Inv failed.", UNDEFINED],
        counts: TWO,
        depth: TWO_DEPTH,
    });
    check_diagnostic_replay(&ReplayExpectation {
        name: "D27StepLivenessEnabled",
        spec: D27_STEP_LIVENESS,
        cfg: SPEC_CFG,
        code: 255,
        messages: &[UNDEFINED],
        counts: TWO,
        depth: TWO_DEPTH,
    });
}
