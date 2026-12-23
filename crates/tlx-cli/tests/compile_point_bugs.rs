//! Regression tests for compiled-tier point bugs:
//! - C-3: saturating `u64` multiplication and unsigned loop bound in `Stmt::Repeat`
//!   across IR fast-exec, Cranelift JIT, and generated C;
//! - C-4: multi-bound quantifier iteration order (first variable fastest) and
//!   upfront domain validation across empty `{}` bounds;
//! - C-6: upfront rejection of numeric/string literal operator bodies in
//!   `SortSeq`, `SelectSeq`, `FoldFunction`, `FoldSeq`, and `FoldFunctionOnSet`.

use crate::common::{check_all_backends, check_backends, Backend, BACKENDS_WITH_PARANOID};
use tlx_testkit::TempDir;

#[test]
fn repeat_overflow_saturates_across_backends() {
    let spec_2_64 = r#"---- MODULE RepeatOverflowBug ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == UNCHANGED x
Act  == (\A i \in 1..32 : \E k \in 1..4 : TRUE) /\ x' = 1
Inv  == ENABLED Act
====
"#;
    let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\n";
    check_all_backends("RepeatOverflowBug", spec_2_64, cfg, 0, "No error has been found");

    let spec_2_63 = r#"---- MODULE RepeatSignedOverflowBug ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == UNCHANGED x
Act  == (\A i \in 1..63 : \E k \in 1..2 : TRUE) /\ x' = 1
Inv  == ENABLED Act
====
"#;
    check_all_backends("RepeatSignedOverflowBug", spec_2_63, cfg, 0, "No error has been found");
}

#[test]
fn quant_multi_bound_order_and_domain_validation() {
    let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\n";

    let order_spec = r#"---- MODULE QuantOrderBug ----
EXTENDS Naturals
VARIABLE v
Init == v = 0
Next == UNCHANGED v
Inv ==
  \E x \in {1, 2}, y \in {1, 2} :
    IF x = 1 /\ y = 2 THEN v = 0
    ELSE IF x = 2 /\ y = 1 THEN (1 \div v) = 0
    ELSE FALSE
====
"#;
    check_all_backends("QuantOrderBug", order_spec, cfg, 75, "The second argument of \\div is 0.");

    let forall_invalid_left = r#"---- MODULE QuantEmptyInvalidLeft ----
VARIABLE v
Init == v = 0
Next == UNCHANGED v
Inv  == \A x \in 42, y \in {} : TRUE
====
"#;
    check_all_backends("QuantEmptyInvalidLeft", forall_invalid_left, cfg, 75, "");

    let exists_invalid_right = r#"---- MODULE QuantEmptyInvalidRight ----
VARIABLE v
Init == v = 0
Next == UNCHANGED v
Inv  == \E x \in {}, y \in 42 : TRUE
====
"#;
    check_all_backends("QuantEmptyInvalidRight", exists_invalid_right, cfg, 75, "");

    let action_exists_invalid_left = r#"---- MODULE ActionExistsEmptyInvalidLeft ----
VARIABLE x
Init == x = 0
Next == \E a \in 42, b \in {} : x' = a
====
"#;
    check_all_backends("ActionExistsEmptyInvalidLeft", action_exists_invalid_left, "INIT Init\nNEXT Next\n", 75, "");
}

#[test]
fn literal_op_rejected_upfront_in_higher_order_builtins() {
    let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\n";

    let sort_seq = r#"---- MODULE SortSeqLiteralOpBug ----
EXTENDS Naturals, TLC
VARIABLE s
Init == s \in {<<1>>, <<1, 2>>}
Next == UNCHANGED s
Inv  == s = <<1, 2>> \/ SortSeq(s, LAMBDA a, b : 2) = <<1>>
====
"#;
    check_all_backends(
        "SortSeqLiteralOpBug",
        sort_seq,
        cfg,
        75,
        "The second argument of SortSeq should be an operator, but instead it is: 2",
    );

    let select_seq = r#"---- MODULE SelectSeqLiteralOpBug ----
EXTENDS Naturals, Sequences
VARIABLE s
Init == s \in {<<>>, <<1>>}
Next == UNCHANGED s
Inv  == s = <<1>> \/ SelectSeq(s, LAMBDA a : 2) = <<>>
====
"#;
    check_all_backends(
        "SelectSeqLiteralOpBug",
        select_seq,
        cfg,
        75,
        "The second argument of SelectSeq should be an operator, but instead it is: 2",
    );

    let fold_fn = r#"---- MODULE FoldFunctionLiteralOpBug ----
EXTENDS Naturals, Functions
VARIABLE f
Init == f = [i \in {1, 2} |-> i]
Next == UNCHANGED f
Inv  == FoldFunction(LAMBDA a, b : 2, 0, f) = 2
====
"#;
    check_all_backends(
        "FoldFunctionLiteralOpBug",
        fold_fn,
        cfg,
        75,
        "The first argument of FoldFunction should be an operator, but instead it is: 2",
    );

    let fold_seq = r#"---- MODULE FoldSeqLiteralOpBug ----
EXTENDS Naturals, SequencesExt
VARIABLE s
Init == s \in {<<>>, <<1>>}
Next == UNCHANGED s
Inv  == s = <<1>> \/ FoldSeq(LAMBDA a, b : "a", 0, s) = 0
====
"#;
    check_all_backends(
        "FoldSeqLiteralOpBug",
        fold_seq,
        cfg,
        75,
        "The first argument of FoldSeq should be an operator, but instead it is: \"a\"",
    );

    let fold_fn_on_set = r#"---- MODULE FoldFunctionOnSetLiteralOpBug ----
EXTENDS Naturals, Functions
VARIABLE f
LitOp(a, b) == 2
Init == f = [i \in {1, 2} |-> i]
Next == UNCHANGED f
Inv  == FoldFunctionOnSet(LitOp, 0, f, DOMAIN f) = 2
====
"#;
    check_all_backends(
        "FoldFunctionOnSetLiteralOpBug",
        fold_fn_on_set,
        cfg,
        75,
        "The first argument of FoldFunctionOnSet should be an operator, but instead it is: 2",
    );
}

#[test]
fn action_fn_app_enforces_domain_membership_and_native_codegen() {
    let cfg_next = "INIT Init\nNEXT Next\n";
    let cfg_inv = "INIT Init\nNEXT Next\nINVARIANT Inv\n";

    // Out-of-domain inline action FnApp in Next and under ENABLED fails with exit 75.
    let ood_next = r#"---- MODULE ActionFnAppOodNext ----
VARIABLE v
Init == v = 0
Next == [x \in {1, 2} |-> v' = x][3]
====
"#;
    check_backends(&BACKENDS_WITH_PARANOID, "ActionFnAppOodNext", ood_next, cfg_next, &[], 75, "not in its domain");

    let ood_enabled = r#"---- MODULE ActionFnAppOodEnabled ----
VARIABLE v
Init == v = 0
Next == UNCHANGED v
Inv  == ENABLED ([x \in {1, 2} |-> v' = x][3])
====
"#;
    check_backends(&BACKENDS_WITH_PARANOID, "ActionFnAppOodEnabled", ood_enabled, cfg_inv, &[], 75, "not in its domain");

    // DefKind::Fn and 0-ary DefKind::Op returning FnConstruct out-of-domain fail with exit 75.
    let ood_def_fn = r#"---- MODULE ActionFnAppOodDefFn ----
EXTENDS Naturals
VARIABLE v
Act[i \in 1..2] == v' = i
Init == v = 1
Next == Act[3]
====
"#;
    check_backends(&BACKENDS_WITH_PARANOID, "ActionFnAppOodDefFn", ood_def_fn, cfg_next, &[], 75, "not in its domain");

    let ood_def_op = r#"---- MODULE ActionFnAppOodDefOp ----
EXTENDS Naturals
VARIABLE v
Helper == [i \in 1..2 |-> v' = i]
Init == v = 1
Next == Helper[3]
====
"#;
    check_backends(&BACKENDS_WITH_PARANOID, "ActionFnAppOodDefOp", ood_def_op, cfg_next, &[], 75, "not in its domain");

    // Positive in-domain control succeeds with zero native fallback on typed intervals/sets.
    let ok_spec = r#"---- MODULE ActionFnAppInDomain ----
EXTENDS Naturals
VARIABLE v
Init == v = 0
Next == [x \in {1, 2} |-> v' = x][2]
====
"#;
    check_backends(&BACKENDS_WITH_PARANOID, "ActionFnAppInDomain", ok_spec, cfg_next, &[], 0, "2 distinct states found");

    let dyn_interval = r#"---- MODULE ActionFnAppDynInterval ----
EXTENDS Naturals
VARIABLE v
Init == v = 0
Next == IF v < 2 THEN [i \in 0..2 |-> v' = i][v + 1] ELSE UNCHANGED v
====
"#;
    check_backends(&BACKENDS_WITH_PARANOID, "ActionFnAppDynInterval", dyn_interval, cfg_next, &[], 0, "3 distinct states found");
    let dir = TempDir::with_spec("ActionFnAppDynInterval", dyn_interval, cfg_next);
    let out = tlx_testkit::tlx!()
        .check("ActionFnAppDynInterval.tla")
        .cfg("ActionFnAppDynInterval.cfg")
        .args(["-workers", "1", "-compile"])
        .dir(&dir)
        .envs([("TLX_PRERUN_REUSE", "0"), ("TLX_JIT", "0"), ("TLX_NATIVE_SYNC", "1"), ("TLX_COVERAGE", "1")])
        .run();
    let text = out.text();
    assert_eq!(out.code, 0, "ActionFnAppDynIntervalCov failed:\n{text}");
    assert!(text.contains("native code: 1/1 actions"), "expected 1/1 native actions, got:\n{text}");
}

#[test]
fn action_fn_app_counted_branch_under_tlc() {
    let cfg = "INIT Init\nNEXT Next\n";

    // Out-of-domain counted-branch FnApp after and before assignment under -tlc.
    let after_assign = r#"---- MODULE ActionFnAppCountAfter ----
VARIABLE v
Init == v = 0
Next == v' = 0 /\ [i \in {1} |-> (i = 1 \/ i = 2)][2]
====
"#;
    check_backends(&BACKENDS_WITH_PARANOID, "ActionFnAppCountAfter", after_assign, cfg, &["-tlc"], 75, "not in its domain");

    let before_assign = r#"---- MODULE ActionFnAppCountBefore ----
VARIABLE v
Init == v = 0
Next == [i \in {1} |-> (i = 1 \/ i = 2)][2] /\ v' = 0
====
"#;
    check_backends(&BACKENDS_WITH_PARANOID, "ActionFnAppCountBefore", before_assign, cfg, &["-tlc"], 75, "not in its domain");
    check_backends(&BACKENDS_WITH_PARANOID, "ActionFnAppCountBefore", before_assign, cfg, &[], 75, "not in its domain");

    // In-domain counted-branch FnApp preserves exact TLC branch count (2 paths + 1 init = 3 generated).
    let in_dom_counted = r#"---- MODULE ActionFnAppCountOk ----
VARIABLE v
Init == v = 0
Next == [i \in {1} |-> (i = 1 \/ i = 1)][1] /\ v' = 0
====
"#;
    check_backends(
        &BACKENDS_WITH_PARANOID,
        "ActionFnAppCountOk",
        in_dom_counted,
        cfg,
        &["-tlc"],
        0,
        "3 states generated, 1 distinct states found",
    );

    // Tuple binder length mismatch in counted-branch FnApp under -tlc.
    let tuple_counted = r#"---- MODULE ActionFnAppCountTupleBad ----
VARIABLE v
Init == v = 0
Next == [<<a, b>> \in {<<1, 2, 3>>} |-> (a = 1 \/ a = 2)][<<1, 2, 3>>] /\ v' = 0
====
"#;
    check_backends(&BACKENDS_WITH_PARANOID, "ActionFnAppCountTupleBad", tuple_counted, cfg, &["-tlc"], 75, "");
}

#[test]
fn action_fn_app_tuple_arity_and_multi_binder_perturbations() {
    let cfg = "INIT Init\nNEXT Next\n";

    // Nested tuple-destructuring length mismatch (`2 != 3`) even when arg is in domain.
    let tuple_mismatch = r#"---- MODULE ActionFnAppTupleMismatch ----
VARIABLE v
Init == v = 0
Next == [<<a, b>> \in {<<1, 2, 3>>} |-> v' = a][<<1, 2, 3>>]
====
"#;
    check_backends(&BACKENDS_WITH_PARANOID, "ActionFnAppTupleMismatch", tuple_mismatch, cfg, &[], 75, "");

    // Non-tuple string with Len("ab") = 2 and unused tuple binders must still fail destructuring.
    let str_mismatch = r#"---- MODULE ActionFnAppTupleStr ----
VARIABLE v
Init == v = 0
Next == [<<a, b>> \in {"ab"} |-> v' = 1]["ab"]
====
"#;
    check_backends(&BACKENDS_WITH_PARANOID, "ActionFnAppTupleStr", str_mismatch, cfg, &[], 75, "");

    // Single tuple binder applied with multi-arg syntax f[a, b] (valid vs mismatched length).
    let single_tuple_multiarg_ok = r#"---- MODULE ActionFnAppTupleMultiArgOk ----
EXTENDS Naturals
VARIABLE v
Init == v = 0
Next == [<<a, b>> \in {<<1, 2>>} |-> v' = a + b][1, 2]
====
"#;
    check_backends(&BACKENDS_WITH_PARANOID, "ActionFnAppTupleMultiArgOk", single_tuple_multiarg_ok, cfg, &[], 0, "2 distinct states found");

    let single_tuple_multiarg_bad = r#"---- MODULE ActionFnAppTupleMultiArgBad ----
EXTENDS Naturals
VARIABLE v
Init == v = 0
Next == [<<a, b>> \in {<<1, 2, 3>>} |-> v' = a + b][1, 2, 3]
====
"#;
    check_backends(&BACKENDS_WITH_PARANOID, "ActionFnAppTupleMultiArgBad", single_tuple_multiarg_bad, cfg, &[], 75, "");

    // Multi-var single bound `[x, y \in 0..1 |-> ...]` in-domain & out-of-domain.
    let multi_var_ok = r#"---- MODULE ActionFnAppMultiVarOk ----
EXTENDS Naturals
VARIABLE v
Init == v = 0
Next == [x, y \in 0..1 |-> v' = x + y][1, 1]
====
"#;
    check_backends(&BACKENDS_WITH_PARANOID, "ActionFnAppMultiVarOk", multi_var_ok, cfg, &[], 0, "2 distinct states found");

    let multi_var_ood = r#"---- MODULE ActionFnAppMultiVarOod ----
EXTENDS Naturals
VARIABLE v
Init == v = 0
Next == [x, y \in 0..1 |-> v' = x + y][1, 2]
====
"#;
    check_backends(&BACKENDS_WITH_PARANOID, "ActionFnAppMultiVarOod", multi_var_ood, cfg, &[], 75, "not in its domain");

    // 3 binders applied as multi-arg f[a, b, c] and via tuple variable f[p] (valid & wrong lengths).
    let three_binders_ok = r#"---- MODULE ActionFnAppThreeBindersOk ----
EXTENDS Naturals
VARIABLE v, p
F == [a \in 0..1, b \in 1..2, c \in {10, 20} |-> v' = a + b + c /\ p' = p]
Init == v = 0 /\ p = <<1, 2, 10>>
Next == \/ F[0, 1, 20]
        \/ F[p]
====
"#;
    check_backends(&BACKENDS_WITH_PARANOID, "ActionFnAppThreeBindersOk", three_binders_ok, cfg, &[], 0, "3 distinct states found");

    let three_binders_short_tuple = r#"---- MODULE ActionFnAppThreeShortP ----
EXTENDS Naturals
VARIABLE v, p
F == [a \in 0..1, b \in 1..2, c \in {10, 20} |-> v' = a + b + c /\ p' = p]
Init == v = 0 /\ p = <<1, 2>>
Next == F[p]
====
"#;
    check_backends(&BACKENDS_WITH_PARANOID, "ActionFnAppThreeShortP", three_binders_short_tuple, cfg, &[], 75, "not in its domain");

    let three_binders_long_tuple = r#"---- MODULE ActionFnAppThreeLongP ----
EXTENDS Naturals
VARIABLE v, p
F == [a \in 0..1, b \in 1..2, c \in {10, 20} |-> v' = a + b + c /\ p' = p]
Init == v = 0 /\ p = <<1, 2, 3, 4>>
Next == F[p]
====
"#;
    check_backends(&BACKENDS_WITH_PARANOID, "ActionFnAppThreeLongP", three_binders_long_tuple, cfg, &[], 75, "not in its domain");

    // Dynamic sequence variable `p` that takes both valid length 3 and invalid length 2 (hits SeqLen check).
    let three_binders_seq_var = r#"---- MODULE ActionFnAppThreeSeqP ----
EXTENDS Naturals
VARIABLE v, p
F == [a \in 0..1, b \in 1..2, c \in {10, 20} |-> v' = a + b + c /\ p' = <<1, 2>>]
Init == v = 0 /\ p = <<0, 1, 10>>
Next == F[p]
====
"#;
    check_backends(&BACKENDS_WITH_PARANOID, "ActionFnAppThreeSeqP", three_binders_seq_var, cfg, &[], 75, "not in its domain");

    // Multi-arg count mismatch `f[0, 1, 10, 99]` on 3-binder function.
    let three_binders_extra_arg = r#"---- MODULE ActionFnAppThreeExtraArg ----
EXTENDS Naturals
VARIABLE v
Init == v = 0
Next == [a \in 0..1, b \in 1..2, c \in {10, 20} |-> v' = a + b + c][0, 1, 10, 99]
====
"#;
    check_backends(&BACKENDS_WITH_PARANOID, "ActionFnAppThreeExtraArg", three_binders_extra_arg, cfg, &[], 75, "not in its domain");
}

#[test]
fn action_fn_app_eval_order_and_recursion_guards() {
    let cfg = "INIT Init\nNEXT Next\n";

    // Domains are evaluated & validated left-to-right BEFORE membership checks:
    // second domain `1` is not a set even though `2 \notin {1}`.
    let non_set_second_dom = r#"---- MODULE ActionFnAppNonSetDom ----
VARIABLE v
Init == v = 0
Next == [a \in {1}, b \in 1 |-> v' = a][2, 1]
====
"#;
    check_backends(&BACKENDS_WITH_PARANOID, "ActionFnAppNonSetDom", non_set_second_dom, cfg, &[], 75, "non-set domain");

    // Dynamic non-set second domain in a union-typed variable also fails on non-set domain.
    let dyn_non_set_dom = r#"---- MODULE ActionFnAppDynNonSetDom ----
VARIABLE v, d
Init == v = 0 /\ d \in {{1}, 1}
Next == [a \in {1}, b \in d |-> v' = a /\ d' = d][2, 1]
====
"#;
    check_backends(&BACKENDS_WITH_PARANOID, "ActionFnAppDynNonSetDom", dyn_non_set_dom, cfg, &[], 75, "");

    // Error in second domain expression fires before membership failure in first domain.
    let div_zero_second_dom = r#"---- MODULE ActionFnAppDivZeroDom ----
EXTENDS Naturals
VARIABLE v
Init == v = 0
Next == [a \in {1}, b \in {1 \div 0} |-> v' = a][2, 1]
====
"#;
    check_backends(
        &BACKENDS_WITH_PARANOID,
        "ActionFnAppDivZeroDom",
        div_zero_second_dom,
        cfg,
        &[],
        255,
        "The second argument of \\div is 0.",
    );

    // Unbounded recursive action-level function fails cleanly with recursion error (no SIGSEGV).
    let rec_backends: [Backend; 5] = [
        ("interp", &["-interp"], &[("TLX_MAX_DEPTH", "64")]),
        ("fast-ir", &["-compile"], &[("TLX_PRERUN_REUSE", "0"), ("TLX_NO_NATIVE", "1"), ("TLX_MAX_DEPTH", "64")]),
        ("jit", &["-compile"], &[("TLX_PRERUN_REUSE", "0"), ("TLX_JIT", "only"), ("TLX_JIT_VERIFY", "1"), ("TLX_MAX_DEPTH", "64")]),
        ("cgen", &["-compile"], &[("TLX_PRERUN_REUSE", "0"), ("TLX_JIT", "0"), ("TLX_NATIVE_SYNC", "1"), ("TLX_MAX_DEPTH", "64")]),
        ("paranoid", &["-compile"], &[("TLX_PRERUN_REUSE", "0"), ("TLX_PARANOID", "1"), ("TLX_MAX_DEPTH", "64")]),
    ];

    let unbounded_rec = r#"---- MODULE ActionFnAppUnboundedRec ----
EXTENDS Naturals
VARIABLE v
f[n \in Nat] == f[n + 1]
Init == v = 0
Next == f[0]
====
"#;
    check_backends(&rec_backends, "ActionFnAppUnboundedRec", unbounded_rec, cfg, &[], 75, "");

    // Cyclic 0-ary operator chain applied as a function fails cleanly (no deadlock or stack overflow).
    let cyclic_op = r#"---- MODULE ActionFnAppCyclicOp ----
VARIABLE v
RECURSIVE F
F == F
Init == v = 0
Next == F[1]
====
"#;
    check_backends(&rec_backends, "ActionFnAppCyclicOp", cyclic_op, cfg, &[], 75, "");

    // Control: depth error at an unused point of a constant- or state-level function definition
    // must NOT abort a valid lazy lookup of another point under KeepLazy.
    let lazy_const_table = r#"---- MODULE KeepLazyConstDepthControl ----
EXTENDS Naturals
VARIABLE v
RECURSIVE Walk(_)
Walk(n) == IF n = 0 THEN 0 ELSE Walk(n - 1)
Table == [i \in 0..1 |-> IF i = 0 THEN 42 ELSE Walk(512)]
Init == v = Table[0]
Next == UNCHANGED v
Inv == v = 42
====
"#;
    check_backends(
        &rec_backends,
        "KeepLazyConstDepthControl",
        lazy_const_table,
        "INIT Init\nNEXT Next\nINVARIANT Inv\n",
        &[],
        0,
        "1 distinct states found",
    );

    let lazy_state_table = r#"---- MODULE KeepLazyStateDepthControl ----
EXTENDS Naturals
VARIABLE v
RECURSIVE Walk(_)
Walk(n) == IF n = 0 THEN 0 ELSE Walk(n - 1)
Table == [i \in 0..1 |-> IF i = 0 THEN v + 42 ELSE Walk(512)]
Init == v = 0
Next == UNCHANGED v
Inv == Table[0] = 42
====
"#;
    check_backends(
        &rec_backends,
        "KeepLazyStateDepthControl",
        lazy_state_table,
        "INIT Init\nNEXT Next\nINVARIANT Inv\n",
        &[],
        0,
        "1 distinct states found",
    );
}

#[test]
fn set_filter_membership_preserves_reducible_errors_and_lazy_short_circuit() {
    let spec_cfg = "SPECIFICATION Spec\nINVARIANT Inv\n";
    let init_next_cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\n";

    let check_both_modes = |name: &str, spec: &str, cfg: &str, expected_code: i32, expected_substr: &str| {
        check_backends(&BACKENDS_WITH_PARANOID, name, spec, cfg, &["-deadlock"], expected_code, expected_substr);
        check_backends(&BACKENDS_WITH_PARANOID, name, spec, cfg, &["-tlc", "-deadlock"], expected_code, expected_substr);
    };

    // Row 1: `\notin` over reducible singleton set with partial predicate.
    let row1 = r#"---- MODULE FilterMemberRow1 ----
EXTENDS Integers
VARIABLE x
Init == x = 0
Next == x < 2 /\ x' = x + 1
Spec == Init /\ [][Next]_x
Inv == x \notin {y \in {5} : <<1>>[2] = y}
====
"#;
    check_both_modes("FilterMemberRow1", row1, spec_cfg, 75, "");

    // Row 2: `\in` matching first element while second element errors.
    let row2 = r#"---- MODULE FilterMemberRow2 ----
EXTENDS Integers
VARIABLE x
Init == x = 0
Next == x < 2 /\ x' = x + 1
Spec == Init /\ [][Next]_x
Inv == 5 \in {y \in {5, 6} : y = 5 \/ <<1>>[2] = y}
====
"#;
    check_both_modes("FilterMemberRow2", row2, spec_cfg, 75, "");

    // Row 3: `CASE FALSE` partial predicate in reducible filter.
    let row3 = r#"---- MODULE FilterMemberRow3 ----
EXTENDS Integers
VARIABLE x
Init == x = 0
Next == x < 2 /\ x' = x + 1
Spec == Init /\ [][Next]_x
Inv == x \notin {y \in {5} : CASE FALSE -> TRUE}
====
"#;
    check_both_modes("FilterMemberRow3", row3, spec_cfg, 75, "");

    // Row 4: single-use and multi-use `LET`-bound reducible filter.
    let row4_single = r#"---- MODULE FilterMemberRow4Single ----
EXTENDS Integers
VARIABLE x
Init == x = 0
Next == x < 2 /\ x' = x + 1
Spec == Init /\ [][Next]_x
Inv == LET S == {y \in {5} : <<1>>[2] = y} IN x \notin S
====
"#;
    check_both_modes("FilterMemberRow4Single", row4_single, spec_cfg, 75, "");

    let row4_multi = r#"---- MODULE FilterMemberRow4Multi ----
EXTENDS Integers
VARIABLE x
Init == x = 0
Next == x < 2 /\ x' = x + 1
Spec == Init /\ [][Next]_x
Inv == LET S == {y \in {5} : <<1>>[2] = y} IN x \notin S /\ x \notin S
====
"#;
    check_both_modes("FilterMemberRow4Multi", row4_multi, spec_cfg, 75, "");

    // Row 5: reducible filter membership in `Next`.
    let row5 = r#"---- MODULE FilterMemberRow5 ----
EXTENDS Integers
VARIABLE x
Init == x = 0
Next == x < 2 /\ x \notin {y \in {5} : <<1>>[2] = y} /\ x' = x + 1
Spec == Init /\ [][Next]_x
Inv == TRUE
====
"#;
    check_both_modes("FilterMemberRow5", row5, spec_cfg, 75, "");

    // Row 6: reducible filter membership in `Init`.
    let row6 = r#"---- MODULE FilterMemberRow6 ----
EXTENDS Integers
VARIABLE x
Init == x \in {0} /\ x \notin {y \in {5} : <<1>>[2] = y}
Next == x < 2 /\ x' = x + 1
Spec == Init /\ [][Next]_x
Inv == TRUE
====
"#;
    check_both_modes("FilterMemberRow6", row6, spec_cfg, 75, "");

    // Row 7: reducible filter nested in another set.
    let row7 = r#"---- MODULE FilterMemberRow7 ----
EXTENDS Integers
VARIABLE x
Init == x = 0
Next == x < 2 /\ x' = x + 1
Spec == Init /\ [][Next]_x
Inv == \A S \in {{y \in {5} : <<1>>[2] = y}} : x \notin S
====
"#;
    check_both_modes("FilterMemberRow7", row7, spec_cfg, 75, "");

    // Row 8: reducible filter in `\subseteq`.
    let row8 = r#"---- MODULE FilterMemberRow8 ----
EXTENDS Integers
VARIABLE x
Init == x = 0
Next == x < 2 /\ x' = x + 1
Spec == Init /\ [][Next]_x
Inv == {y \in {5} : <<1>>[2] = y} \subseteq {5}
====
"#;
    check_both_modes("FilterMemberRow8", row8, spec_cfg, 75, "");

    // Row 9: infinite non-reducible `Nat` domain stays lazy and exits 0.
    let row9 = r#"---- MODULE FilterMemberRow9 ----
EXTENDS Integers
VARIABLE x
Init == x = 0
Next == x < 2 /\ x' = x + 1
Spec == Init /\ [][Next]_x
Inv == x \notin {y \in Nat : y > 3 /\ <<1>>[2] = y}
====
"#;
    check_both_modes("FilterMemberRow9", row9, spec_cfg, 0, "No error has been found");

    // Perturbation: interval domain `1..3` is reducible -> evaluates `y = 3` and errors.
    let interval_case = r#"---- MODULE FilterMemberInterval ----
EXTENDS Integers
VARIABLE x
Init == x = 0
Next == UNCHANGED x
Inv == x \notin {y \in 1..3 : 1 \div (y - 3) = 0}
====
"#;
    check_both_modes("FilterMemberInterval", interval_case, init_next_cfg, 75, "The second argument of \\div is 0.");

    // Perturbation: tuple destructuring binder over reducible set.
    let tuple_reducible = r#"---- MODULE FilterMemberTupleReducible ----
EXTENDS Integers
VARIABLE p
Init == p = <<1, 0>>
Next == UNCHANGED p
Inv == p \notin {<<a, b>> \in {<<2, 0>>} : 1 \div b = 1}
====
"#;
    check_both_modes("FilterMemberTupleReducible", tuple_reducible, init_next_cfg, 75, "The second argument of \\div is 0.");

    // Perturbation: non-boolean predicate over reducible set errors even when LHS is absent.
    let non_bool_pred = r#"---- MODULE FilterMemberNonBool ----
EXTENDS Integers
VARIABLE x
Init == x = 0
Next == UNCHANGED x
Inv == x \notin {y \in {5} : y + 1}
====
"#;
    check_both_modes("FilterMemberNonBool", non_bool_pred, init_next_cfg, 75, "");

    // Perturbation: volatile predicate (`PrintT`) over reducible set still runs.
    let volatile_pred = r#"---- MODULE FilterMemberVolatile ----
EXTENDS Integers, TLC
VARIABLE x
Init == x = 0
Next == UNCHANGED x
Inv == x \notin {y \in {5} : PrintT("filter-side-effect") /\ y = 5}
====
"#;
    check_both_modes("FilterMemberVolatile", volatile_pred, init_next_cfg, 0, "filter-side-effect");

    // Perturbation: non-reducible finite lazy sets (`\X`, `SUBSET`, `[a : S]`,
    // `[D -> R]`, `Seq(T)`, and dynamic `\X`) stay lazy `SetPredValue`.
    let lazy_finite_sets = r#"---- MODULE FilterMemberLazyFinite ----
EXTENDS Integers, Sequences
VARIABLE x, p, s, r, f, q
Init ==
  /\ x = 0
  /\ p = <<1, 0>>
  /\ s = {1}
  /\ r = [a |-> 1]
  /\ f = [i \in {1} |-> 1]
  /\ q = <<1>>
Next == UNCHANGED <<x, p, s, r, f, q>>
Inv ==
  /\ <<1, 0>> \notin {<<a, b>> \in ({1, 2} \X {0}) : a = 2 /\ 1 \div b = 1}
  /\ p \notin {<<a, b>> \in ({1, x + 2} \X {0}) : a = 2 /\ 1 \div b = 1}
  /\ s \notin {t \in SUBSET {1, 2} : 2 \in t /\ <<1>>[2] = 1}
  /\ r \notin {u \in [a : {1, 2}] : u.a = 2 /\ <<1>>[2] = 1}
  /\ f \notin {g \in [{1} -> {1, 2}] : g[1] = 2 /\ <<1>>[2] = 1}
  /\ q \notin {w \in Seq({1, 2}) : Len(w) = 2 /\ <<1>>[2] = 1}
====
"#;
    check_both_modes("FilterMemberLazyFinite", lazy_finite_sets, init_next_cfg, 0, "No error has been found");

    // Perturbation: incomparable LHS against empty reducible filter is FALSE without error.
    let incomparable_empty = r#"---- MODULE FilterMemberIncomparableEmpty ----
EXTENDS Integers
VARIABLE x
Init == x = "a"
Next == UNCHANGED x
Inv == x \notin {y \in {5} : y > 10} /\ x \notin {y \in 1..5 : FALSE}
====
"#;
    check_both_modes("FilterMemberIncomparableEmpty", incomparable_empty, init_next_cfg, 0, "No error has been found");

    // Perturbation: LHS-before-RHS error order (`x` fails before `{y \in S : P}` builds),
    // for both constant and state-dependent LHS expressions.
    let lhs_const_before_rhs = r#"---- MODULE FilterMemberLhsConstBeforeRhs ----
EXTENDS Integers
VARIABLE x
Init == x = 0
Next == UNCHANGED x
Inv == (1 \div 0) \in {y \in {5} : <<1>>[2] = y}
====
"#;
    check_both_modes("FilterMemberLhsConstBeforeRhs", lhs_const_before_rhs, init_next_cfg, 75, "The second argument of \\div is 0.");

    let lhs_var_before_rhs = r#"---- MODULE FilterMemberLhsVarBeforeRhs ----
EXTENDS Integers
VARIABLE x
Init == x = 0
Next == UNCHANGED x
Inv == (1 \div x) \in {y \in {5} : <<1>>[2] = y}
====
"#;
    check_both_modes("FilterMemberLhsVarBeforeRhs", lhs_var_before_rhs, init_next_cfg, 75, "The second argument of \\div is 0.");
}
