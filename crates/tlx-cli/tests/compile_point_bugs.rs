//! Regression tests for compiled-tier point bugs:
//! - C-3: saturating `u64` multiplication and unsigned loop bound in `Stmt::Repeat`
//!   across IR fast-exec, Cranelift JIT, and generated C;
//! - C-4: multi-bound quantifier iteration order (first variable fastest) and
//!   upfront domain validation across empty `{}` bounds;
//! - C-6: upfront rejection of numeric/string literal operator bodies in
//!   `SortSeq`, `SelectSeq`, `FoldFunction`, `FoldSeq`, and `FoldFunctionOnSet`.

use tlx_testkit::TempDir;

type Backend = (&'static str, &'static [&'static str], &'static [(&'static str, &'static str)]);

const BACKENDS: [Backend; 4] = [
    ("interp", &["-interp"], &[]),
    ("fast-ir", &["-compile"], &[("TLX_PRERUN_REUSE", "0"), ("TLX_NO_NATIVE", "1")]),
    ("jit", &["-compile"], &[("TLX_PRERUN_REUSE", "0"), ("TLX_JIT", "only"), ("TLX_JIT_VERIFY", "1")]),
    ("cgen", &["-compile"], &[("TLX_PRERUN_REUSE", "0"), ("TLX_JIT", "0"), ("TLX_NATIVE_SYNC", "1")]),
];

const BACKENDS_WITH_PARANOID: [Backend; 5] = [
    ("interp", &["-interp"], &[]),
    ("fast-ir", &["-compile"], &[("TLX_PRERUN_REUSE", "0"), ("TLX_NO_NATIVE", "1")]),
    ("jit", &["-compile"], &[("TLX_PRERUN_REUSE", "0"), ("TLX_JIT", "only"), ("TLX_JIT_VERIFY", "1")]),
    ("cgen", &["-compile"], &[("TLX_PRERUN_REUSE", "0"), ("TLX_JIT", "0"), ("TLX_NATIVE_SYNC", "1")]),
    ("paranoid", &["-compile"], &[("TLX_PRERUN_REUSE", "0"), ("TLX_PARANOID", "1")]),
];

fn check_backends(backends: &[Backend], name: &str, spec: &str, cfg: &str, extra_args: &[&str], expected_code: i32, expected_substr: &str) {
    let dir = TempDir::with_spec(name, spec, cfg);
    let tla = format!("{name}.tla");
    let cfg_file = format!("{name}.cfg");
    for &(backend, args, envs) in backends {
        let out = tlx_testkit::tlx!()
            .check(&tla)
            .cfg(&cfg_file)
            .args(["-workers", "1"])
            .args(extra_args)
            .args(args)
            .dir(&dir)
            .envs(envs.iter().copied())
            .run();
        let text = out.text();
        assert_eq!(out.code, expected_code, "{name} ({backend}): unexpected exit code\n{text}");
        if !expected_substr.is_empty() {
            assert!(text.contains(expected_substr), "{name} ({backend}): missing {expected_substr:?} in output:\n{text}");
        }
    }
}

fn check_all_backends(name: &str, spec: &str, cfg: &str, expected_code: i32, expected_substr: &str) {
    check_backends(&BACKENDS, name, spec, cfg, &[], expected_code, expected_substr);
}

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
