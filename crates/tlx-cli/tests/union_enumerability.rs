//! Upfront enumerability validation for composite lazy sets (`S \cup T`,
//! `S \ T`, `S \cap T`, `{x \in S : P}`, `S \X T`, `[a : S, ...]`, `[D -> R]`,
//! `SUBSET S`, `UNION S`) before streaming elements to callers (`Init`, `Next`,
//! `\E`, `\subseteq`).
//!
//! TLC constructs the entire `ValueEnumeration` tree in `.elements()` before
//! `nextElement()` yields its first element, while keeping filter predicates
//! over lazy enumerable bases unevaluated until reached.

use std::time::Duration;

use crate::common::{check_backends, check_backends_within, Backend, BACKENDS_WITH_PARANOID};

const ALL_MODES: [Backend; 7] = [
    ("tlc", &["-tlc"], &[]),
    ("tlc-interp", &["-tlc", "-interp"], &[]),
    BACKENDS_WITH_PARANOID[0],
    BACKENDS_WITH_PARANOID[1],
    BACKENDS_WITH_PARANOID[2],
    BACKENDS_WITH_PARANOID[3],
    BACKENDS_WITH_PARANOID[4],
];

const CFG_INV: &str = "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";
const CFG_NO_INV: &str = "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n";

#[test]
fn init_cup_validates_all_operands_up_front() {
    let cases = [
        (
            "CupRightDiff",
            r#"---- MODULE CupRightDiff ----
EXTENDS Integers
VARIABLE x
Init == x \in {1} \union (Int \ {0})
Next == UNCHANGED x
Inv == x # 1
====
"#,
            75,
            "Attempted to enumerate S \\ T when S:",
        ),
        (
            "CupLeftDiff",
            r#"---- MODULE CupLeftDiff ----
EXTENDS Integers
VARIABLE x
Init == x \in (Int \ {0}) \union {1}
Next == UNCHANGED x
Inv == x # 1
====
"#,
            75,
            "Attempted to enumerate S \\ T when S:",
        ),
        (
            "CupRightInt",
            r#"---- MODULE CupRightInt ----
EXTENDS Integers
VARIABLE x
Init == x \in {1} \union Int
Next == UNCHANGED x
Inv == x # 1
====
"#,
            75,
            "Attempted to enumerate S \\cup T",
        ),
        (
            "CupLeftInt",
            r#"---- MODULE CupLeftInt ----
EXTENDS Integers
VARIABLE x
Init == x \in Int \union {1}
Next == UNCHANGED x
Inv == x # 1
====
"#,
            75,
            "Attempted to enumerate S \\cup T",
        ),
        (
            "CupRightFilterInt",
            r#"---- MODULE CupRightFilterInt ----
EXTENDS Integers
VARIABLE x
Init == x \in {1} \union {y \in Int : y > 0}
Next == UNCHANGED x
Inv == x # 1
====
"#,
            75,
            "Attempted to enumerate { x \\in S : p(x) } when S:",
        ),
        (
            "CupRightFilterDiff",
            r#"---- MODULE CupRightFilterDiff ----
EXTENDS Integers
VARIABLE x
Init == x \in {1} \union {y \in (Int \ {0}) : y > 0}
Next == UNCHANGED x
Inv == x # 1
====
"#,
            75,
            "Attempted to enumerate S \\ T when S:",
        ),
        (
            "CupRightFilterIntDiffNat",
            r#"---- MODULE CupRightFilterIntDiffNat ----
EXTENDS Integers
VARIABLE x
Init == x \in {1} \union {y \in (Int \ Nat) : y > 0}
Next == UNCHANGED x
Inv == x # 1
====
"#,
            75,
            "Attempted to enumerate S \\ T when S:",
        ),
        // Filter over a lazy enumerable base (`SUBSET {1}`, `{1} \X {2}`,
        // `SUBSET {1} \ {{}}`) must NOT evaluate its predicate during upfront
        // enumerability validation: when `1` violates `Inv` first, exit 12.
        (
            "CupRightFilterLazySubset",
            r#"---- MODULE CupRightFilterLazySubset ----
EXTENDS Integers
VARIABLE x
Init == x \in {1} \union {y \in SUBSET {1} : CASE FALSE -> TRUE}
Next == UNCHANGED x
Inv == x # 1
====
"#,
            12,
            "Invariant Inv is violated",
        ),
        (
            "CupRightFilterLazyProd",
            r#"---- MODULE CupRightFilterLazyProd ----
EXTENDS Integers
VARIABLE x
Init == x \in {1} \union {y \in ({1} \X {2}) : CASE FALSE -> TRUE}
Next == UNCHANGED x
Inv == x # 1
====
"#,
            12,
            "Invariant Inv is violated",
        ),
        (
            "CupRightFilterLazyDiff",
            r#"---- MODULE CupRightFilterLazyDiff ----
EXTENDS Integers
VARIABLE x
Init == x \in {1} \union {y \in (SUBSET {1} \ {{}}) : CASE FALSE -> TRUE}
Next == UNCHANGED x
Inv == x # 1
====
"#,
            12,
            "Invariant Inv is violated",
        ),
        // Once streaming actually advances into the lazy filter, the predicate
        // error still surfaces.
        (
            "CupRightFilterLazyReached",
            r#"---- MODULE CupRightFilterLazyReached ----
EXTENDS Integers
VARIABLE x
Init == x \in {1} \union {y \in SUBSET {1} : CASE FALSE -> TRUE}
Next == UNCHANGED x
Inv == x # 2
====
"#,
            75,
            "CASE",
        ),
        // A filter over a reducible `{1, 2}` evaluates eagerly before `\union`,
        // matching TLC.
        (
            "CupRightFilterEagerReducible",
            r#"---- MODULE CupRightFilterEagerReducible ----
EXTENDS Integers
VARIABLE x
Init == x \in {1} \union {y \in {1, 2} : CASE FALSE -> TRUE}
Next == UNCHANGED x
Inv == x # 1
====
"#,
            75,
            "CASE",
        ),
    ];

    for (name, spec, code, substr) in cases {
        check_backends(&ALL_MODES, name, spec, CFG_INV, &[], code, substr);
    }
}

#[test]
fn next_exists_and_subseteq_validate_up_front_across_backends() {
    let cases = [
        (
            "NextCupDiff",
            r#"---- MODULE NextCupDiff ----
EXTENDS Integers
VARIABLE x
Init == x = 0
Next == x' \in {x + 1} \union (Int \ {x})
Inv == x # 1
====
"#,
            CFG_INV,
            75,
            "Attempted to enumerate S \\ T when S:",
        ),
        (
            "NextCupLazyFilter",
            r#"---- MODULE NextCupLazyFilter ----
EXTENDS Integers
VARIABLE x
Init == x = 0
Next == x' \in {x + 1} \union {y \in SUBSET {x} : CASE FALSE -> TRUE}
Inv == x # 1
====
"#,
            CFG_INV,
            12,
            "Invariant Inv is violated",
        ),
        (
            "NextExistsCupDiff",
            r#"---- MODULE NextExistsCupDiff ----
EXTENDS Integers
VARIABLE x
Init == x = 0
Next == \E y \in {x + 1} \union (Int \ {x}) : y = 1 /\ x' = y
Inv == x # 1
====
"#,
            CFG_INV,
            75,
            "Attempted to enumerate S \\ T when S:",
        ),
        (
            "InvExistsCupDiff",
            r#"---- MODULE InvExistsCupDiff ----
EXTENDS Integers
VARIABLE x
Init == x = 0
Next == x' = 1
Inv == \E y \in {1} \union (Int \ {0}) : y = 1
====
"#,
            CFG_INV,
            75,
            "Attempted to enumerate S \\ T when S:",
        ),
        (
            "SubsetEqCupDiff",
            r#"---- MODULE SubsetEqCupDiff ----
EXTENDS Integers
VARIABLE x
Init == x = 0
Next == x' = 1
Inv == ~( ({1} \union (Int \ {0})) \subseteq {2} )
====
"#,
            CFG_INV,
            75,
            "Attempted to enumerate S \\ T when S:",
        ),
        (
            "SubsetEqCupLazyFilter",
            r#"---- MODULE SubsetEqCupLazyFilter ----
EXTENDS Integers
VARIABLE x
Init == x = 0
Next == x' = 1
Inv == ~( ({1} \union {y \in SUBSET {1} : CASE FALSE -> TRUE}) \subseteq {2} )
====
"#,
            CFG_INV,
            0,
            "Model checking completed. No error has been found.",
        ),
    ];

    for (name, spec, cfg, code, substr) in cases {
        check_backends(&ALL_MODES, name, spec, cfg, &[], code, substr);
    }
}

#[test]
fn negative_and_composite_perturbation_invariance() {
    // Diff RHS is tested by membership only, never enumerated.
    check_backends(
        &ALL_MODES,
        "DiffRhsNonEnumerableValid",
        r#"---- MODULE DiffRhsNonEnumerableValid ----
EXTENDS Integers
VARIABLE x
Init ==
    \/ x \in ({1} \ Int) \union ({1, 2} \ {y \in Int : y > 1})
    \/ x \in ({y \in [a : {1, 2}] : y.a = 1} \ [a : Int])
Next == UNCHANGED x
Inv == x = 1
====
"#,
        CFG_INV,
        &[],
        0,
        "Model checking completed. No error has been found.",
    );

    // Nested 3-way unions, products, records, function sets, powersets,
    // intersections, and UNION all reject non-enumerable operands before
    // streaming early elements.
    let failing = [
        (
            "NestedThreeWayCup",
            r#"---- MODULE NestedThreeWayCup ----
EXTENDS Integers
VARIABLE x
Init == x \in ({1} \union {2}) \union ({3} \union {y \in (Nat \ {0}) : y > 0})
Next == UNCHANGED x
Inv == x # 1
====
"#,
            "Attempted to enumerate S \\ T when S:",
        ),
        (
            "ProductWithDiff",
            r#"---- MODULE ProductWithDiff ----
EXTENDS Integers
VARIABLE x
Init == x \in {<<1, 1>>} \union ({1} \X (Int \ {0}))
Next == UNCHANGED x
Inv == x # <<1, 1>>
====
"#,
            "Attempted to enumerate S \\ T when S:",
        ),
        (
            "ProductWithSubsetDiff",
            r#"---- MODULE ProductWithSubsetDiff ----
EXTENDS Integers
VARIABLE x
Init == x \in {<<1, {}>>} \union ({1} \X SUBSET (Int \ {0}))
Next == UNCHANGED x
Inv == x # <<1, {}>>
====
"#,
            "Attempted to enumerate S \\ T when S:",
        ),
        (
            "SubsetOfCupDiff",
            r#"---- MODULE SubsetOfCupDiff ----
EXTENDS Integers
VARIABLE x
Init == x \in SUBSET ({1} \union (Int \ {0}))
Next == UNCHANGED x
Inv == x # {}
====
"#,
            "Attempted to enumerate S \\ T when S:",
        ),
        (
            "CupSubsetDiff",
            r#"---- MODULE CupSubsetDiff ----
EXTENDS Integers
VARIABLE x
Init == x \in {{}} \union SUBSET (Int \ {0})
Next == UNCHANGED x
Inv == x # {}
====
"#,
            "Attempted to enumerate S \\ T when S:",
        ),
        (
            "CupFcnNonEmptyDomDiffRange",
            r#"---- MODULE CupFcnNonEmptyDomDiffRange ----
EXTENDS Integers
VARIABLE x
Init == x \in {<<1>>} \union [{1} -> (Int \ {0})]
Next == UNCHANGED x
Inv == x # <<1>>
====
"#,
            "Attempted to enumerate S \\ T when S:",
        ),
        (
            "FcnCupDiffDomEmptyRange",
            r#"---- MODULE FcnCupDiffDomEmptyRange ----
EXTENDS Integers
VARIABLE x
Init == x \in [({1} \union (Int \ {0})) -> {}]
Next == UNCHANGED x
Inv == TRUE
====
"#,
            "Attempted to enumerate S \\ T when S:",
        ),
        (
            "CupRecordDiff",
            r#"---- MODULE CupRecordDiff ----
EXTENDS Integers
VARIABLE x
Init == x \in {[a |-> 1, b |-> 1]} \union [a: {1}, b: Int \ {0}]
Next == UNCHANGED x
Inv == x # [a |-> 1, b |-> 1]
====
"#,
            "Attempted to enumerate S \\ T when S:",
        ),
        (
            "CupCapDiffLeft",
            r#"---- MODULE CupCapDiffLeft ----
EXTENDS Integers
VARIABLE x
Init == x \in {1} \union ((Int \ {0}) \cap SUBSET {1})
Next == UNCHANGED x
Inv == x # 1
====
"#,
            "Attempted to enumerate S \\ T when S:",
        ),
        (
            "CupUnionFirstDiff",
            r#"---- MODULE CupUnionFirstDiff ----
EXTENDS Integers
VARIABLE x
Init == x \in {1} \union UNION {Int \ {0}}
Next == UNCHANGED x
Inv == x # 1
====
"#,
            "Attempted to enumerate S \\ T when S:",
        ),
        (
            "CupUnionFirstInt",
            r#"---- MODULE CupUnionFirstInt ----
EXTENDS Integers
VARIABLE x
Init == x \in {1} \union UNION {Int}
Next == UNCHANGED x
Inv == x # 1
====
"#,
            "Attempted to enumerate UNION(s), but some element of s is nonenumerable.",
        ),
    ];

    for (name, spec, substr) in failing {
        check_backends(&ALL_MODES, name, spec, CFG_INV, &[], 75, substr);
    }

    // Empty product / record / function-domain / UNION operands remain valid
    // without touching non-enumerable siblings (matching TLC).
    let valid_empty = [
        (
            "EmptyProductDiff",
            r#"---- MODULE EmptyProductDiff ----
EXTENDS Integers
VARIABLE x
Init == x \in {<<1, 1>>} \union ({} \X (Int \ {0}))
Next == UNCHANGED x
Inv == x # <<1, 1>>
====
"#,
            CFG_INV,
            12,
            "Invariant Inv is violated",
        ),
        (
            "EmptyProductSubsetDiff",
            r#"---- MODULE EmptyProductSubsetDiff ----
EXTENDS Integers
VARIABLE x
Init == x \in {<<{}, 1>>} \union ((SUBSET (Int \ {0})) \X {})
Next == UNCHANGED x
Inv == x # <<{}, 1>>
====
"#,
            CFG_INV,
            12,
            "Invariant Inv is violated",
        ),
        (
            "EmptyDomFcnDiff",
            r#"---- MODULE EmptyDomFcnDiff ----
EXTENDS Integers
VARIABLE x
Init == x \in [{} -> (Int \ {0})]
Next == UNCHANGED x
====
"#,
            CFG_NO_INV,
            0,
            "Model checking completed. No error has been found.",
        ),
        (
            "EmptyRecordFieldDiff",
            r#"---- MODULE EmptyRecordFieldDiff ----
EXTENDS Integers
VARIABLE x
Init == x \in [a: {}, b: Int \ {0}]
Next == UNCHANGED x
====
"#,
            CFG_NO_INV,
            0,
            "Model checking completed. No error has been found.",
        ),
        (
            "EmptyUnionOuter",
            r#"---- MODULE EmptyUnionOuter ----
EXTENDS Integers
VARIABLE x
Init == x \in {1} \union UNION ({y \in SUBSET {1} : FALSE})
Next == UNCHANGED x
Inv == x # 1
====
"#,
            CFG_INV,
            12,
            "Invariant Inv is violated",
        ),
    ];

    for (name, spec, cfg, code, substr) in valid_empty {
        check_backends(&ALL_MODES, name, spec, cfg, &[], code, substr);
    }
}

#[test]
fn full_traversal_does_not_replay_effectful_prepared_bases() {
    // Upfront enumerator construction must carry its prepared base into
    // traversal rather than discarding and re-evaluating it: each effectful
    // filter over `SUBSET {1}` (`{}`, `{1}`) must run once (`TLCGet(0) = 2`)
    // across full initial-state enumeration, matching TLC.
    let cases = [
        (
            "CupSubsetEffectOnce",
            r#"---- MODULE CupSubsetEffectOnce ----
EXTENDS Naturals, TLC
VARIABLE x
Init == /\ TLCSet(0, 0)
        /\ x \in {{}} \cup SUBSET {q \in SUBSET {1} : TLCSet(0, TLCGet(0) + 1)}
Next == UNCHANGED x
Inv == TLCGet(0) = 2
====
"#,
            "9 states generated, 4 distinct states found",
        ),
        (
            "CupFilterSubsetEffectOnce",
            r#"---- MODULE CupFilterSubsetEffectOnce ----
EXTENDS Naturals, TLC
VARIABLE x
Init == /\ TLCSet(0, 0)
        /\ x \in {1} \cup {r \in SUBSET {q \in SUBSET {1} : TLCSet(0, TLCGet(0) + 1)} : TRUE}
Next == UNCHANGED x
Inv == TLCGet(0) = 2
====
"#,
            "10 states generated, 5 distinct states found",
        ),
        (
            "CupUnionInnerSubsetEffectOnce",
            r#"---- MODULE CupUnionInnerSubsetEffectOnce ----
EXTENDS Naturals, TLC
VARIABLE x
Init == /\ TLCSet(0, 0)
        /\ x \in {{}} \cup UNION {SUBSET {q \in SUBSET {1} : TLCSet(0, TLCGet(0) + 1)}}
Next == UNCHANGED x
Inv == TLCGet(0) = 2
====
"#,
            "9 states generated, 4 distinct states found",
        ),
        (
            "CupDiffSubsetEffectOnce",
            r#"---- MODULE CupDiffSubsetEffectOnce ----
EXTENDS Naturals, TLC
VARIABLE x
Init == /\ TLCSet(0, 0)
        /\ x \in {{}} \cup (SUBSET {q \in SUBSET {1} : TLCSet(0, TLCGet(0) + 1)} \ {{}})
Next == UNCHANGED x
Inv == TLCGet(0) = 2
====
"#,
            "8 states generated, 4 distinct states found",
        ),
        (
            "CupCapSubsetEffectOnce",
            r#"---- MODULE CupCapSubsetEffectOnce ----
EXTENDS Naturals, TLC
VARIABLE x
Init == /\ TLCSet(0, 0)
        /\ x \in {{}} \cup (SUBSET {q \in SUBSET {1} : TLCSet(0, TLCGet(0) + 1)} \cap SUBSET {{}})
Next == UNCHANGED x
Inv == TLCGet(0) = 2
====
"#,
            "5 states generated, 2 distinct states found",
        ),
        (
            "CupProductSubsetEffectOnce",
            r#"---- MODULE CupProductSubsetEffectOnce ----
EXTENDS Naturals, TLC
VARIABLE x
Init == /\ TLCSet(0, 0)
        /\ x \in {<<1, {}>>} \cup ({1, 2} \X SUBSET {q \in SUBSET {1} : TLCSet(0, TLCGet(0) + 1)})
Next == UNCHANGED x
Inv == TLCGet(0) = 2
====
"#,
            "17 states generated, 8 distinct states found",
        ),
        (
            "CupFcnSubsetEffectOnce",
            r#"---- MODULE CupFcnSubsetEffectOnce ----
EXTENDS Naturals, TLC
VARIABLE x
Init == /\ TLCSet(0, 0)
        /\ x \in {<<{}>>} \cup [{1} -> SUBSET {q \in SUBSET {1} : TLCSet(0, TLCGet(0) + 1)}]
Next == UNCHANGED x
Inv == TLCGet(0) = 2
====
"#,
            "9 states generated, 4 distinct states found",
        ),
        (
            "CupKSubsetEffectOnce",
            r#"---- MODULE CupKSubsetEffectOnce ----
EXTENDS Naturals, FiniteSetsExt, TLC
VARIABLE x
Init == /\ TLCSet(0, 0)
        /\ x \in {{}} \cup kSubset(1, {q \in SUBSET {1} : TLCSet(0, TLCGet(0) + 1)})
Next == UNCHANGED x
Inv == TLCGet(0) = 2
====
"#,
            "6 states generated, 3 distinct states found",
        ),
    ];

    for (name, spec, counts_substr) in cases {
        check_backends(&ALL_MODES, name, spec, CFG_INV, &[], 0, counts_substr);
    }
}

#[test]
fn filtered_union_pulls_first_member_without_replay() {
    let error_cases = [
        (
            "CupUnionFilteredRecord",
            r#"---- MODULE CupUnionFilteredRecord ----
EXTENDS Naturals, TLC
VARIABLE x
Init == x \in {1} \cup UNION {r \in [a : {1}] : r.a > 0}
Next == UNCHANGED x
Inv == x # 1
====
"#,
            "nonenumerable",
        ),
        (
            "CupUnionFilteredCaseError",
            r#"---- MODULE CupUnionFilteredCaseError ----
EXTENDS Naturals, TLC
VARIABLE x
Init == x \in {1} \cup UNION {s \in SUBSET {1} : CASE FALSE -> TRUE}
Next == UNCHANGED x
Inv == x # 1
====
"#,
            "CASE",
        ),
        (
            "CupUnionFilteredLazyProduct",
            r#"---- MODULE CupUnionFilteredLazyProduct ----
EXTENDS Naturals, TLC
VARIABLE x
Init == x \in {1} \cup UNION {p \in ((SUBSET {1}) \X {2}) : p[1] = {1}}
Next == UNCHANGED x
Inv == x # 1
====
"#,
            "nonenumerable",
        ),
        (
            "CupUnionFilteredLazyFcn",
            r#"---- MODULE CupUnionFilteredLazyFcn ----
EXTENDS Naturals, TLC
VARIABLE x
Init == x \in {1} \cup UNION {f \in [{1, 2} -> SUBSET {1}] : f[1] = {1}}
Next == UNCHANGED x
Inv == x # 1
====
"#,
            "nonenumerable",
        ),
        (
            "CupUnionCupOfFilters",
            r#"---- MODULE CupUnionCupOfFilters ----
EXTENDS Naturals, TLC
VARIABLE x
Init == x \in {1} \cup UNION ({s \in SUBSET {1} : FALSE} \cup {r \in [a : {1}] : r.a = 1})
Next == UNCHANGED x
Inv == x # 1
====
"#,
            "nonenumerable",
        ),
    ];

    for (name, spec, substr) in error_cases {
        check_backends(&ALL_MODES, name, spec, CFG_INV, &[], 75, substr);
    }

    // Effectful filter inside UNION: rejecting `{}` and accepting `{1}` during
    // upfront UNION preparation must advance the base without replaying `{1}`.
    check_backends(
        &ALL_MODES,
        "CupUnionFilterRejectFirstEffectOnce",
        r#"---- MODULE CupUnionFilterRejectFirstEffectOnce ----
EXTENDS Naturals, TLC
VARIABLE x
Init == /\ TLCSet(0, 0)
        /\ x \in {0} \cup UNION {s \in SUBSET {1} : TLCSet(0, TLCGet(0) + 1) /\ s = {1}}
Next == UNCHANGED x
Inv == TLCGet(0) = 2
====
"#,
        CFG_INV,
        &[],
        0,
        "4 states generated, 2 distinct states found",
    );

    // Filtered kSubset inside UNION: rejecting earlier combinations before
    // accepting `{1, 4}` must advance cleanly and visit all remaining elements.
    check_backends(
        &ALL_MODES,
        "CupUnionFilteredKSubset",
        r#"---- MODULE CupUnionFilteredKSubset ----
EXTENDS Naturals, FiniteSetsExt
VARIABLE x
Init == x \in {1} \cup UNION {s \in kSubset(2, 1..4) : 4 \in s}
Next == UNCHANGED x
Inv == x \in 1..4
====
"#,
        CFG_INV,
        &[],
        0,
        "11 states generated, 4 distinct states found",
    );
}

#[test]
fn nested_structural_emptiness_probes_without_materializing_subsets() {
    let valid_cases = [
        (
            "CupNestedRecordEmptyProduct",
            r#"---- MODULE CupNestedRecordEmptyProduct ----
EXTENDS Integers, TLC
VARIABLE x
F == {y \in SUBSET {1} : y = {}}
P == [a : SUBSET (Int \ {0}), b : F]
Init == x \in {1} \cup (P \X {})
Next == UNCHANGED x
Inv == x = 1
====
"#,
            "2 states generated, 1 distinct states found",
        ),
        (
            "CupNestedProductEmptyProduct",
            r#"---- MODULE CupNestedProductEmptyProduct ----
EXTENDS Integers, TLC
VARIABLE x
F == {y \in SUBSET {1} : y = {}}
P == (SUBSET (Int \ {0})) \X F
Init == x \in {1} \cup (P \X {})
Next == UNCHANGED x
Inv == x = 1
====
"#,
            "2 states generated, 1 distinct states found",
        ),
        (
            "CupNestedFcnEmptyProduct",
            r#"---- MODULE CupNestedFcnEmptyProduct ----
EXTENDS Integers, TLC
VARIABLE x
F == {y \in SUBSET {1} : y = {}}
P == [F -> SUBSET (Int \ {0})]
Init == x \in {1} \cup (P \X {})
Next == UNCHANGED x
Inv == x = 1
====
"#,
            "2 states generated, 1 distinct states found",
        ),
        (
            "CupNestedFcnDomSubEmptyProduct",
            r#"---- MODULE CupNestedFcnDomSubEmptyProduct ----
EXTENDS Integers, TLC
VARIABLE x
F == {y \in SUBSET {1} : y = {}}
P == [SUBSET (Int \ {0}) -> F]
Init == x \in {1} \cup (P \X {})
Next == UNCHANGED x
Inv == x = 1
====
"#,
            "2 states generated, 1 distinct states found",
        ),
        (
            "NestedRecordNonEmptyProductNoReplay",
            r#"---- MODULE NestedRecordNonEmptyProductNoReplay ----
EXTENDS Naturals, TLC
VARIABLE x
P == [a : {1}, b : ({2} \cup SUBSET {q \in SUBSET {1} : TLCSet(0, TLCGet(0) + 1)})]
Init == /\ TLCSet(0, 0)
        /\ x \in (P \X {3})
Next == UNCHANGED x
Inv == TLCGet(0) = 2
====
"#,
            "10 states generated, 5 distinct states found",
        ),
    ];

    for (name, spec, counts_substr) in valid_cases {
        check_backends(&ALL_MODES, name, spec, CFG_INV, &[], 0, counts_substr);
    }

    // Probed lazy function domains must honor `-maxSetSize`, failing up front
    // with exit 75 instead of allocating past the configured bound.
    check_backends(
        &ALL_MODES,
        "FcnDomainRespectsMaxSetSize",
        r#"---- MODULE FcnDomainRespectsMaxSetSize ----
EXTENDS Naturals
VARIABLE x
D == {s \in SUBSET (1..5) : s # {}}
Init == x \in [D -> {0}]
Next == UNCHANGED x
Inv == TRUE
====
"#,
        CFG_INV,
        &["-maxSetSize", "10"],
        75,
        "too many elements",
    );

    // Filtered UNION over a large powerset must preserve SubsetPred pruning
    // across both the upfront first-member pull and traversal continuation.
    let pruned_modes = &ALL_MODES[..ALL_MODES.len() - 1];
    check_backends(
        pruned_modes,
        "UnionFilteredPowersetPruned20",
        r#"---- MODULE UnionFilteredPowersetPruned20 ----
EXTENDS Naturals, FiniteSets
VARIABLE x
Init == x \in UNION {s \in SUBSET (1..20) : Cardinality(s) = 20}
Next == UNCHANGED x
Inv == x \in 1..20
====
"#,
        CFG_INV,
        &[],
        0,
        "40 states generated, 20 distinct states found",
    );
    check_backends(
        pruned_modes,
        "UnionFilteredPowersetPrunedMulti",
        r#"---- MODULE UnionFilteredPowersetPrunedMulti ----
EXTENDS Naturals, FiniteSets
VARIABLE x
Init == x \in UNION {s \in UNION {SUBSET (1..5), SUBSET (1..20)} : Cardinality(s) = 20}
Next == UNCHANGED x
Inv == x \in 1..20
====
"#,
        CFG_INV,
        &[],
        0,
        "40 states generated, 20 distinct states found",
    );
    check_backends(
        &ALL_MODES,
        "UnionFilteredPowersetPrunedSmallParanoid",
        r#"---- MODULE UnionFilteredPowersetPrunedSmallParanoid ----
EXTENDS Naturals, FiniteSets
VARIABLE x
Init == x \in UNION {s \in SUBSET (1..6) : Cardinality(s) >= 5}
Next == UNCHANGED x
Inv == x \in 1..6
====
"#,
        CFG_INV,
        &[],
        0,
        "42 states generated, 6 distinct states found",
    );

    // Sequence-filter fast path must preserve lazy streaming when the range is
    // a custom filter whose later elements error or have effects: the first
    // valid sequence `<<{}>>` must violate `Inv` (exit 12) before the later
    // `CASE FALSE -> TRUE` runs.
    let seq_early_stop = [
        (
            "SeqFilterLazyRangeEarlyStop",
            r#"---- MODULE SeqFilterLazyRangeEarlyStop ----
EXTENDS Naturals, Sequences, FiniteSets
VARIABLE x
R == {s \in SUBSET {1, 2, 3} : IF Cardinality(s) < 2 THEN TRUE ELSE CASE FALSE -> TRUE}
Init == x \in {t \in [1..1 -> R] : Len(t) = 1}
Next == UNCHANGED x
Inv == x # <<{}>>
====
"#,
        ),
        (
            "SeqFilterUnionLazyRangeEarlyStop",
            r#"---- MODULE SeqFilterUnionLazyRangeEarlyStop ----
EXTENDS Naturals, Sequences, FiniteSets
VARIABLE x
R == {s \in SUBSET {1, 2, 3} : IF Cardinality(s) < 2 THEN TRUE ELSE CASE FALSE -> TRUE}
Init == x \in {t \in UNION {[1..1 -> R]} : Len(t) = 1}
Next == UNCHANGED x
Inv == x # <<{}>>
====
"#,
        ),
    ];
    for (name, spec) in seq_early_stop {
        check_backends(&ALL_MODES, name, spec, CFG_INV, &[], 12, "Invariant Inv is violated");
    }

    // Pure composite finite alphabet (`UNION {0..1, 1..2}`) must retain
    // `SeqPred` pruning on long sequence domains (`4^16` raw sequences pruned
    // immediately from the alphabet).
    check_backends(
        pruned_modes,
        "SeqFilterUnionIntervalAlphabetPruned",
        r#"---- MODULE SeqFilterUnionIntervalAlphabetPruned ----
EXTENDS Naturals, Sequences
VARIABLE x
AlphabetSet == UNION {0..1, 1..2}
Init == x = <<0>> \/ x \in {t \in [1..16 -> AlphabetSet] : t[1] = 9}
Next == UNCHANGED x
Inv == x[1] # 2
====
"#,
        CFG_INV,
        &[],
        0,
        "2 states generated, 1 distinct states found",
    );

    // `kSubset(0, S)` evaluates `hasNoElements()` (`isFinite(S) && size(S) < 0`)
    // up front: finite bases with overflowing cardinality (`SUBSET (1..31)`)
    // fail with exit 75 before yielding `{}`, while `kSubset(0, Nat)` stays valid.
    check_backends(
        &ALL_MODES,
        "KSubsetZeroOverflowBase",
        r#"---- MODULE KSubsetZeroOverflowBase ----
EXTENDS Naturals, FiniteSetsExt
VARIABLE x
Init == x \in kSubset(0, SUBSET (1..31))
Next == UNCHANGED x
Inv == x = {}
====
"#,
        CFG_INV,
        &[],
        75,
        "Overflow",
    );
    check_backends(
        &ALL_MODES,
        "KSubsetZeroNatValid",
        r#"---- MODULE KSubsetZeroNatValid ----
EXTENDS Naturals, FiniteSetsExt
VARIABLE x
Init == x \in kSubset(0, Nat)
Next == UNCHANGED x
Inv == x = {}
====
"#,
        CFG_INV,
        &[],
        0,
        "2 states generated, 1 distinct states found",
    );
}

#[test]
fn quantifier_constant_bound_enumerability_matches_tlc_and_interp() {
    // Include explicit `-tlc -compile` with `TLX_PRERUN_REUSE=0` alongside
    // `ALL_MODES` so tiny specs cannot mask compiled-tier regressions behind
    // interpreted pre-run reuse.
    const MODES: [Backend; 8] = [
        ALL_MODES[0],
        ("tlc-compile", &["-tlc", "-compile"], &[("TLX_PRERUN_REUSE", "0")]),
        ALL_MODES[1],
        ALL_MODES[2],
        ALL_MODES[3],
        ALL_MODES[4],
        ALL_MODES[5],
        ALL_MODES[6],
    ];
    let spec_with = |name: &str, next: &str, inv: &str| {
        format!(
            "---- MODULE {name} ----\n\
             EXTENDS Integers, FiniteSets\n\
             VARIABLE x\n\
             Init == x = 0\n\
             {next}\n\
             Spec == Init /\\ [][Next]_x\n\
             {inv}\n\
             ====\n"
        )
    };
    let cfg_spec = "SPECIFICATION Spec\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";
    let default_next = "Next == x < 2 /\\ x' = x + 1";
    let fcn_err = "Attempted to enumerate a set of the form [D -> R]";

    let failing_cases: [(&str, &str, &str, &str); 22] = [
        // All 11 upstream rows.
        ("QuantEmptyFcnInt", default_next, "Inv == \\A a \\in {}, b \\in [Int -> {1}] : TRUE", fcn_err),
        ("QuantEmptyFcnNat", default_next, "Inv == \\A a \\in {}, b \\in [Nat -> {1}] : TRUE", fcn_err),
        ("QuantNotExistsEmptyFcnInt", default_next, "Inv == ~\\E a \\in {}, b \\in [Int -> {1}] : TRUE", fcn_err),
        ("QuantEmptyFcnVarRange", default_next, "Inv == \\A a \\in {}, b \\in [Int -> {x}] : TRUE", fcn_err),
        ("QuantEmptyFcnTwoElemRange", default_next, "Inv == \\A a \\in {}, b \\in [Int -> {1, 2}] : TRUE", fcn_err),
        ("QuantNonEmptyFcnInt", default_next, "Inv == \\A a \\in {1}, b \\in [Int -> {1}] : TRUE", fcn_err),
        ("QuantSingleFcnInt", default_next, "Inv == \\A b \\in [Int -> {1}] : TRUE", fcn_err),
        ("QuantFcnIntBeforeEmpty", default_next, "Inv == \\A b \\in [Int -> {1}], a \\in {} : TRUE", fcn_err),
        ("QuantSetMapEmptyFcnInt", default_next, "Inv == { a : a \\in {}, b \\in [Int -> {1}] } = {}", fcn_err),
        (
            "QuantNextGuardEmptyFcnInt",
            "Next == x < 2 /\\ (\\A a \\in {}, b \\in [Int -> {1}] : TRUE) /\\ x' = x + 1",
            "Inv == TRUE",
            fcn_err,
        ),
        (
            "QuantNextExistsEmptyFcnInt",
            "Next == x < 2 /\\ ((\\E a \\in {}, b \\in [Int -> {1}] : x' = 5) \\/ x' = x + 1)",
            "Inv == TRUE",
            fcn_err,
        ),
        // Syntactic perturbations: 3+ binders (first/middle/last), dynamic
        // empty bounds, wrapped singleton function sets, STRING domain, and
        // action `\E` / branching `\A` with dynamic empty sibling bounds.
        ("QuantThreeBindersLast", default_next, "Inv == \\A a \\in {}, b \\in {0}, c \\in [Int -> {1}] : TRUE", fcn_err),
        ("QuantThreeBindersMiddle", default_next, "Inv == \\A a \\in {}, c \\in [Int -> {1}], b \\in {0} : TRUE", fcn_err),
        ("QuantThreeBindersFirst", default_next, "Inv == \\A c \\in [Int -> {1}], a \\in {}, b \\in {0} : TRUE", fcn_err),
        ("QuantDynEmptyBeforeFcnInt", default_next, "Inv == \\A a \\in 1..x, b \\in [Int -> {1}] : TRUE", fcn_err),
        ("QuantFcnIntBeforeDynEmpty", default_next, "Inv == \\A b \\in [Int -> {1}], a \\in 1..x : TRUE", fcn_err),
        ("QuantEmptyProductFcnInt", default_next, "Inv == \\A a \\in {}, b \\in ({1} \\X [Int -> {1}]) : TRUE", fcn_err),
        ("QuantEmptyRecordFcnNat", default_next, "Inv == \\A a \\in {}, b \\in [k : [Nat -> {1}]] : TRUE", fcn_err),
        ("QuantEmptyFcnString", default_next, "Inv == \\A a \\in {}, b \\in [STRING -> {\"a\"}] : TRUE", fcn_err),
        (
            "QuantNextExistsDynEmptyFcnInt",
            "Next == x < 2 /\\ ((\\E a \\in 1..x, b \\in [Int -> {1}] : x' = 5) \\/ x' = x + 1)",
            "Inv == TRUE",
            fcn_err,
        ),
        (
            "QuantNextRepeatForallEmptyFcnInt",
            "Next == x < 2 /\\ (\\A a \\in {}, b \\in [Int -> {1}] : (x = 0 \\/ x = 1)) /\\ x' = x + 1",
            "Inv == TRUE",
            fcn_err,
        ),
        (
            "QuantNextRepeatForallDynEmptyFcnInt",
            "Next == x < 2 /\\ (\\A a \\in 1..x, b \\in [Int -> {1}] : (x = 0 \\/ x = 1)) /\\ x' = x + 1",
            "Inv == TRUE",
            fcn_err,
        ),
    ];

    for (name, next, inv, substr) in failing_cases {
        let spec = spec_with(name, next, inv);
        check_backends(&MODES, name, &spec, cfg_spec, &[], 75, substr);
    }

    // `-maxSetSize` bound must not be folded away by an empty sibling bound.
    let max_set_spec = spec_with("QuantEmptyMaxSetSize", default_next, "Inv == \\A a \\in {}, b \\in [1..2 -> 1..4] : TRUE");
    check_backends(&MODES, "QuantEmptyMaxSetSize", &max_set_spec, cfg_spec, &["-maxSetSize", "10"], 75, "too many elements");

    // Positive controls that must succeed across all backends and modes.
    let ok_cases = [
        ("QuantEmptyRangeFcnSetOk", "Inv == \\A b \\in [Int -> {}] : FALSE"),
        ("QuantEmptyDomFcnSetOk", "Inv == \\A a \\in {}, b \\in [{} -> Int] : TRUE"),
        ("QuantDependentEmptyOuterOk", "Inv == \\A a \\in {} : \\A b \\in [Int -> {a}] : TRUE"),
        ("QuantDependentDynEmptyOuterOk", "Inv == x = 0 => (\\A a \\in 1..x : \\A b \\in [Int -> {a}] : TRUE)"),
        ("QuantCardinalityFcnIntSingletonOk", "Inv == Cardinality([Int -> {1}]) = 1 /\\ IsFiniteSet([Int -> {1}])"),
    ];
    for (name, inv) in ok_cases {
        let spec = spec_with(name, default_next, inv);
        check_backends(&MODES, name, &spec, cfg_spec, &[], 0, "Model checking completed. No error has been found.");
    }

    // Valid dynamic-empty first domain paired with a huge 10^16 sibling
    // product in a branching action `\A` must short-circuit the entire product
    // after upfront validation (bounded timeout prevents hangs across all
    // backends).
    let huge_empty_next = spec_with(
        "QuantRepeatForallDynEmptyHugeProduct",
        "Next == x < 1 /\\ (\\A a \\in 1..x, b, c, d, e \\in 1..10000 : (a = b \\/ c + d = e)) /\\ x' = x + 1",
        "Inv == x \\in 0..1",
    );
    check_backends_within(
        &MODES,
        "QuantRepeatForallDynEmptyHugeProduct",
        &huge_empty_next,
        cfg_spec,
        &[],
        Some(Duration::from_secs(15)),
        (0, "2 distinct states found"),
    );

    // `ENABLED` over a multi-bound branching `\A` with overlapping successful
    // branches (both 8x9 and asymmetric 64x2 / 2x64 where an inner `Repeat`
    // alone saturates `u64::MAX`) must accept its first witness immediately
    // across all backends (including closure IR / `TLX_NO_NATIVE=1`).
    let enabled_cases = [
        ("QuantRepeatForallEnabledOverlap8x9", "Inv == ENABLED ((\\A i \\in 1..8, j \\in 1..9 : (i > x \\/ j > x)) /\\ x' = x)"),
        ("QuantRepeatForallEnabledOverlap64x2", "Inv == ENABLED ((\\A i \\in 1..64, j \\in 1..2 : (i > x \\/ j > x)) /\\ x' = x)"),
        ("QuantRepeatForallEnabledOverlap2x64", "Inv == ENABLED ((\\A i \\in 1..2, j \\in 1..64 : (i > x \\/ j > x)) /\\ x' = x)"),
    ];
    for (name, inv) in enabled_cases {
        let spec = spec_with(name, "Next == x' = 1 - x", inv);
        check_backends_within(&MODES, name, &spec, cfg_spec, &[], Some(Duration::from_secs(15)), (12, "Invariant Inv is violated"));
    }
}
