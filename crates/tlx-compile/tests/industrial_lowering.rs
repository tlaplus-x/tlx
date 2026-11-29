//! Industrial hot paths must retain typed operations through quantifiers.
use tlx_testkit::{diff::Harness, module};

#[test]
fn log_entry_membership() {
    let src = module(
        "LogEntryMembership",
        r#"
EXTENDS Naturals, Sequences
VARIABLES log, committed
Init == log = <<[term |-> 1], [term |-> 2]>> /\ committed = {[index |-> 1, term |-> 1]}
Next == log' = Tail(log) /\ UNCHANGED committed
Entries(l) == {<<i, l[i].term>> : i \in DOMAIN l}
Contains(l, i, t) == <<i, t>> \in Entries(l)
Inv == \A e \in committed : Contains(log, e.index, e.term)
"#,
    );
    let h = Harness::new(&src, "INIT Init\nNEXT Next\nINVARIANT Inv\n");
    let mut report = h.run_reachable(10);
    h.run_random(&mut tlx_testkit::Rng::new(411), 100, &mut report);
    report.assert_ok("log entry membership");
    assert!(h.native.invariants.iter().all(|n| *n), "{:?}", h.not_native());
    assert!(!h.dump("Inv").contains("interp"), "{}", h.dump("Inv"));
}

#[test]
fn mapped_membership_retains_errors() {
    for (name, query) in [
        ("EmptyNeedleError", "<<1, 1 \\div 0>> \\in {<<i, i>> : i \\in DOMAIN q}"),
        ("LaterImageError", "<<1, 0>> \\in {<<i, 0 \\div (2 - i)>> : i \\in DOMAIN q}"),
        ("TupleTailError", "<<3, 0>> \\in {<<i, 0 \\div (2 - i)>> : i \\in DOMAIN q}"),
    ] {
        let body = format!(
            "EXTENDS Naturals, Sequences\nVARIABLE q\nInit == q = <<>>\nNext == Len(q) < 2 /\\ q' = Append(q, 1)\nInv == {query}\n"
        );
        let h = Harness::new(&module(name, &body), "INIT Init\nNEXT Next\nINVARIANT Inv\n");
        h.run_reachable(10).assert_ok(name);
        assert!(!h.dump("Inv").contains("interp"), "{}", h.dump("Inv"));
    }
}

#[test]
fn quorum_elements_stay_typed() {
    let src = module(
        "TypedQuorums",
        r#"
EXTENDS Naturals, FiniteSets
VARIABLES members, votes
Nodes == {1, 2, 3}
Quorums(S) == {q \in SUBSET S : Cardinality(q) * 2 > Cardinality(S)}
Init == members = Nodes /\ votes = {}
Next == \E q \in Quorums(members) : votes' = q /\ UNCHANGED members
Inv == \A q \in Quorums(members) : \A v \in q : v \in Nodes
"#,
    );
    let h = Harness::new(&src, "INIT Init\nNEXT Next\nINVARIANT Inv\n");
    assert!(h.not_native().is_empty(), "{:?}\n{}", h.not_native(), h.dump("Next"));
    h.run_reachable(20).assert_ok("typed quorums");
}

#[test]
fn powerset_filter_preserves_lazy_errors() {
    let src = module(
        "LazyQuorums",
        r#"
EXTENDS Naturals, FiniteSets
VARIABLE members
Init == members = {1, 2}
Next == UNCHANGED members
Q == {q \in SUBSET members : IF q = {} THEN TRUE ELSE 1 \div 0 = 0}
Inv == \E q \in Q : q = {}
"#,
    );
    let h = Harness::new(&src, "INIT Init\nNEXT Next\nINVARIANT Inv\n");
    h.run_reachable(5).assert_ok("lazy quorum filter");
}

#[test]
fn mapped_membership_retains_image_normalization_errors() {
    let src = module(
        "MappedNormalization",
        r#"
EXTENDS Naturals, Sequences
CONSTANT a
VARIABLE q
Init == q = <<>>
Next == Len(q) < 2 /\ q' = Append(q, 1)
Inv == ~(a \in {IF i = 1 THEN TRUE ELSE 1 : i \in DOMAIN q})
"#,
    );
    let h = Harness::new(&src, "INIT Init\nNEXT Next\nCONSTANT a = a\nINVARIANT Inv\n");
    h.run_reachable(5).assert_ok("mapped image normalization errors");
    let src = module(
        "MappedSetNormalization",
        r#"
EXTENDS Naturals
CONSTANT a
VARIABLE q
Init == q = {1, 2}
Next == UNCHANGED q
Images(s) == {IF i = 1 THEN TRUE ELSE 1 : i \in s}
Inv == ~(a \in Images(q))
"#,
    );
    let h = Harness::new(&src, "INIT Init\nNEXT Next\nCONSTANT a = a\nINVARIANT Inv\n");
    h.run_reachable(5).assert_ok("parameterized mapped set normalization errors");
}

#[test]
fn multi_mask_then_factors_deterministic_case_continuation() {
    let src = module(
        "MultiMaskThen",
        r#"
EXTENDS Integers
VARIABLES mode, x, y, sent, tail
MaybeFail(m) ==
    IF m = 1 THEN y' = y + 1
    ELSE UNCHANGED <<y, sent>>
Next ==
    /\ CASE mode = 0 -> /\ x' = 1 /\ MaybeFail(1)
         [] mode = 1 -> /\ x' = 2 /\ MaybeFail(2)
         [] mode = 2 -> /\ x' = 3 /\ y' = 0 /\ UNCHANGED sent
         [] mode = 3 -> /\ x' = 0 /\ MaybeFail(1)
         [] OTHER    -> /\ x' = x /\ UNCHANGED <<y, sent>>
    /\ mode' = (mode + 1) % 5
    /\ tail' = x' + y'
    /\ UNCHANGED sent
Init == mode = 0 /\ x = 0 /\ y = 0 /\ sent = 0 /\ tail = 0
"#,
    );
    let h = Harness::new(&src, "INIT Init\nNEXT Next\n");
    assert!(h.not_native().is_empty(), "{:?}\n{}", h.not_native(), h.dump("Next"));
    let ir = h.dump("Next");
    assert!(ir.contains("then"), "expected multi-mask Stmt::Then in lowered IR:\n{ir}");
    h.run_reachable(30).assert_ok("multi-mask Stmt::Then");
}

#[test]
fn strict_entry_param_sharing_deduplicates_pure_arg_and_preserves_semantics() {
    // Positive: expensive pure argument evaluated unconditionally at entry is shared once via Let.
    let src = module(
        "StrictParamShare",
        r#"
EXTENDS Integers
VARIABLES x, y, z
Expensive(n) ==
    (CHOOSE k \in 1..5 : k >= n /\ ~\E j \in 1..5 : j < k /\ j >= n) + 1
Update(a, b) ==
    /\ y' = b + 1
    /\ z' = IF b > a THEN b ELSE a
MaybeAdvance(old_v, new_v) ==
    IF new_v > old_v
    THEN /\ x' = new_v
         /\ Update(old_v, new_v)
    ELSE UNCHANGED <<x, y, z>>
Init == x = 1 /\ y = 0 /\ z = 0
Next ==
    LET old_v == x
        new_v == Expensive((x % 4) + 1)
    IN MaybeAdvance(old_v, new_v)
"#,
    );
    let h = Harness::new(&src, "INIT Init\nNEXT Next\n");
    assert!(h.not_native().is_empty(), "{:?}", h.not_native());
    let act_name = &h.actions[0].as_ref().expect("lowered action").name;
    let ir = h.dump(act_name);
    assert!(ir.contains("let "), "expected Stmt::Let for shared strict parameter:\n{ir}");
    assert_eq!(ir.matches("choose ").count(), 1, "expected Expensive(new_v) lowered once, got:\n{ir}");
    h.run_reachable(20).assert_ok("strict-entry parameter sharing");

    // Negative 1: guarded error argument must stay lazy and never fire when condition is FALSE.
    let lazy_err = module(
        "StrictParamLazyGuard",
        r#"
EXTENDS Integers
VARIABLES x, y
Op(c, bad) == IF c THEN x' = bad /\ y' = bad ELSE UNCHANGED <<x, y>>
Init == x = 0 /\ y = 0
Next == Op(FALSE, 1 \div 0)
"#,
    );
    let h_lazy = Harness::new(&lazy_err, "INIT Init\nNEXT Next\n");
    h_lazy.run_reachable(5).assert_ok("lazy guarded error parameter");

    // Negative 2: reversed parameter order preserves exact evaluation/error order.
    let rev_err = module(
        "StrictParamOrder",
        r#"
EXTENDS Integers
VARIABLES x, y
Op(first_p, second_p) ==
    IF second_p > first_p
    THEN x' = second_p /\ y' = first_p
    ELSE x' = first_p /\ y' = second_p
Init == x = 0 /\ y = 0
Next == Op(1 \div 0, [i \in {1} |-> i][2])
"#,
    );
    let h_rev = Harness::new(&rev_err, "INIT Init\nNEXT Next\n");
    h_rev.run_reachable(5).assert_ok("reversed strict parameter error order");

    // Negative 3: shifted-state parameter (primed directly or via helper) must not be frozen to s0.
    let shifted = module(
        "StrictParamShifted",
        r#"
EXTENDS Integers
VARIABLES x, y
Bump(q) == q' = q + 1
Direct(p) == IF p > 0 THEN x' = x + 1 /\ y' = y /\ p' > p ELSE UNCHANGED <<x, y>>
ViaHelper(p) == IF p >= 0 THEN Bump(p) /\ UNCHANGED y ELSE UNCHANGED <<x, y>>
Init == x = 1 /\ y = 0
Next == \/ Direct(x + 1)
        \/ ViaHelper(x)
"#,
    );
    let h_shift = Harness::new(&shifted, "INIT Init\nNEXT Next\n");
    h_shift.run_reachable(10).assert_ok("shifted-state parameter not hoisted");

    // Negative 4: volatile argument (`PrintT`) must not be hoisted and evaluated fewer times.
    let volatile_arg = module(
        "StrictParamVolatile",
        r#"
EXTENDS Integers, TLC
VARIABLES x, y
Op(p) == IF p THEN x' = (IF p THEN 1 ELSE 0) /\ y' = (IF p THEN 2 ELSE 0) ELSE UNCHANGED <<x, y>>
Init == x = 0 /\ y = 0
Next == Op(PrintT(x))
"#,
    );
    let h_vol = Harness::new(&volatile_arg, "INIT Init\nNEXT Next\n");
    h_vol.run_reachable(5).assert_ok("volatile parameter not hoisted");

    // Negative 5: indirect shifted-state uses (chained LET, LET forwarded to a
    // helper, LET function def, higher-order op param, forwarded OpArg, LET op
    // passed via OpArg, and nested LET in helper argument) must never freeze `p` to s0.
    let indirect_shifted_cases: &[(&str, &str)] = &[
        (
            "ChainedLetPrime",
            r#"
EXTENDS Integers
VARIABLES x, y
Op(p) ==
    IF p > 0 /\ p < 10
    THEN LET g == p
             f == g
         IN x' = x + 1 /\ y' = f'
    ELSE UNCHANGED <<x, y>>
Init == x = 1 /\ y = 0
Next == x < 3 /\ Op(x + 1)
"#,
        ),
        (
            "LetPassedToHelperPrime",
            r#"
EXTENDS Integers
VARIABLES x, y
PrimeOf(q) == q'
Op(p) ==
    IF p > 0 /\ p < 10
    THEN LET f == p
         IN x' = x + 1 /\ y' = PrimeOf(f)
    ELSE UNCHANGED <<x, y>>
Init == x = 1 /\ y = 0
Next == x < 3 /\ Op(x + 1)
"#,
        ),
        (
            "LetFnPrime",
            r#"
EXTENDS Integers
VARIABLES x, y
Op(p) ==
    IF p > 0 /\ p < 10
    THEN LET f[k \in {1}] == p
         IN x' = x + 1 /\ y' = f'[1]
    ELSE UNCHANGED <<x, y>>
Init == x = 1 /\ y = 0
Next == x < 3 /\ Op(x + 1)
"#,
        ),
        (
            "HigherOrderOpParamPrime",
            r#"
EXTENDS Integers
VARIABLES x, y
ApplyPrime(F(_)) == F(1)'
Op(p) ==
    IF p > 0 /\ p < 10
    THEN x' = x + 1 /\ y' = ApplyPrime(LAMBDA k : p + k)
    ELSE UNCHANGED <<x, y>>
Init == x = 1 /\ y = 0
Next == x < 3 /\ Op(x + 1)
"#,
        ),
        (
            "PassOpArgPrime",
            r#"
EXTENDS Integers
VARIABLES x, y
ApplyPrime(F(_)) == F(1)'
Pass(F(_)) == ApplyPrime(F)
Op(p) ==
    IF p > 0 /\ p < 10
    THEN x' = x + 1 /\ y' = Pass(LAMBDA k : p + k)
    ELSE UNCHANGED <<x, y>>
Init == x = 1 /\ y = 0
Next == x < 3 /\ Op(x + 1)
"#,
        ),
        (
            "LetOpArgPrime",
            r#"
EXTENDS Integers
VARIABLES x, y
ApplyPrime(F(_)) == F(1)'
Op(p) ==
    IF p > 0 /\ p < 10
    THEN LET f(k) == p + k
         IN x' = x + 1 /\ y' = ApplyPrime(f)
    ELSE UNCHANGED <<x, y>>
Init == x = 1 /\ y = 0
Next == x < 3 /\ Op(x + 1)
"#,
        ),
        (
            "NestedLetInHelperArgPrime",
            r#"
EXTENDS Integers
VARIABLES x, y
PrimeOf(q) == q'
Op(p) ==
    IF p > 0 /\ p < 10
    THEN x' = x + 1 /\ y' = PrimeOf(LET tmp == p IN tmp)
    ELSE UNCHANGED <<x, y>>
Init == x = 1 /\ y = 0
Next == x < 3 /\ Op(x + 1)
"#,
        ),
    ];
    for &(name, body) in indirect_shifted_cases {
        let src = module(name, body);
        let h_case = Harness::new(&src, "INIT Init\nNEXT Next\n");
        h_case.run_reachable(10).assert_ok(name);
    }
}
