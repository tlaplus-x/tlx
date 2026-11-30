//! Integration tests for general constant-subtree delegation in `seqfilter`
//! (arbitrary `CHOOSE`, recursive constant helpers, syntactic perturbations,
//! error preservation, and effect safety) compared element-for-element against
//! unpruned `FilterSet` evaluation.

use tlx_eval::env::Env;
use tlx_eval::eval::Ctx;
use tlx_eval::{Interp, InterpModel};
use tlx_runtime::{explore, Options, Outcome};
use tlx_sema::hir::{Expr, ExprKind, OpRef, RootSymbol};
use tlx_sema::Program;
use tlx_value::{ops, Value};

fn eval_def(name: &str, body: &str, cfg_src: &str, def_name: &str) -> Result<Value, String> {
    let dir = tlx_testkit::TempDir::new("seqfilter-const");
    let path = dir.write(&format!("{name}.tla"), &tlx_testkit::module(name, body));
    let mut prog = Program::load(&path, &[]).map_err(|e| format!("{e:?}"))?;
    let def = match prog.lookup_root(def_name) {
        Some(RootSymbol::Def(d)) => d,
        _ => return Err(format!("{def_name} not defined")),
    };
    let cfg = tlx_front::cfg::parse_cfg(cfg_src).map_err(|e| format!("{e:?}"))?;
    let ip = Interp::new(prog, cfg).map_err(|e| e.to_string())?;
    let call = Expr::new(ExprKind::Apply { op: OpRef::Def(def), args: vec![] }, Default::default());
    ip.eval(&call, &Env::default(), &Ctx::NONE).map_err(|e| e.to_string())
}

fn enum_def(name: &str, body: &str, cfg_src: &str, def_name: &str) -> Result<Vec<Value>, String> {
    let v = eval_def(name, body, cfg_src, def_name)?;
    ops::enumerate(&v).map_err(|e| e.to_string())
}

fn run_model(name: &str, body: &str, cfg_src: &str) -> Result<Outcome, String> {
    let dir = tlx_testkit::TempDir::new("seqfilter-const-model");
    let path = dir.write(&format!("{name}.tla"), &tlx_testkit::module(name, body));
    let prog = Program::load(&path, &[]).map_err(|e| format!("{e:?}"))?;
    let cfg = tlx_front::cfg::parse_cfg(cfg_src).map_err(|e| format!("{e:?}"))?;
    let ip = Interp::new(prog, cfg).map_err(|e| e.to_string())?;
    let model = InterpModel::new(ip).map_err(|e| e.to_string())?;
    let opts = Options { check_deadlock: model.check_deadlock, ..Default::default() };
    Ok(explore(&model, &opts).outcome)
}

#[test]
fn seqfilter_general_choose_recursive_helpers_match_unpruned_on_4_by_20() {
    // `[1..4 -> 1..20]` (160,000 sequences) with recursive constant helpers
    // using general `CHOOSE x \in S : P(x)` (not literal `TRUE`), compared
    // element-for-element against an unpruned `FilterSet` (using a non-seqfilter
    // `Tuple` wrapper `[1..1 |-> s][1]` that forces element-by-element fallback).
    let body = "\
EXTENDS Integers, FiniteSets
RECURSIVE SumMin(_, _)
SumMin(f, S) ==
  IF S = {} THEN 0
  ELSE LET x == CHOOSE y \\in S : \\A z \\in S : y =< z
       IN  f[x] + SumMin(f, S \\ {x})

RECURSIVE SumEven(_)
SumEven(S) ==
  IF S = {} THEN 0
  ELSE LET x == CHOOSE y \\in S : y > 0 /\\ (\\A z \\in S : y >= z)
       IN  (IF x % 2 = 0 THEN x ELSE 0) + SumEven(S \\ {x})

PickThreshold(S) == CHOOSE x \\in S : x > 1 /\\ x * x >= 9

Fast == {B \\in [1..4 -> 1..20] :
           SumMin(B, 1..4) = SumEven(1..10) + PickThreshold(1..5)
           /\\ (\\A i \\in 1..4 : \\A j \\in (i + 1)..4 : B[i] < B[j])}

Plain == {B \\in [1..4 -> 1..20] :
            LET t == <<B>>[1]
            IN  SumMin(t, 1..4) = SumEven(1..10) + PickThreshold(1..5)
                /\\ (\\A i \\in 1..4 : \\A j \\in (i + 1)..4 : t[i] < t[j])}
";
    let fast = enum_def("GeneralChoose20", body, "", "Fast").expect("Fast must succeed");
    let plain = enum_def("GeneralChoose20", body, "", "Plain").expect("Plain must succeed");
    assert!(!fast.is_empty(), "expected matching tuples");
    assert_eq!(fast, plain, "pruned seqfilter must match unpruned FilterSet element-for-element");
}

#[test]
fn seqfilter_const_delegation_syntactic_perturbations_match_unpruned() {
    // Verifies generality across syntactic perturbations: swapped operand order,
    // tuple-binder CHOOSE, local LET RECURSIVE with parameterized LET predicate,
    // non-contiguous index sets, constant SetFilter/SetMap/Record/EXCEPT, and
    // varying arities.
    let body = "\
EXTENDS Integers, FiniteSets, Sequences
RECURSIVE WeightedSum(_, _)
WeightedSum(f, S) ==
  IF S = {} THEN 0
  ELSE LET x == CHOOSE y \\in S : \\A z \\in S : y >= z
       IN  x * f[x] + WeightedSum(f, S \\ {x})

PairChoice == CHOOSE <<a, b>> \\in (1..4) \\X (1..4) : a < b /\\ a + b = 6
TargetRec == [[lo |-> 1, hi |-> 10] EXCEPT !.lo = @ + 2, !.hi = @ + 6]
EvenIdx == {k \\in 1..4 : k % 2 = 0}
Weights == [i \\in 1..3 |-> i * 2]

FastA == {s \\in [1..4 -> 1..12] :
            TargetRec.hi + PairChoice[1] = WeightedSum(s, EvenIdx)
            /\\ s[1] >= TargetRec.lo
            /\\ s[2] =< s[4]}

PlainA == {s \\in [1..4 -> 1..12] :
             LET u == <<s>>[1]
             IN  TargetRec.hi + PairChoice[1] = WeightedSum(u, EvenIdx)
                 /\\ u[1] >= TargetRec.lo
                 /\\ u[2] =< u[4]}

FastB == {s \\in [1..3 -> 1..10] :
            LET RECURSIVE SumLocal(_, _)
                SumLocal(f, S) ==
                  IF S = {} THEN 0
                  ELSE LET IsPick(y) == \\A z \\in S : y =< z
                           x == CHOOSE y \\in S : IsPick(y)
                       IN  f[x] + SumLocal(f, S \\ {x})
            IN  SumLocal(s, 1..3) = Weights[3] + Head(SubSeq(<<4, 7, 9>>, 2, 3))
                /\\ s[1] < s[2] /\\ s[2] < s[3]}

PlainB == {s \\in [1..3 -> 1..10] :
             LET u == <<s>>[1]
                 RECURSIVE SumLocal(_, _)
                 SumLocal(f, S) ==
                   IF S = {} THEN 0
                   ELSE LET IsPick(y) == \\A z \\in S : y =< z
                            x == CHOOSE y \\in S : IsPick(y)
                        IN  f[x] + SumLocal(f, S \\ {x})
             IN  SumLocal(u, 1..3) = Weights[3] + Head(SubSeq(<<4, 7, 9>>, 2, 3))
                 /\\ u[1] < u[2] /\\ u[2] < u[3]}
";
    for (fast_name, plain_name) in [("FastA", "PlainA"), ("FastB", "PlainB")] {
        let fast = enum_def("Perturb", body, "", fast_name).expect(fast_name);
        let plain = enum_def("Perturb", body, "", plain_name).expect(plain_name);
        assert!(!fast.is_empty(), "{fast_name}: expected non-empty result");
        assert_eq!(fast, plain, "{fast_name} must match {plain_name} element-for-element");
    }
}

#[test]
fn seqfilter_const_delegation_preserves_errors_and_short_circuiting() {
    // Active errors in constant CHOOSE / arithmetic / left-of-absorbing-constant
    // must match unpruned FilterSet and report errors.
    let err_cases = [
        ("EmptyChoose", "{s \\in [1..2 -> 1..4] : s[1] = (CHOOSE x \\in {} : TRUE)}"),
        ("UnsatChoose", "{s \\in [1..2 -> 1..4] : s[1] = (CHOOSE x \\in 1..4 : x > 10)}"),
        ("LeftErrBeforeConstFalse", "{s \\in [1..2 -> 1..4] : (s[1] = \"a\") /\\ (CHOOSE x \\in 1..4 : x > 2) = 99}"),
        ("ActiveBranchChooseErr", "{s \\in [1..2 -> 1..4] : IF s[1] = 2 THEN (CHOOSE x \\in 1..3 : x > 5) = 0 ELSE TRUE}"),
    ];
    for (name, expr) in err_cases {
        let body = format!("EXTENDS Integers\nF == {expr}\n");
        let res = enum_def(name, &body, "", "F");
        assert!(res.is_err(), "{name}: expected evaluation error, got {res:?}");
    }

    // Short-circuited or dead-branch failing constant CHOOSE must NOT error.
    let ok_body = "\
EXTENDS Integers
ShortAnd == {s \\in [1..2 -> 1..4] : s[1] = 99 /\\ s[2] = (CHOOSE x \\in 1..3 : x > 10)}
ShortOr == {s \\in [1..2 -> 1..4] : s[1] < 10 \\/ s[2] = (CHOOSE x \\in {} : TRUE)}
DeadIf == {s \\in [1..2 -> 1..4] : (IF FALSE THEN (CHOOSE x \\in {} : TRUE) ELSE s[1]) = 2}
DeadLet == {s \\in [1..2 -> 1..4] : LET bad == CHOOSE x \\in {} : TRUE IN s[1] = 2 /\\ s[2] = 3}
";
    assert_eq!(enum_def("ShortOk", ok_body, "", "ShortAnd").unwrap(), vec![]);
    assert_eq!(enum_def("ShortOk", ok_body, "", "ShortOr").unwrap().len(), 16);
    assert_eq!(enum_def("ShortOk", ok_body, "", "DeadIf").unwrap().len(), 4);
    assert_eq!(enum_def("ShortOk", ok_body, "", "DeadLet").unwrap().len(), 1);
}

#[test]
fn seqfilter_const_delegation_does_not_run_effects_at_compile_time() {
    // An effectful subexpression (`TLCSet`) inside a `FilterSet` predicate must
    // NOT be evaluated during `SeqPred::compile` (otherwise it would run once
    // extra during compilation before unpruned fallback runs per element).
    let body = "\
EXTENDS Integers, TLC
VARIABLE ok
Bump == IF TLCSet(1, TLCGet(1) + 1) THEN 1 ELSE 0
Init ==
  /\\ TLCSet(1, 0)
  /\\ LET res == {s \\in [1..2 -> 1..2] : s[1] = Bump}
     IN  ok = (res = {<<1, 1>>, <<1, 2>>} /\\ TLCGet(1) = 4)
Next == UNCHANGED ok
Inv == ok
";
    let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\n";
    let outcome = run_model("SeqFilterNoCompileEffect", body, cfg).unwrap();
    assert!(matches!(outcome, Outcome::Ok), "expected Ok (exact 4 Bump calls), got {outcome:?}");
}

#[test]
fn seqfilter_declines_expensive_speculative_const_behind_false_guard() {
    // A false leading guard `s[1] = 3` over `[1..2 -> 1..2]` must return `{}`
    // immediately without speculatively enumerating `SUBSET (1..30)` (`2^30`
    // subsets), a huge interval CHOOSE, a set-valued helper returning `1..n`
    // over a bound integer, or exponential recursion `Fib(40)`.
    let body = "\
EXTENDS Integers, FiniteSets
Nodes == 1..30
PickAll(S) == CHOOSE q \\in SUBSET S : Cardinality(q) = Cardinality(S)
Span(n) == 1..n
RECURSIVE Fib(_)
Fib(n) == IF n =< 1 THEN n ELSE Fib(n - 1) + Fib(n - 2)
PowersetDirect == {s \\in [1..2 -> 1..2] :
                     s[1] = 3 /\\ 1 \\in (CHOOSE q \\in SUBSET Nodes : Cardinality(q) = Cardinality(Nodes))}
PowersetHelper == {s \\in [1..2 -> 1..2] : s[1] = 3 /\\ 1 \\in PickAll(Nodes)}
HugeInterval == {s \\in [1..2 -> 1..2] : s[1] = 3 /\\ (CHOOSE x \\in 1..10000000 : x = 9999999) = 0}
HelperSpan == {s \\in [1..2 -> 1..2] : s[1] = 3 /\\ (\\A n \\in {10000000} : Cardinality(Span(n) \\ {1, 2}) > 0)}
LetSpan == {s \\in [1..2 -> 1..2] : s[1] = 3 /\\ (\\A n \\in {10000000} : LET x == Span(n) IN Cardinality(x \\ {1, 2}) > 0)}
BigFcnSet == [1..2 -> 1..1000]
BigFcnSet6 == [1..6 -> 1..4]
WrappedBigFcnSet == {BigFcnSet6}
BigProd == (1..1000) \\X (1..1000)
LazyEqInline == {s \\in [1..2 -> 1..2] : s[1] = 3 /\\ ([1..2 -> 1..1000] = ((1..1000) \\X (1..1000)))}
LazyEqDefs == {s \\in [1..2 -> 1..2] : s[1] = 3 /\\ (BigFcnSet = BigProd)}
LazyFcnSet6Eq == {s \\in [1..2 -> 1..2] : s[1] = 3 /\\ s[2] = BigFcnSet6}
WrappedBigFcnSetMem == {s \\in [1..2 -> 1..2] : s[1] = 3 /\\ s[2] \\in WrappedBigFcnSet}
ExpFib == {s \\in [1..2 -> 1..2] : s[1] = 3 /\\ s[2] = Fib(40)}
";
    for def in [
        "PowersetDirect",
        "PowersetHelper",
        "HugeInterval",
        "HelperSpan",
        "LetSpan",
        "LazyEqInline",
        "LazyEqDefs",
        "LazyFcnSet6Eq",
        "WrappedBigFcnSetMem",
        "ExpFib",
    ] {
        let elems = enum_def("SpeculativeGuard", body, "", def).expect(def);
        assert!(elems.is_empty(), "{def}: expected empty set");
    }
}

const STRING_INTERN_CASE_ENV: &str = "SEQFILTER_STRING_INTERN_CASE";

#[test]
fn seqfilter_speculative_eval_preserves_string_intern_order_in_fresh_processes() {
    // TLC orders strings by intern ID: speculative string concatenation, Tail,
    // or SubSeq behind a false guard must not intern fresh strings ahead of
    // search and flip a subsequent `CHOOSE` verdict. Run each case in fresh
    // default and `TLX_PARANOID=1` processes so the global intern table starts
    // clean.
    let exe = std::env::current_exe().expect("test binary path");
    for case in ["direct_concat", "helper_concat", "tail_str", "subseq_str", "unused_let_concat"] {
        for paranoid in ["0", "1"] {
            let out = std::process::Command::new(&exe)
                .args(["--exact", "child_string_intern_order_verdict", "--ignored", "--nocapture", "--test-threads=1"])
                .env(STRING_INTERN_CASE_ENV, case)
                .env("TLX_PARANOID", paranoid)
                .output()
                .expect("spawn child test");
            let text = format!("{}\n{}", String::from_utf8_lossy(&out.stdout), String::from_utf8_lossy(&out.stderr));
            assert!(out.status.success(), "case={case} paranoid={paranoid} failed:\n{text}");
            assert!(text.contains("1 passed"), "case={case} paranoid={paranoid} did not run:\n{text}");
        }
    }
}

#[test]
#[ignore]
fn child_string_intern_order_verdict() {
    let Ok(case) = std::env::var(STRING_INTERN_CASE_ENV) else { return };
    let body = match case.as_str() {
        "direct_concat" => {
            "\
EXTENDS Integers, Sequences, FiniteSets
VARIABLE v
Init == v = 0
Next == v' = v
F == {s \\in [1..2 -> 1..2] : s[1] = 3 /\\ Len(\"probe\" \\o \"B\") = s[2]}
R == IF Cardinality(F) = 0 THEN
       (CHOOSE x \\in {\"probe\" \\o \"A\", \"probe\" \\o \"B\"} : Len(x) > 0) = (\"probe\" \\o \"A\")
     ELSE FALSE
Inv == (v = 0) => R
"
        }
        "helper_concat" => {
            "\
EXTENDS Integers, Sequences, FiniteSets
VARIABLE v
Join(a, b) == a \\o b
Init == v = 0
Next == v' = v
F == {s \\in [1..2 -> 1..2] : s[1] = 3 /\\ Len(Join(\"probe\", \"B\")) = s[2]}
R == IF Cardinality(F) = 0 THEN
       (CHOOSE x \\in {Join(\"probe\", \"A\"), Join(\"probe\", \"B\")} : Len(x) > 0) = Join(\"probe\", \"A\")
     ELSE FALSE
Inv == (v = 0) => R
"
        }
        "tail_str" => {
            "\
EXTENDS Integers, Sequences, FiniteSets
VARIABLE v
Init == v = 0
Next == v' = v
F == {s \\in [1..2 -> 1..2] : s[1] = 3 /\\ Len(Tail(\"XprobeB\")) = s[2]}
R == IF Cardinality(F) = 0 THEN
       (CHOOSE x \\in {Tail(\"XprobeA\"), Tail(\"XprobeB\")} : Len(x) > 0) = Tail(\"XprobeA\")
     ELSE FALSE
Inv == (v = 0) => R
"
        }
        "subseq_str" => {
            "\
EXTENDS Integers, Sequences, FiniteSets
VARIABLE v
Init == v = 0
Next == v' = v
F == {s \\in [1..2 -> 1..2] : s[1] = 3 /\\ Len(SubSeq(\"XprobeBY\", 2, 7)) = s[2]}
R == IF Cardinality(F) = 0 THEN
       (CHOOSE x \\in {SubSeq(\"XprobeAY\", 2, 7), SubSeq(\"XprobeBY\", 2, 7)} : Len(x) > 0) = SubSeq(\"XprobeAY\", 2, 7)
     ELSE FALSE
Inv == (v = 0) => R
"
        }
        "unused_let_concat" => {
            "\
EXTENDS Integers, Sequences, FiniteSets
VARIABLE v
Init == v = 0
Next == v' = v
F == {s \\in [1..2 -> 1..2] : s[1] = 3 /\\ s[2] = (LET u == \"probe\" \\o \"B\" IN 1)}
R == IF Cardinality(F) = 0 THEN
       (CHOOSE x \\in {\"probe\" \\o \"A\", \"probe\" \\o \"B\"} : Len(x) > 0) = (\"probe\" \\o \"A\")
     ELSE FALSE
Inv == (v = 0) => R
"
        }
        other => panic!("unknown case: {other}"),
    };
    let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\n";
    let outcome = run_model("StringInternVerdict", body, cfg).expect("run model");
    assert!(matches!(outcome, Outcome::Ok), "case={case}: expected Ok, got {outcome:?}");
}
