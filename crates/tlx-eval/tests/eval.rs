use std::sync::Arc;

use tlx_eval::env::Env;
use tlx_eval::eval::Ctx;
use tlx_eval::{Interp, InterpModel};
use tlx_runtime::{explore, Options, Outcome};
use tlx_sema::hir::{ExprKind, OpRef, RootSymbol};
use tlx_sema::Program;

fn write_spec(name: &str, body: &str) -> (tlx_testkit::TempDir, std::path::PathBuf) {
    let dir = tlx_testkit::TempDir::new("eval");
    let path = dir.write(&format!("{name}.tla"), &tlx_testkit::module(name, body));
    (dir, path)
}

fn interp(body: &str, cfg: &str) -> Arc<Interp> {
    let (_dir, path) = write_spec("M", body);
    let prog = Program::load(&path, &[]).unwrap_or_else(|e| panic!("{e:?}"));
    let cfg = tlx_front::cfg::parse_cfg(cfg).unwrap();
    Interp::new(prog, cfg).unwrap_or_else(|e| panic!("{e}"))
}

/// Evaluate the constant definitions `T1 .. Tn` and return their printed values.
fn eval_defs(body: &str, names: &[&str]) -> Vec<String> {
    let mut defs = String::from("EXTENDS Naturals, Integers, Sequences, FiniteSets, TLC\n");
    defs.push_str(body);
    let (_dir, path) = write_spec("M", &defs);
    let mut prog = Program::load(&path, &[]).unwrap_or_else(|e| panic!("{e:?}"));
    let ids: Vec<_> = names
        .iter()
        .map(|n| match prog.lookup_root(n) {
            Some(RootSymbol::Def(d)) => d,
            _ => panic!("{n} not defined"),
        })
        .collect();
    let ip = Interp::new(prog, Default::default()).unwrap_or_else(|e| panic!("{e}"));
    ids.iter()
        .map(|d| {
            let e = tlx_sema::hir::Expr::new(ExprKind::Apply { op: OpRef::Def(*d), args: vec![] }, Default::default());
            match ip.eval(&e, &Env::default(), &Ctx::NONE) {
                Ok(v) => v.to_string(),
                Err(e) => format!("ERROR: {e}"),
            }
        })
        .collect()
}

#[test]
fn constant_expressions() {
    let cases: &[(&str, &str)] = &[
        ("1 + 2 * 3", "7"),
        ("{3, 1, 2} \\cup {5}", "{1, 2, 3, 5}"),
        ("CHOOSE x \\in {3, 1, 2} : TRUE", "1"),
        ("{x \\in 1..10 : x % 2 = 0}", "{2, 4, 6, 8, 10}"),
        ("{x * x : x \\in 1..3}", "{1, 4, 9}"),
        ("[i \\in 1..3 |-> i * i]", "<<1, 4, 9>>"),
        ("LET f[n \\in 0..5] == IF n = 0 THEN 1 ELSE n * f[n - 1] IN f[5]", "120"),
        ("[[a |-> 1, b |-> 2] EXCEPT !.a = @ + 10]", "[a |-> 11, b |-> 2]"),
        ("[<<1, 2, 3>> EXCEPT ![2] = 7]", "<<1, 7, 3>>"),
        ("\\A x \\in 1..3 : \\E y \\in 1..3 : y > x \\/ x = 3", "TRUE"),
        ("Cardinality(SUBSET (1..4))", "16"),
        ("Append(<<1>>, 2) \\o <<3>>", "<<1, 2, 3>>"),
        ("SelectSeq(<<1, 2, 3, 4>>, LAMBDA x : x % 2 = 0)", "<<2, 4>>"),
        ("Len(SubSeq(<<1, 2, 3, 4>>, 2, 3))", "2"),
        ("DOMAIN [a |-> 1, b |-> 2]", "{\"a\", \"b\"}"),
        ("(1 :> \"x\") @@ (2 :> \"y\")", "<<\"x\", \"y\">>"),
        ("CASE 1 > 2 -> \"a\" [] 2 > 1 -> \"b\" [] OTHER -> \"c\"", "\"b\""),
        ("<<1, 2>> \\in {1, 2} \\X {2, 3}", "TRUE"),
        ("[x \\in {1, 2} |-> x] \\in [{1, 2} -> {1, 2}]", "TRUE"),
        ("Cardinality([{1, 2, 3} -> {1, 2}])", "8"),
        ("-3 \\div 2", "-1"),
        ("(-3) \\div 2", "-2"),
        ("-3 % 2", "1"),
        ("5 \\in Nat /\\ -5 \\in Int /\\ -5 \\notin Nat", "TRUE"),
        ("Cardinality(Permutations({1, 2, 3}))", "6"),
        ("SortSeq(<<3, 1, 2>>, <)", "<<1, 2, 3>>"),
        ("Twice(LAMBDA x : x + 1, 3)", "5"),
        ("Fib[10]", "55"),
    ];
    let mut body = String::from("Twice(F(_), x) == F(F(x))\nFib[n \\in Nat] == IF n < 2 THEN n ELSE Fib[n - 1] + Fib[n - 2]\n");
    let names: Vec<String> = (0..cases.len()).map(|i| format!("T{i}")).collect();
    for (i, (e, _)) in cases.iter().enumerate() {
        body.push_str(&format!("T{i} == {e}\n"));
    }
    let got = eval_defs(&body, &names.iter().map(|s| s.as_str()).collect::<Vec<_>>());
    let mut bad = Vec::new();
    for ((e, want), got) in cases.iter().zip(&got) {
        if got != want {
            bad.push(format!("{e}: want {want}, got {got}"));
        }
    }
    assert!(bad.is_empty(), "\n{}", bad.join("\n"));
}

/// A recursive function defined in a LET is freed with its value: the
/// LET's value cache of `f` held the function, and the function held the
/// environment with that cache (a reference cycle that leaked the function,
/// its memo and the state it was made in on every evaluation).
/// A `SUBSET S` domain cannot be materialized, so it is streamed, in the
/// normalized order
/// (`tlx-value/tests/ops.rs::streaming_order_is_the_normalized_order`): the
/// answer is known as soon as an element satisfies the body. TLC streams it
/// too (`SubsetValue` implements the normalized enumeration by streaming), so
/// that case agrees. A `[S -> T]` domain is materialized by both: its size
/// overflows TLC's int, and TLC's growing `ValueVec` reports its
/// `-maxSetSize` bound first, so tlx reports that error too. `CHOOSE` and
/// multi-variable bounds stream `SUBSET S` in normalized order as well.
#[test]
fn quantifiers_stream_subsets_whose_size_overflows() {
    let body = "\
BigSubset == \\E s \\in SUBSET (1..31) : s = {}\n\
BigFcn == \\E f \\in [1..5 -> 1..121] : f[1] = 1 /\\ f[5] = 3\n\
CardinalityOf == Cardinality(SUBSET (1..31))\n\
Chosen == CHOOSE s \\in SUBSET (1..31) : s = {}\n\
Pair == \\E x, y \\in SUBSET (1..31) : x = y";
    let out = eval_defs(body, &["BigSubset", "BigFcn", "CardinalityOf", "Chosen", "Pair"]);
    assert_eq!(out[0], "TRUE", "{out:?}");
    assert!(
        out[1].starts_with("ERROR:") && out[1].contains("Attempted to construct a set with too many elements (>1000000)"),
        "BigFcn: {}",
        out[1]
    );
    assert!(
        out[2].starts_with("ERROR:") && out[2].contains("Overflow when computing the number of elements in"),
        "Cardinality: {}",
        out[2]
    );
    assert_eq!(out[3], "{}", "{out:?}");
    assert_eq!(out[4], "TRUE", "{out:?}");
}

#[test]
fn multi_var_and_tuple_bounds_stream_subset_and_ksubset() {
    let body = "\
EXTENDS Naturals, FiniteSets, FiniteSetsExt\n\
FirstFast == \\E x, y \\in SUBSET (1..31) : x = {1} /\\ y = {}\n\
ForallFalse == \\A x, y \\in SUBSET (1..31) : x = y\n\
KSubPair == \\E x, y \\in kSubset(10, 1..30) : x = (1..10) /\\ y = (1..10)\n\
KSubZeroNat == \\E x \\in kSubset(0, Nat), y \\in {1, 2} : x = {} /\\ y = 2\n\
MixedTuple == \\E s \\in SUBSET (1..31), <<a, b>> \\in {<<1, 2>>} : s = {1} /\\ a = 1 /\\ b = 2\n\
TupleOnSubset == \\E <<a, b>> \\in SUBSET (1..31) : TRUE\n\
TupleOnEmptyKSub == \\E <<a, b>> \\in kSubset(2, {1}) : TRUE\n\
EmptySecond == \\E x \\in SUBSET (1..31), y \\in {} : TRUE\n\
EmptyFirst == \\E x \\in {}, y \\in SUBSET (1..31) : TRUE\n\
EmptyKSubSecond == \\E x \\in SUBSET (1..31), y \\in kSubset(2, {1}) : TRUE\n\
EmptyThenInvalid == \\E x \\in {}, y \\in SUBSET Nat : TRUE\n\
SetMapLimit20 == {x \\cup y : x, y \\in SUBSET (1..20)}\n\
SetMapLimit31 == {x \\cup y : x, y \\in SUBSET (1..31)}\n";
    let (_dir, path) = write_spec("M", body);
    let mut prog = Program::load(&path, &[]).unwrap_or_else(|e| panic!("{e:?}"));
    let names = [
        "FirstFast",
        "ForallFalse",
        "KSubPair",
        "KSubZeroNat",
        "MixedTuple",
        "TupleOnSubset",
        "TupleOnEmptyKSub",
        "EmptySecond",
        "EmptyFirst",
        "EmptyKSubSecond",
        "EmptyThenInvalid",
        "SetMapLimit20",
        "SetMapLimit31",
    ];
    let defs: Vec<_> = names
        .iter()
        .map(|n| match prog.lookup_root(n) {
            Some(RootSymbol::Def(d)) => d,
            other => panic!("{n}: {other:?}"),
        })
        .collect();
    let ip = Interp::new(prog, Default::default()).unwrap();
    let out: Vec<String> = defs
        .iter()
        .map(|d| {
            let e = tlx_sema::hir::Expr::new(ExprKind::Apply { op: OpRef::Def(*d), args: vec![] }, Default::default());
            match ip.eval(&e, &Env::default(), &Ctx::NONE) {
                Ok(v) => v.to_string(),
                Err(e) => format!("ERROR: {e}"),
            }
        })
        .collect();
    assert_eq!(out[0], "TRUE", "FirstFast: {}", out[0]);
    assert_eq!(out[1], "FALSE", "ForallFalse: {}", out[1]);
    assert_eq!(out[2], "TRUE", "KSubPair: {}", out[2]);
    assert_eq!(out[3], "TRUE", "KSubZeroNat: {}", out[3]);
    assert_eq!(out[4], "TRUE", "MixedTuple: {}", out[4]);
    assert!(out[5].starts_with("ERROR:") && out[5].contains("non-tuple"), "TupleOnSubset: {}", out[5]);
    assert_eq!(out[6], "FALSE", "TupleOnEmptyKSub: {}", out[6]);
    assert_eq!(out[7], "FALSE", "EmptySecond: {}", out[7]);
    assert_eq!(out[8], "FALSE", "EmptyFirst: {}", out[8]);
    assert_eq!(out[9], "FALSE", "EmptyKSubSecond: {}", out[9]);
    assert!(out[10].starts_with("ERROR:") && out[10].contains("non-enumerable"), "EmptyThenInvalid: {}", out[10]);
    for (i, what) in [(11, "SetMapLimit20"), (12, "SetMapLimit31")] {
        assert!(
            out[i].starts_with("ERROR:") && out[i].contains("Attempted to construct a set with too many elements (>1000000)"),
            "{what}: {}",
            out[i]
        );
    }
}

#[test]
fn choose_streams_normalized_subset_and_ksubset() {
    let body = "\
EXTENDS Naturals, FiniteSets, FiniteSetsExt\n\
PickEmpty == CHOOSE s \\in SUBSET (1..31) : s = {}\n\
PickTwo == CHOOSE s \\in SUBSET (1..31) : 2 \\in s\n\
PickTrue == CHOOSE s \\in SUBSET (1..31) : TRUE\n\
PickParam(k) == CHOOSE s \\in SUBSET (1..31) : k \\in s\n\
PickParamTwo == PickParam(2)\n\
PickKSubFirst == CHOOSE s \\in kSubset(10, 1..30) : 1 \\in s\n\
PickKSubSecond == CHOOSE s \\in kSubset(10, 1..30) : 11 \\in s\n\
PickKSubZeroNat == CHOOSE s \\in kSubset(0, Nat) : TRUE\n\
PickKSubEmpty == CHOOSE s \\in kSubset(2, {1}) : TRUE\n\
PickSubsetNat == CHOOSE s \\in SUBSET Nat : TRUE\n\
PickTupleOnSubset == CHOOSE <<a, b>> \\in SUBSET (1..31) : TRUE\n\
PickBigFcn == CHOOSE f \\in [1..5 -> 1..121] : TRUE\n";
    let (_dir, path) = write_spec("M", body);
    let mut prog = Program::load(&path, &[]).unwrap_or_else(|e| panic!("{e:?}"));
    let names = [
        "PickEmpty",
        "PickTwo",
        "PickTrue",
        "PickParamTwo",
        "PickKSubFirst",
        "PickKSubSecond",
        "PickKSubZeroNat",
        "PickKSubEmpty",
        "PickSubsetNat",
        "PickTupleOnSubset",
        "PickBigFcn",
    ];
    let ids: Vec<_> = names
        .iter()
        .map(|n| match prog.lookup_root(n) {
            Some(RootSymbol::Def(d)) => d,
            _ => panic!("{n} not defined"),
        })
        .collect();
    let ip = Interp::new(prog, Default::default()).unwrap_or_else(|e| panic!("{e}"));
    let out: Vec<String> = ids
        .iter()
        .map(|d| {
            let e = tlx_sema::hir::Expr::new(ExprKind::Apply { op: OpRef::Def(*d), args: vec![] }, Default::default());
            match ip.eval(&e, &Env::default(), &Ctx::NONE) {
                Ok(v) => v.to_string(),
                Err(e) => format!("ERROR: {e}"),
            }
        })
        .collect();
    assert_eq!(out[0], "{}", "PickEmpty: {out:?}");
    assert_eq!(out[1], "{2}", "PickTwo: {out:?}");
    assert_eq!(out[2], "{}", "PickTrue: {out:?}");
    assert_eq!(out[3], "{2}", "PickParamTwo: {out:?}");
    assert_eq!(out[4], "{1, 2, 3, 4, 5, 6, 7, 8, 9, 10}", "PickKSubFirst: {out:?}");
    assert_eq!(out[5], "{1, 2, 3, 4, 5, 6, 7, 8, 9, 11}", "PickKSubSecond: {out:?}");
    assert_eq!(out[6], "{}", "PickKSubZeroNat: {out:?}");
    assert!(out[7].starts_with("ERROR:") && out[7].contains("no element of S satisfied P"), "PickKSubEmpty: {}", out[7]);
    assert!(out[8].starts_with("ERROR:") && out[8].contains("non-enumerable"), "PickSubsetNat: {}", out[8]);
    assert!(out[9].starts_with("ERROR:") && out[9].contains("non-tuple"), "PickTupleOnSubset: {}", out[9]);
    assert!(
        out[10].starts_with("ERROR:") && out[10].contains("Attempted to construct a set with too many elements (>1000000)"),
        "PickBigFcn: {}",
        out[10]
    );
    // Also exercise the uncompiled tree-walker path (`eval_tree` on a
    // synthetic `ExprKind::Choose` not in `prog`'s `code_of` table).
    let tlx_sema::hir::DefKind::Op(pick_two_body) = &ip.prog.defs[ids[1].idx()].kind else {
        panic!("PickTwo is an operator");
    };
    let synthetic = tlx_sema::hir::Expr::new((*pick_two_body.kind).clone(), pick_two_body.span);
    assert_eq!(ip.eval(&synthetic, &Env::default(), &Ctx::NONE).unwrap().to_string(), "{2}");
}

#[test]
fn init_subseteq_streams_overflowing_powerset_in_normalized_order() {
    let (_dir, path) = write_spec("M", "EXTENDS Naturals\nVARIABLE x\nInit == x \\subseteq (1..31)\nNext == x' = x\n");
    let mut prog = Program::load(&path, &[]).unwrap_or_else(|e| panic!("{e:?}"));
    let Some(RootSymbol::Def(init_def)) = prog.lookup_root("Init") else { panic!("Init not defined") };
    let ip = Interp::new(prog, Default::default()).unwrap_or_else(|e| panic!("{e}"));
    let tlx_sema::hir::DefKind::Op(init_body) = &ip.prog.defs[init_def.idx()].kind else { panic!("Init is an operator") };
    let mut seen = Vec::new();
    let mut emit = |s1: &[Option<tlx_value::Value>]| {
        seen.push(s1[0].as_ref().unwrap().to_string());
        Ok(seen.len() < 5)
    };
    ip.init_states(init_body, &mut emit).unwrap_or_else(|e| panic!("{e}"));
    assert_eq!(seen, ["{}", "{1}", "{2}", "{3}", "{4}"]);
}

#[test]
fn let_recursive_function_is_freed() {
    let (_dir, path) = write_spec("M", "EXTENDS Naturals\nT == LET f[n \\in 0..5] == IF n = 0 THEN 1 ELSE n * f[n - 1] IN f");
    let mut prog = Program::load(&path, &[]).unwrap_or_else(|e| panic!("{e:?}"));
    let Some(RootSymbol::Def(d)) = prog.lookup_root("T") else { panic!("T not defined") };
    let ip = Interp::new(prog, Default::default()).unwrap_or_else(|e| panic!("{e}"));
    // (The body, not `T`: the value of a constant definition is kept.)
    let tlx_sema::hir::DefKind::Op(body) = &ip.prog.defs[d.idx()].kind else { panic!("T is an operator") };
    let v = ip.eval(body, &Env::default(), &Ctx::NONE).unwrap();
    let tlx_value::Value::LazyFcn(f) = &v else { panic!("{v} is not a lazy function") };
    assert_eq!(f.apply(&tlx_value::Value::Int(5)).unwrap(), tlx_value::Value::Int(120));
    let weak = Arc::downgrade(f);
    drop(v);
    assert!(weak.upgrade().is_none(), "the recursive function was not freed");
}

/// ToString prints from the expanded copy (`tlx_value::fmt::printable`): the
/// same text as `Display` of the lazy value, for the sets that are expanded
/// and for those that keep their symbolic form.
#[test]
fn to_string_matches_display() {
    let cases = [
        "{x \\in 1..5 : x > 2}",
        "SUBSET {1, 2}",
        "SUBSET (1..8)",
        "[{1, 2} -> {3, 4}]",
        "{1} \\X {2, 3}",
        "[a : {1, 2}, b : {3}]",
        "<<{x \\in 1..3 : TRUE}, SUBSET {1}>>",
        "[k \\in {1, 2} |-> {y \\in 1..k : TRUE}]",
        "UNION {{1}, {x \\in 2..3 : TRUE}}",
        "{x \\in SUBSET {1, 2} : Cardinality(x) # 1}",
        "{{x \\in 1..k : TRUE} : k \\in 1..3}",
        "Seq({1})",
        "[n \\in Nat |-> n]",
        "[a |-> {x \\in 1..2 : TRUE}, b |-> Nat]",
        "{x \\in 1..4 : x > 1} \\ {3}",
        "[{1, 2} -> {x \\in 1..2 : TRUE}]",
    ];
    let mut body = String::new();
    for (i, e) in cases.iter().enumerate() {
        body.push_str(&format!("A{i} == {e}\nB{i} == ToString(A{i})\n"));
    }
    let names: Vec<String> = (0..cases.len()).flat_map(|i| [format!("A{i}"), format!("B{i}")]).collect();
    let got = eval_defs(&body, &names.iter().map(|s| s.as_str()).collect::<Vec<_>>());
    let mut bad = Vec::new();
    for (i, e) in cases.iter().enumerate() {
        let (shown, s) = (&got[2 * i], &got[2 * i + 1]);
        if *s != format!("{shown:?}") {
            bad.push(format!("{e}: Display {shown}, ToString {s}"));
        }
    }
    assert!(bad.is_empty(), "\n{}", bad.join("\n"));
}

/// Filters over sets of sequences decided on prefixes enumerate
/// the elements and fail as the interpreter's element-by-element filter:
/// `P{i}` is filtered on prefixes where it can be, `Q{i}` (the same
/// predicate under a LET, which `seqfilter` does not compile) element by
/// element.
#[test]
fn sequence_filters_decided_on_prefixes() {
    let cases = [
        ("UNION {[1..n -> 1..3] : n \\in 1..4}", "\\A i, j \\in 1..Len(s) : i < j => s[i] =< s[j]"),
        ("[1..4 -> 1..4]", "\\A i, j \\in DOMAIN s : i # j => s[i] # s[j]"),
        ("[1..3 -> 1..3]", "\\E i \\in 1..Len(s) : s[i] = 2"),
        ("[1..3 -> {3, 1, 2}]", "IF s[1] > 1 THEN s[2] = 1 ELSE s[Len(s)] = 3"),
        ("UNION {[1..n -> 0..2] : n \\in 0..3}", "Sorted(s)"),
        ("[1..3 -> BOOLEAN]", "(s[1] => s[2]) /\\ (s[1] \\/ ~s[3])"),
        ("[1..3 -> BOOLEAN]", "s[2]"),
        ("[1..3 -> 1..3]", "s[1] + 1 = s[2]"),
        ("[1..3 -> 1..3]", "s[Len(s) + 1] = 1"),
        ("[1..3 -> 1..2]", "s[1] = 1 \\/ s[5] = 2"),
        ("[1..2 -> 1..2]", "s[1] < \"a\""),
        ("[1..2 -> {\"a\", \"b\"}]", "s[1] # s[2] /\\ s[2] \\in {\"b\"}"),
        ("[1..2 -> {1, \"a\"}]", "s[1] = 1"),
        ("[1..2 -> {1, 2}] \\cup UNION {[1..n -> {1, 2}] : n \\in 2..3}", "s[1] =< s[2]"),
        ("(UNION {[1..n -> 1..3] : n \\in 1..3}) \\X {1}", "s[1][1] = 1"),
        ("UNION {{<<1>>, <<2, 1>>}, [1..2 -> 1..2]}", "s[1] >= s[Len(s)]"),
        ("[1..3 -> 1..3]", "\\A i \\in 1..Len(s) - 1 : -s[i] >= -s[i + 1] \\/ FALSE"),
        ("[1..3 -> 1..3]", "TRUE"),
        ("[1..3 -> 1..3]", "Len(s) = 2"),
        ("[1..3 -> 1..3]", "\\E v \\in {1, 3} : \\A i \\in DOMAIN s : s[i] # v"),
        ("[1..2 -> 1..3]", "Two(s, 2)"),
        (
            "[1..5 -> 1..5]",
            "\\A i \\in 1..Len(s) - 1 : \\A j \\in i + 1..Len(s) : ~(s[i] = s[j] \\/ s[i] - s[j] = i - j \\/ s[j] - s[i] = i - j)",
        ),
        ("[1..2 -> 1..3]", "s[2] = 1 \\/ s[1] * 2147483647 > 0"),
        ("[1..3 -> 1..3]", "IF s[1] = 1 THEN s[2] + s[3] = 4 ELSE s[2] = s[1]"),
    ];
    let mut body = String::from("Sorted(t) == \\A i \\in 1..Len(t) - 1 : t[i] =< t[i + 1]\nTwo(t, k) == t[1] = k /\\ t[k] # k + 1\n");
    for (i, (base, pred)) in cases.iter().enumerate() {
        body.push_str(&format!("P{i} == {{s \\in {base} : {pred}}}\nQ{i} == {{s \\in {base} : LET u == 0 IN {pred}}}\n"));
    }
    // An operator's parameter (in the environment of the filter).
    let n = cases.len();
    body.push_str(&format!("F(k) == {{s \\in [1..2 -> 1..3] : s[1] = k}}\nG(k) == {{s \\in [1..2 -> 1..3] : LET u == 0 IN s[1] = k}}\nP{n} == F(2)\nQ{n} == G(2)\n"));
    let cases: Vec<(&str, &str)> = cases.iter().copied().chain([("[1..2 -> 1..3]", "s[1] = k")]).collect();
    let mut defs = String::from("EXTENDS Naturals, Integers, Sequences\n");
    defs.push_str(&body);
    let (_dir, path) = write_spec("M", &defs);
    let mut prog = Program::load(&path, &[]).unwrap_or_else(|e| panic!("{e:?}"));
    let mut ids = Vec::new();
    for i in 0..cases.len() {
        for n in [format!("P{i}"), format!("Q{i}")] {
            match prog.lookup_root(&n) {
                Some(RootSymbol::Def(d)) => ids.push(d),
                _ => panic!("{n} not defined"),
            }
        }
    }
    let ip = Interp::new(prog, Default::default()).unwrap_or_else(|e| panic!("{e}"));
    let elems = |d| {
        let e = tlx_sema::hir::Expr::new(ExprKind::Apply { op: OpRef::Def(d), args: vec![] }, Default::default());
        let v = ip.eval(&e, &Env::default(), &Ctx::NONE).map_err(|e| e.to_string())?;
        tlx_value::ops::enumerate(&v).map(|es| es.iter().map(|x| x.to_string()).collect::<Vec<_>>()).map_err(|e| e.to_string())
    };
    let mut bad = Vec::new();
    for (i, case) in cases.iter().enumerate() {
        let (p, q) = (elems(ids[2 * i]), elems(ids[2 * i + 1]));
        if p != q {
            bad.push(format!("{case:?}:\n  on prefixes {p:?}\n  plain       {q:?}"));
        }
    }
    assert!(bad.is_empty(), "\n{}", bad.join("\n"));
}

fn check(body: &str, cfg: &str, workers: usize) -> tlx_runtime::Report<tlx_eval::model::State> {
    let ip = interp(body, cfg);
    let m = InterpModel::new(ip).unwrap_or_else(|e| panic!("{e}"));
    explore(&m, &Options { workers, check_deadlock: m.check_deadlock, ..Default::default() })
}

#[test]
fn singleton_difference_compares_each_element_once() {
    let source = include_str!("../../../tests/specs/SetDifferenceComparisonEffects.tla");
    let body = source.split_once('\n').unwrap().1.rsplit_once("====").unwrap().0;
    let report = check(body, include_str!("../../../tests/specs/SetDifferenceComparisonEffects.cfg"), 1);
    // Each side of the sole comparison enumerates the two-element filter.
    // Repeating that comparison evaluates the predicate a fifth time and fails.
    assert_eq!(report.outcome, Outcome::Ok);
    assert_eq!((report.stats.generated, report.stats.distinct, report.stats.depth), (2, 1, 1));
}

#[test]
fn die_hard() {
    let spec = "EXTENDS Naturals\nVARIABLES big, small\n\
        TypeOK == small \\in 0..3 /\\ big \\in 0..5\n\
        Init == big = 0 /\\ small = 0\n\
        FillSmall == small' = 3 /\\ big' = big\n\
        FillBig == big' = 5 /\\ small' = small\n\
        EmptySmall == small' = 0 /\\ big' = big\n\
        EmptyBig == big' = 0 /\\ small' = small\n\
        SmallToBig == IF big + small =< 5 THEN big' = big + small /\\ small' = 0 \
                      ELSE big' = 5 /\\ small' = small - (5 - big)\n\
        BigToSmall == IF big + small =< 3 THEN big' = 0 /\\ small' = big + small \
                      ELSE big' = small - (3 - big) /\\ small' = 3\n\
        Next == FillSmall \\/ FillBig \\/ EmptySmall \\/ EmptyBig \\/ SmallToBig \\/ BigToSmall\n\
        NotSolved == big # 4";
    let r = check(spec, "INIT Init\nNEXT Next\nINVARIANT TypeOK", 1);
    assert_eq!(r.outcome, Outcome::Ok);
    // TLC: 97 states generated, 16 distinct states found, depth 8.
    assert_eq!((r.stats.generated, r.stats.distinct, r.stats.depth), (97, 16, 8));
    let r = check(spec, "INIT Init\nNEXT Next\nINVARIANT NotSolved", 1);
    assert_eq!(r.outcome, Outcome::InvariantViolated("NotSolved".into()));
    assert_eq!(r.trace.len(), 7);
}

#[test]
fn unchanged_and_exists() {
    let spec = "EXTENDS Naturals\nCONSTANT N\nVARIABLES x, y\n\
        vars == <<x, y>>\n\
        Init == x \\in 1..N /\\ y = 0\n\
        Next == \\E i \\in 1..N : x' = i /\\ UNCHANGED y\n\
        Spec == Init /\\ [][Next]_vars";
    let r = check(spec, "CONSTANT N = 3\nSPECIFICATION Spec", 1);
    assert_eq!(r.outcome, Outcome::Ok);
    assert_eq!((r.stats.init_distinct, r.stats.distinct, r.stats.generated), (3, 3, 3 + 9));
}

/// TLC passes arguments lazily to every definition it evaluates from TLA+
/// text, also standard-module ones without a Java override, and
/// evaluates them for the Java overrides tlx runs from their TLA+ text.
#[test]
fn std_definitions_without_override_take_lazy_arguments() {
    let (_dir, path) = write_spec("M", "EXTENDS Naturals, Bags, TLCExt, Randomization\nUse(a) == 0");
    let mut prog = Program::load(&path, &[]).unwrap_or_else(|e| panic!("{e:?}"));
    let ids: Vec<_> = ["SubBag", "AssertEq", "TestRandomSetOfSubsets", "TLCModelValue", "TLCGetOrDefault", "Use"]
        .iter()
        .map(|n| match prog.lookup_root(n) {
            Some(RootSymbol::Def(d)) => d,
            _ => panic!("{n} not defined"),
        })
        .collect();
    let ip = Interp::new(prog, Default::default()).unwrap_or_else(|e| panic!("{e}"));
    let lazy: Vec<bool> = ids.iter().map(|d| ip.defers_arg_errors(*d)).collect();
    assert_eq!(lazy, [true, true, true, false, false, true]);
}

/// A 0-ary definition applying a higher-order operator is cacheable per
/// state when the operators it passes are state-level, not when a
/// LAMBDA or a definition it passes reads the next state or is random.
#[test]
fn higher_order_applications_are_state_cacheable() {
    let body = "EXTENDS Naturals, Sequences, TLC\nVARIABLES q, n\n\
                MapSeq(s, Op(_)) == [i \\in DOMAIN s |-> Op(s[i])]\n\
                Inc(x) == x + 1\nNextInc(x) == x + n'\n\
                Doubled == MapSeq(q, LAMBDA x : 2 * x)\nBumped == MapSeq(q, Inc)\n\
                Shifted == MapSeq(q, LAMBDA x : x + n')\nPushed == MapSeq(q, NextInc)\n\
                Random == MapSeq(q, LAMBDA x : RandomElement({x, x + 1}))";
    let (_dir, path) = write_spec("M", body);
    let mut prog = Program::load(&path, &[]).unwrap_or_else(|e| panic!("{e:?}"));
    let ids: Vec<_> = ["Doubled", "Bumped", "Shifted", "Pushed", "Random", "MapSeq"]
        .iter()
        .map(|n| match prog.lookup_root(n) {
            Some(RootSymbol::Def(d)) => d,
            _ => panic!("{n} not defined"),
        })
        .collect();
    let ip = Interp::new(prog, Default::default()).unwrap_or_else(|e| panic!("{e}"));
    let cacheable: Vec<bool> = ids.iter().map(|d| ip.is_state_cacheable(*d)).collect();
    assert_eq!(cacheable, [true, true, false, false, false, false]);
    // (Arguments are still passed by name to higher-order definitions in actions.)
    assert!(ip.is_action_level(ids[5]));
}

#[test]
fn deadlock_detected() {
    let spec = "EXTENDS Naturals\nVARIABLE x\nInit == x = 0\nNext == x < 3 /\\ x' = x + 1";
    let r = check(spec, "INIT Init\nNEXT Next", 1);
    assert_eq!(r.outcome, Outcome::Deadlock);
    assert_eq!(r.trace.len(), 4);
}

#[test]
fn synthesized_apply_can_drop_before_its_lazy_result() {
    use tlx_sema::hir::{DefKind, Expr, VarId};
    use tlx_value::{ops, Value};

    let ip = interp("VARIABLE x\nCapture(arg) == [index \\in {0} |-> arg']", "");
    let def = ip.prog.defs.iter().position(|def| &*def.name == "Capture").unwrap();
    assert!(matches!(ip.prog.defs[def].kind, DefKind::Op(_)));
    let before = vec![Value::Int(1)];
    let after = vec![Some(Value::Int(2))];
    let context = Ctx::action(&before, &after, 1).lazy(true);
    let result = {
        let argument = Expr::new(ExprKind::Var(VarId(0)), Default::default());
        let apply =
            Expr::new(ExprKind::Apply { op: OpRef::Def(tlx_sema::hir::DefId(def as u32)), args: vec![argument] }, Default::default());
        ip.eval(&apply, &Env::default(), &context).unwrap()
    };
    drop((ip, before, after));
    assert!(matches!(result, Value::LazyFcn(_)));
    assert_eq!(ops::apply(&result, &Value::Int(0)).unwrap(), Value::Int(2));
}

#[test]
fn selecting_a_lazy_function_does_not_force_its_body() {
    let got = eval_defs(
        r#"T1 == DOMAIN (<<[x \in {3} |-> (1 :> "ab")[x]]>>)[1]
T3 == ((<<[x \in {3} |-> (1 :> "ab")[x]]>>)[1])[3]
"#,
        &["T1", "T3"],
    );
    assert_eq!(got[0], "{3}");
    assert!(got[1].starts_with("ERROR:"), "applying the selected function must fail: {}", got[1]);
}

/// Equal pairs can still carry different lookup witnesses. EXCEPT must retain
/// the replacement even when both functions share the pair allocation.
#[test]
fn except_preserves_replacement_domain_witness() {
    use tlx_sema::hir::DefKind;
    use tlx_value::{ops, FcnDom, Value};

    let ip = interp(
        r#"EXTENDS Naturals
Direct(f, g) == [<<f>> EXCEPT ![1] = g]
Nested(f, g) == [<<[a |-> f]>> EXCEPT ![1].a = g]
"#,
        "",
    );
    let pairs: Arc<[(Value, Value)]> = vec![(Value::Int(0), Value::Int(7))].into();
    for name in ["Direct", "Nested"] {
        let def = ip.prog.defs.iter().find(|d| &*d.name == name).expect("definition");
        let DefKind::Op(body) = &def.kind else { panic!("body") };
        for (before, after) in [(FcnDom::Enumerated, FcnDom::Interval), (FcnDom::Interval, FcnDom::Enumerated)] {
            let env = Env::default()
                .bind_val(def.params[0], Value::Fcn(pairs.clone(), before))
                .bind_val(def.params[1], Value::Fcn(pairs.clone(), after));
            // A fresh HIR root bypasses code_of and exercises the tree's
            // EXCEPT path; the program-owned root uses code.rs.
            let mut tree = body.clone();
            tree.kind = Arc::new((*body.kind).clone());
            assert!(ip.prog.expr_id(body).is_some());
            assert!(ip.prog.expr_id(&tree).is_none());
            for expr in [body, &tree] {
                let result = ip.eval(expr, &env, &Ctx::NONE).unwrap();
                let mut inner = ops::select(&result, &Value::Int(1)).unwrap().unwrap();
                if name == "Nested" {
                    inner = ops::select(&inner, &Value::Str(tlx_value::intern::Sym::new("a"))).unwrap().unwrap();
                }
                assert!(
                    matches!(&inner, Value::Fcn(ps, dom) if Arc::ptr_eq(ps, &pairs) && *dom == after),
                    "{name}: {before:?} -> {after:?}"
                );
                assert_eq!(
                    ops::select(&inner, &Value::ModelValue(tlx_value::intern::Sym::new("absent"))).is_err(),
                    after == FcnDom::Interval
                );
            }
        }
    }
}

#[test]
fn except_noop_keeps_rhs_effects_and_lazy_tuple_key_update() {
    use std::sync::atomic::{AtomicUsize, Ordering};
    use tlx_sema::hir::DefKind;
    use tlx_value::{lazy::LazyFcn, ops, Value};

    #[derive(Debug)]
    struct CountingFcn(Arc<AtomicUsize>);
    impl LazyFcn for CountingFcn {
        fn domain(&self) -> tlx_value::Result<Value> {
            Ok(Value::Set(vec![Value::tuple(vec![Value::Int(1), Value::Int(2)])].into()))
        }
        fn apply(&self, _: &Value) -> tlx_value::Result<Value> {
            self.0.fetch_add(1, Ordering::Relaxed);
            Ok(Value::Int(7))
        }
    }
    let ip = interp(
        r#"EXTENDS Naturals, TLC
Update(f) == [f EXCEPT ![1, 2] = @]
Effect(f) == [f EXCEPT ![1] = IF TLCSet(1, 123) THEN @ ELSE @]
Get == TLCGet(1)
"#,
        "",
    );
    let eval = |name: &str, arg: Option<Value>| {
        let d = ip.prog.defs.iter().find(|d| &*d.name == name).unwrap();
        let DefKind::Op(body) = &d.kind else { panic!("operator body") };
        let env = arg.map_or_else(Env::default, |v| Env::default().bind_val(d.params[0], v));
        ip.eval(body, &env, &Ctx::NONE).unwrap()
    };
    let calls = Arc::new(AtomicUsize::new(0));
    let result = eval("Update", Some(Value::LazyFcn(Arc::new(CountingFcn(calls.clone())))));
    assert_eq!(calls.load(Ordering::Relaxed), 1, "only the updated point is evaluated");
    assert_eq!(ops::apply(&result, &Value::tuple(vec![Value::Int(1), Value::Int(2)])).unwrap(), Value::Int(7));
    assert_eq!(calls.load(Ordering::Relaxed), 1, "even an equal replacement is stored on a lazy function");
    let original = Value::tuple(vec![Value::Int(7)]);
    assert_eq!(eval("Effect", Some(original.clone())), original);
    assert_eq!(eval("Get", None), Value::Int(123), "the no-op replacement still runs its effect");
}

/// A standalone module whose first definition (`DefId(0)`) is a 0-ary cacheable
/// `LET` inside (or enclosing) an `EXCEPT` update must not collide with `AT`
/// (`@`), in either `code.rs` or `eval_tree`.
#[test]
fn def_id_zero_let_cache_does_not_collide_with_except_at() {
    use tlx_sema::hir::{DefId, Expr};

    // Standalone modules without `EXTENDS` assign `DefId(0)` directly to `a`.
    let cases = [
        ("ASSUME [[k \\in {1} |-> 2] EXCEPT ![1] = LET a == @ IN {a, 3}] = <<{2, 3}>>\n", true),
        ("ASSUME (LET a == 10 IN [[k \\in {1} |-> 2] EXCEPT ![1] = <<@, a>>]) = <<<<2, 10>>>>\n", true),
        ("EXTENDS Naturals\nASSUME [[k \\in {1} |-> 2] EXCEPT ![1] = LET a == @ IN a + 1] = <<3>>\n", false),
        ("EXTENDS Naturals\nASSUME (LET a == 10 IN [[k \\in {1} |-> 2] EXCEPT ![1] = @ + a]) = <<12>>\n", false),
    ];
    for (i, (body, expect_def0)) in cases.iter().enumerate() {
        let (_dir, path) = write_spec("M", body);
        let prog = Program::load(&path, &[]).unwrap_or_else(|e| panic!("case {i}: {e:?}"));
        let ip = Interp::new(prog, Default::default()).unwrap_or_else(|e| panic!("case {i}: {e}"));
        let a_idx = ip.prog.defs.iter().position(|d| d.name.as_ref() == "a").expect("LET `a`");
        if *expect_def0 {
            assert_eq!(a_idx, 0, "case {i}: expected `a` to be DefId(0)");
        }
        assert!(ip.is_let_cacheable(DefId(a_idx as u32)), "case {i}: `a` must be a cacheable 0-ary LET");
        assert_eq!(ip.prog.assumes.len(), 1, "case {i}: expected one ASSUME");
        let assume_expr = &ip.prog.assumes[0].expr;
        assert!(ip.prog.expr_id(assume_expr).is_some(), "case {i}: assume expression is in arena");
        // Exercise both `code.rs` (arena root) and `eval_tree` (detached LHS
        // `EXCEPT`/`LET` expression, plus detached root).
        assert_eq!(ip.eval(assume_expr, &Env::default(), &Ctx::NONE).unwrap(), tlx_value::Value::TRUE, "case {i} (code.rs)");
        let ExprKind::Builtin { args, .. } = &*assume_expr.kind else { panic!("case {i}: expected equality") };
        let lhs = &args[0];
        let rhs = ip.eval(&args[1], &Env::default(), &Ctx::NONE).unwrap();
        let detached_lhs = Expr::new((*lhs.kind).clone(), lhs.span);
        assert!(ip.prog.expr_id(&detached_lhs).is_none());
        assert_eq!(ip.eval(&detached_lhs, &Env::default(), &Ctx::NONE).unwrap(), rhs, "case {i} (eval_tree)");
    }
}

/// 2-binder quantifiers cache pure outer-binder guards while preserving exact
/// TLC short-circuiting, empty-domain, and error-order semantics.
#[test]
fn two_binder_quantifier_guard_caching_and_error_order() {
    use tlx_sema::hir::{DefKind, Expr};

    let body = r#"EXTENDS Naturals
OuterForall == \A x \in 1..4, y \in 1..3 : (y > 1) => (x + y >= 3)
OuterExists == \E x \in 1..4, y \in 1..3 : (y = 3) /\ (x = 4)
OuterConjunction == \A x \in 1..3, y \in 1..3 : (y > 0) /\ (x > 0)
InnerGuard == \A x \in 1..3, y \in 1..2 : (x > 1) => (x + y >= 3)
EmptySecondOuterErr == \A x \in 1..3, y \in {} : (y \div (y - y) = 0) => FALSE
EmptySecondInnerErr == \A x \in 1..3, y \in {} : (x \div (x - x) = 0) => FALSE
EmptyFirstOuterErr == \A x \in {}, y \in 1..3 : (y \div (y - y) = 0) => FALSE
EmptySecondExists == \E x \in 1..3, y \in {} : (y \div (y - y) = 0) /\ TRUE
ShortCircuitOuterErr == \A x \in 1..3, y \in 1..3 : (x # x /\ y \div (y - y) = 0) => FALSE
InnerGuardErrors == \A x \in 1..3, y \in 1..2 : (x \div (x - x) = 0) => TRUE
OuterGuardErrors == \A x \in 1..3, y \in 1..2 : (y \div (y - y) = 0) => TRUE
StaleFalseMustNotMask == \A x \in 1..3, y \in 1..2 : (y > 1 /\ (x + y) \div (x - x) = 0) => TRUE
StreamedTwo == \A x \in SUBSET {1, 2}, y \in SUBSET {1, 2} : (y \subseteq {1, 2}) => (x \subseteq {1, 2})
"#;
    let (_dir, path) = write_spec("M", body);
    let mut prog = Program::load(&path, &[]).unwrap_or_else(|e| panic!("{e:?}"));
    let ok_cases = [
        ("OuterForall", "TRUE"),
        ("OuterExists", "TRUE"),
        ("OuterConjunction", "TRUE"),
        ("InnerGuard", "TRUE"),
        ("EmptySecondOuterErr", "TRUE"),
        ("EmptySecondInnerErr", "TRUE"),
        ("EmptyFirstOuterErr", "TRUE"),
        ("EmptySecondExists", "FALSE"),
        ("ShortCircuitOuterErr", "TRUE"),
        ("StreamedTwo", "TRUE"),
    ];
    let err_cases = ["InnerGuardErrors", "OuterGuardErrors", "StaleFalseMustNotMask"];
    let mut defs = Vec::new();
    for name in ok_cases.iter().map(|(n, _)| *n).chain(err_cases) {
        let Some(RootSymbol::Def(d)) = prog.lookup_root(name) else { panic!("{name} not defined") };
        defs.push((name, d));
    }
    let ip = Interp::new(prog, Default::default()).unwrap();
    let eval_both = |d: tlx_sema::hir::DefId| {
        let DefKind::Op(body) = &ip.prog.defs[d.idx()].kind else { panic!("operator body") };
        let compiled = ip.eval(body, &Env::default(), &Ctx::NONE);
        let detached = Expr::new((*body.kind).clone(), body.span);
        let walked = ip.eval(&detached, &Env::default(), &Ctx::NONE);
        (compiled, walked)
    };
    for ((name, expected), (_, d)) in ok_cases.iter().zip(&defs) {
        let (compiled, walked) = eval_both(*d);
        assert_eq!(compiled.unwrap().to_string(), *expected, "{name} (code.rs)");
        assert_eq!(walked.unwrap().to_string(), *expected, "{name} (eval_tree)");
    }
    for (name, d) in defs.iter().skip(ok_cases.len()) {
        let (compiled, walked) = eval_both(*d);
        let ec = compiled.expect_err(&format!("{name} (code.rs) must error")).to_string();
        let ew = walked.expect_err(&format!("{name} (eval_tree) must error")).to_string();
        assert!(ec.contains("\\div"), "{name} (code.rs): unexpected error {ec}");
        assert!(ew.contains("\\div"), "{name} (eval_tree): unexpected error {ew}");
    }
}

mod analysis_cache {
    // Regression tests for `tlx-eval` call-graph analysis (`Let.defs`-complete
    // `def_recursive_fn` / `let_cacheable`), parameterized `INSTANCE` `TLCCache`
    // key disambiguation, and normal vs. paranoid evaluation parity.

    use std::sync::Arc;

    use tlx_eval::env::Env;
    use tlx_eval::eval::Ctx;
    use tlx_eval::Interp;
    use tlx_sema::hir::{DefId, DefKind, Expr, ExprKind, OpRef};
    use tlx_sema::Program;
    use tlx_value::Value;

    fn call_root(ip: &Arc<Interp>, name: &str) -> Value {
        let d = ip.root_def(name).unwrap_or_else(|| panic!("missing root def {name}"));
        let e = Expr::new(ExprKind::Apply { op: OpRef::Def(d), args: Vec::new() }, Default::default());
        ip.eval(&e, &Env::default(), &Ctx::NONE).unwrap_or_else(|err| panic!("{name} failed: {err}"))
    }

    fn find_let_def(ip: &Interp, name: &str) -> DefId {
        (0..ip.prog.defs.len())
            .map(|i| DefId(i as u32))
            .find(|&d| ip.prog.def_is_let(d) && &*ip.prog.defs[d.idx()].name == name)
            .unwrap_or_else(|| panic!("missing LET def {name}"))
    }

    /// Regression for `CODE-18`: a `LET`-defined recursive function whose
    /// self-application lives inside an inner `LET` definition must be classified
    /// as `def_recursive_fn` and `let_cacheable`, memoize linearly via
    /// `RecursiveFcn`, and agree between normal and `paranoid` modes — including
    /// syntactic perturbations with mutually referencing `LET` definitions.
    #[test]
    fn let_nested_recursive_fn_classified_cached_and_memoized() {
        let dir = tlx_testkit::TempDir::new("let-nested-rec-fn");
        let body = r#"EXTENDS Integers

    InnerLetRec ==
        LET f[n \in 0..4] ==
            IF n = 0 THEN 1
            ELSE LET prev == f[n - 1]
                 IN prev + prev
        IN f[4]

    \* Deeper scaling probe: without `def_recursive_fn` + `let_cacheable`
    \* memoization, evaluating `g[24]` would either stack-overflow in eager
    \* `fn_construct` or blow up O(2^24).
    InnerLetMemoScale ==
        LET g[n \in 0..24] ==
            IF n = 0 THEN 1
            ELSE LET step == g[n - 1]
                 IN step + step
        IN g[24]

    \* Syntactic perturbation: mutual recursion between a `LET` function and a
    \* `RECURSIVE` helper operator inside the same `LET` block.
    MutualLetRec ==
        LET RECURSIVE helper(_)
            h[n \in 0..6] == IF n = 0 THEN 1 ELSE helper(n)
            helper(k) == LET prev == h[k - 1] IN prev + prev
        IN h[6]
    "#;
        let path = dir.write("LetNestedRec.tla", &tlx_testkit::module("LetNestedRec", body));

        for paranoid in [false, true] {
            let prog = Program::load(&path, &[]).expect("load");
            let mut ip = Interp::new(prog, Default::default()).expect("interp");
            Arc::get_mut(&mut ip).expect("unique").set_paranoid(paranoid);

            for fn_name in ["f", "g", "h"] {
                let d = find_let_def(&ip, fn_name);
                assert!(matches!(ip.prog.defs[d.idx()].kind, DefKind::Fn { .. }), "{fn_name} must be DefKind::Fn");
                assert!(ip.is_recursive(d), "{fn_name} must lie on a call-graph cycle");
                assert!(ip.is_recursive_fn(d), "{fn_name} must be classified as def_recursive_fn");
                assert!(ip.is_let_cacheable(d), "{fn_name} must be classified as let_cacheable");
            }

            assert_eq!(call_root(&ip, "InnerLetRec"), Value::Int(16), "paranoid={paranoid}");
            assert_eq!(call_root(&ip, "InnerLetMemoScale"), Value::Int(1 << 24), "paranoid={paranoid}");
            assert_eq!(call_root(&ip, "MutualLetRec"), Value::Int(64), "paranoid={paranoid}");
        }
    }

    /// Regression for `CODE-09` / `CODE-11`: `TLCCache(expr, closure)` inside two
    /// parameterized `INSTANCE` expansions shares the same source `expr.span` in
    /// module `M`, so `TlcCache` must disambiguate them via `Arc::as_ptr(&expr.kind)`
    /// and return `1` and `2` respectively (in both call orders).
    #[test]
    fn tlc_cache_disambiguates_parameterized_instances_with_same_span() {
        let dir = tlx_testkit::TempDir::new("tlc-cache-instances");
        dir.write(
            "M.tla",
            &tlx_testkit::module(
                "M",
                r#"EXTENDS Integers, TLCExt
    CONSTANT K
    Cached == TLCCache(K, 0)
    Derived == TLCCache(K + 10, {0})
    "#,
            ),
        );
        let main_path = dir.write(
            "Main.tla",
            &tlx_testkit::module(
                "Main",
                r#"EXTENDS Integers
    I1 == INSTANCE M WITH K <- 1
    I2 == INSTANCE M WITH K <- 2
    V1 == I1!Cached
    V2 == I2!Cached
    D1 == I1!Derived
    D2 == I2!Derived
    Pair == <<I1!Cached, I2!Cached, I1!Derived, I2!Derived>>
    "#,
            ),
        );

        let prog = Program::load(&main_path, &[dir.path().to_path_buf()]).expect("load Main");
        let ip = Interp::new(prog, Default::default()).expect("interp");

        assert_eq!(call_root(&ip, "V1"), Value::Int(1));
        assert_eq!(call_root(&ip, "V2"), Value::Int(2));
        assert_eq!(call_root(&ip, "D1"), Value::Int(11));
        assert_eq!(call_root(&ip, "D2"), Value::Int(12));
        assert_eq!(call_root(&ip, "Pair"), Value::tuple(vec![Value::Int(1), Value::Int(2), Value::Int(11), Value::Int(12)]));

        // Reverse order on a fresh interpreter to confirm symmetry.
        let prog2 = Program::load(&main_path, &[dir.path().to_path_buf()]).expect("load Main 2");
        let ip2 = Interp::new(prog2, Default::default()).expect("interp 2");
        assert_eq!(call_root(&ip2, "V2"), Value::Int(2));
        assert_eq!(call_root(&ip2, "V1"), Value::Int(1));
        assert_eq!(call_root(&ip2, "D2"), Value::Int(12));
        assert_eq!(call_root(&ip2, "D1"), Value::Int(11));
    }
}

mod pipeline_capability {
    // Eligibility tests for `InterpModel::can_pipeline_successors`.

    use tlx_eval::{Interp, InterpModel};
    use tlx_runtime::Model;
    use tlx_sema::Program;

    fn load(tla: &str, cfg: &str) -> InterpModel {
        let dir = tlx_testkit::TempDir::new("pipe-cap");
        let path = dir.write("M.tla", tla);
        let prog = Program::load(&path, &[]).unwrap_or_else(|e| panic!("{e:?}"));
        let cfg = tlx_front::cfg::parse_cfg(cfg).unwrap();
        let ip = Interp::new(prog, cfg).unwrap_or_else(|e| panic!("{e}"));
        InterpModel::new(ip).unwrap_or_else(|e| panic!("{e}"))
    }

    #[test]
    fn pure_model_enables_successor_pipelining() {
        let m = load(
            "---- MODULE M ----\n\
             EXTENDS Naturals\n\
             VARIABLE x\n\
             Init == x = 0\n\
             Next == x' \\in 0..20\n\
             Inv == x <= 20\n\
             ====\n",
            "INIT Init\nNEXT Next\nINVARIANT Inv\n",
        );
        assert!(m.can_pipeline_successors());
    }

    #[test]
    fn volatile_and_stateful_models_disable_successor_pipelining() {
        let cases = [
            (
                "TLCGet in Next",
                "---- MODULE M ----\nEXTENDS Naturals, TLC\nVARIABLE x\nInit == x = 0\nNext == x' = TLCGet(\"generated\")\n====\n",
                "INIT Init\nNEXT Next\n",
            ),
            (
                "TLCSet in Invariant",
                "---- MODULE M ----\nEXTENDS Naturals, TLC\nVARIABLE x\nInit == x = 0\nNext == x' = x + 1\nInv == TLCSet(1, x) /\\ x < 5\n====\n",
                "INIT Init\nNEXT Next\nINVARIANT Inv\n",
            ),
            (
                "PrintT via helper in Constraint",
                "---- MODULE M ----\nEXTENDS Naturals, TLC\nVARIABLE x\nLog(v) == PrintT(v)\nInit == x = 0\nNext == x' = x + 1\nC == Log(x) /\\ x < 3\n====\n",
                "INIT Init\nNEXT Next\nCONSTRAINT C\n",
            ),
            (
                "RandomElement in Next",
                "---- MODULE M ----\nEXTENDS Naturals, TLC\nVARIABLE x\nInit == x = 0\nNext == x' = RandomElement(1..5)\n====\n",
                "INIT Init\nNEXT Next\n",
            ),
            (
                "TLCExt!Trace",
                "---- MODULE M ----\nEXTENDS Naturals, Sequences, TLCExt\nVARIABLE x\nInit == x = 0\nNext == x' = Len(Trace)\n====\n",
                "INIT Init\nNEXT Next\n",
            ),
            (
                "Action composition (extra_generated)",
                "---- MODULE M ----\nEXTENDS Naturals\nVARIABLE x\nInit == x = 0\nStep == x' = (x + 1) % 5\nNext == Step \\cdot Step\n====\n",
                "INIT Init\nNEXT Next\n",
            ),
            (
                "Volatile builtin in VIEW",
                "---- MODULE M ----\nEXTENDS Naturals, TLC\nVARIABLE x\nInit == x = 0\nNext == x' = (x + 1) % 3\nV == <<x, TLCGet(\"level\")>>\n====\n",
                "INIT Init\nNEXT Next\nVIEW V\n",
            ),
            (
                "Higher-order operator parameter in Action env",
                "---- MODULE M ----\nEXTENDS Naturals, TLC\nVARIABLE x\nApply(Op(_), v) == Op(v) /\\ x' = v\nInit == x = 0\nNext == \\E v \\in 1..3 : Apply(PrintT, v)\n====\n",
                "INIT Init\nNEXT Next\n",
            ),
            (
                "_POSSIBLE predicate",
                "---- MODULE M ----\nEXTENDS Naturals\nVARIABLE x\nInit == x = 0\nNext == x' = (x + 1) % 3\nP == x = 2\n====\n",
                "INIT Init\nNEXT Next\n_POSSIBLE P\n",
            ),
        ];

        for (label, tla, cfg) in cases {
            let m = load(tla, cfg);
            assert!(!m.can_pipeline_successors(), "expected pipelining disabled for: {label}");
        }
    }

    #[test]
    fn view_error_after_invariant_violation_preserves_exact_generated_count() {
        use tlx_runtime::{explore, Options, Outcome};

        // First successor `queue' = <<1>>` violates Inv; second successor `queue' = <<>>`
        // fails VIEW evaluation (`Head(<<>>)`), which increments `extra_generated()`.
        let tla = "---- MODULE M ----\n\
                   EXTENDS Naturals, Sequences\n\
                   VARIABLE queue\n\
                   Init == queue = <<0>>\n\
                   Next == \\E x \\in {1, 2} : queue' = IF x = 1 THEN <<1>> ELSE <<>>\n\
                   Inv == queue # <<1>>\n\
                   OkInv == TRUE\n\
                   V == Head(queue)\n\
                   ====\n";

        // Violation precedes the VIEW error: FIFO order stops at `queue = <<1>>`, so
        // the later failing successor must NOT inflate `generated` (2, not 3).
        let m_viol = load(tla, "INIT Init\nNEXT Next\nINVARIANT Inv\nVIEW V\n");
        assert!(m_viol.can_pipeline_successors());
        let r_viol = explore(&m_viol, &Options { workers: 1, check_deadlock: false, ..Default::default() });
        assert_eq!(r_viol.outcome, Outcome::InvariantViolated("Inv".into()));
        assert_eq!(r_viol.stats.distinct, 2);
        assert_eq!(r_viol.stats.generated, 2);

        // Control: when no earlier violation occurs, the VIEW error is reached and
        // its failing state MUST still be counted (`generated == 3`).
        let m_err = load(tla, "INIT Init\nNEXT Next\nINVARIANT OkInv\nVIEW V\n");
        assert!(m_err.can_pipeline_successors());
        let r_err = explore(&m_err, &Options { workers: 1, check_deadlock: false, ..Default::default() });
        assert!(matches!(r_err.outcome, Outcome::Error(_)), "expected VIEW error, got {:?}", r_err.outcome);
        assert_eq!(r_err.stats.distinct, 2);
        assert_eq!(r_err.stats.generated, 3);
    }

    #[test]
    fn incomplete_successor_after_invariant_violation_preserves_exact_generated_count() {
        use tlx_runtime::{explore, ErrorContext, Options, Outcome};

        // First successor violates Inv; second successor leaves `y'` unassigned
        // (`IncompleteState`), which calls `count_generated()`.
        let tla = "---- MODULE M ----\n\
                   EXTENDS Naturals\n\
                   VARIABLES x, y\n\
                   Init == x = 0 /\\ y = 0\n\
                   Next == \\E k \\in {1, 2} : IF k = 1 THEN x' = 1 /\\ y' = 0 ELSE x' = 2\n\
                   Inv == x # 1\n\
                   OkInv == TRUE\n\
                   ====\n";

        let m_viol = load(tla, "INIT Init\nNEXT Next\nINVARIANT Inv\n");
        assert!(m_viol.can_pipeline_successors());
        let r_viol = explore(&m_viol, &Options { workers: 1, check_deadlock: false, ..Default::default() });
        assert_eq!(r_viol.outcome, Outcome::InvariantViolated("Inv".into()));
        assert_eq!(r_viol.stats.distinct, 2);
        assert_eq!(r_viol.stats.generated, 2);

        // Control: without an earlier violation, the incomplete successor error is
        // reached and its failing state MUST still be counted (`generated == 3`).
        let m_err = load(tla, "INIT Init\nNEXT Next\nINVARIANT OkInv\n");
        assert!(m_err.can_pipeline_successors());
        let r_err = explore(&m_err, &Options { workers: 1, check_deadlock: false, ..Default::default() });
        assert!(
            matches!(&r_err.outcome, Outcome::Error(e) if matches!(e.context, ErrorContext::IncompleteState { .. })),
            "expected IncompleteState error, got {:?}",
            r_err.outcome
        );
        assert_eq!(r_err.stats.distinct, 2);
        assert_eq!(r_err.stats.generated, 3);
    }
}

mod let_action_target {
    // Regression tests for `LET`-wrapped assignment targets in `Init` and `Next`,
    // plus `subsetfilter` and `exists_subset` recognition of `LET`-wrapped
    // variable/local references.

    use tlx_eval::env::Env;
    use tlx_eval::eval::Ctx;
    use tlx_eval::{Interp, InterpModel};
    use tlx_sema::hir::DefKind;
    use tlx_value::{ops, Value};

    fn load_model(body: &str, cfg: &str) -> InterpModel {
        let dir = tlx_testkit::TempDir::new("let-action-target");
        let path = dir.write("M.tla", &tlx_testkit::module("M", body));
        let prog = tlx_sema::Program::load(&path, &[]).unwrap_or_else(|e| panic!("{e:?}"));
        let cfg = tlx_front::cfg::parse_cfg(cfg).unwrap();
        let ip = Interp::new(prog, cfg).unwrap_or_else(|e| panic!("{e}"));
        InterpModel::new(ip).unwrap_or_else(|e| panic!("{e}"))
    }

    fn init_states(body: &str, cfg: &str) -> Vec<Vec<Value>> {
        let model = load_model(body, cfg);
        let mut out = Vec::new();
        model
            .ip
            .init_states(model.init_expr(), &mut |s| {
                out.push(s.iter().map(|v| v.clone().expect("assigned init var")).collect());
                Ok(true)
            })
            .unwrap();
        out
    }

    fn next_successors(body: &str, cfg: &str, s0: Vec<Value>) -> Vec<Vec<Value>> {
        let model = load_model(body, cfg);
        let mut out = Vec::new();
        for action in model.actions() {
            model
                .ip
                .successors(&s0, 0, action, &mut |s1| {
                    out.push(s1.iter().map(|v| v.clone().expect("assigned next var")).collect());
                    Ok(true)
                })
                .unwrap();
        }
        out
    }

    fn eval_set(body: &str, name: &str) -> Vec<Value> {
        let dir = tlx_testkit::TempDir::new("let-subsetfilter");
        let path = dir.write("M.tla", &tlx_testkit::module("M", body));
        let ip = Interp::new(tlx_sema::Program::load(&path, &[]).unwrap(), Default::default()).unwrap();
        let def = ip.root_def(name).unwrap();
        let DefKind::Op(expr) = &ip.prog.defs[def.idx()].kind else { panic!("expected operator") };
        let val = ip.eval(expr, &Env::default(), &Ctx::NONE).unwrap();
        ops::enumerate(&val).unwrap()
    }

    const CFG: &str = "INIT Init\nNEXT Next\n";

    #[test]
    fn init_let_wrapped_targets_match_plain_assignments() {
        let let_body = r#"
    EXTENDS Integers
    VARIABLES x, y, z
    Init ==
      /\ (LET a == 1 IN x) = 2
      /\ (LET b == 10 IN y) \in {2, 3}
      /\ (LET c == 1 \div 0 IN LET d == z IN d) \subseteq {1, 2}
    Next == UNCHANGED <<x, y, z>>
    "#;
        let plain_body = r#"
    EXTENDS Integers
    VARIABLES x, y, z
    Init ==
      /\ x = 2
      /\ y \in {2, 3}
      /\ z \subseteq {1, 2}
    Next == UNCHANGED <<x, y, z>>
    "#;
        let got = init_states(let_body, CFG);
        let want = init_states(plain_body, CFG);
        assert_eq!(got.len(), 8);
        assert_eq!(got, want);
    }

    #[test]
    fn next_let_wrapped_targets_preserve_scoping_and_match_plain() {
        let let_body = r#"
    EXTENDS Integers
    VARIABLES x, y
    Target == LET a == 1 IN x'
    Assign(t, v) == t = v
    AssignPrimed(t, v) == t' = v
    Init == x = 0 /\ y = 0
    A1 == (LET a == 1 IN x)' = x + 1 /\ UNCHANGED (LET b == 2 IN y)
    A2 == (LET a == 1 IN x') = x + 1 /\ (LET a == 1 IN LET b == 2 IN y') \in {1, 2}
    A3 == Target = x + 1 /\ (LET outer == 10 IN (LET inner == 1 IN y') = outer)
    A4 == Assign(LET a == 1 IN x', x + 1) /\ AssignPrimed(LET a == 1 IN y, y + 2)
    A5 == (\A i \in {1} : (LET a == 1 IN x') = x + i) /\ (LET alias == y' IN alias) = y + 3
    Next == A1 \/ A2 \/ A3 \/ A4 \/ A5
    "#;
        let plain_body = r#"
    EXTENDS Integers
    VARIABLES x, y
    Init == x = 0 /\ y = 0
    A1 == x' = x + 1 /\ UNCHANGED y
    A2 == x' = x + 1 /\ y' \in {1, 2}
    A3 == x' = x + 1 /\ y' = 10
    A4 == x' = x + 1 /\ y' = y + 2
    A5 == (\A i \in {1} : x' = x + i) /\ y' = y + 3
    Next == A1 \/ A2 \/ A3 \/ A4 \/ A5
    "#;
        let s0 = vec![Value::Int(0), Value::Int(0)];
        let got = next_successors(let_body, CFG, s0.clone());
        let want = next_successors(plain_body, CFG, s0);
        assert_eq!(got.len(), 6);
        assert_eq!(got, want);
    }

    #[test]
    fn subsetfilter_and_exists_subset_recognize_let_wrapped_targets() {
        // 1..40 powerset has 2^40 subsets: completing instantly proves pruning fired
        // on `LET`-wrapped set-filter targets.
        let filter_body = r#"
    EXTENDS Integers, FiniteSets
    OnlySmall(S) == \A e \in S : e <= 2
    FCard == {E \in SUBSET (1..40) : Cardinality(LET a == 1 IN E) = 2 /\ 1 \in (LET b == 2 IN E)}
    FCardPlain == {E \in SUBSET (1..40) : Cardinality(E) = 2 /\ 1 \in E}
    FAlias == {E \in SUBSET (1..20) : (LET a == E IN a) \subseteq {1, 2}}
    FHelper == {E \in SUBSET (1..20) : OnlySmall(LET a == 1 IN E)}
    FPlain == {E \in SUBSET (1..20) : E \subseteq {1, 2}}
    "#;
        let fcard = eval_set(filter_body, "FCard");
        assert_eq!(fcard.len(), 39);
        assert_eq!(fcard, eval_set(filter_body, "FCardPlain"));

        let fplain = eval_set(filter_body, "FPlain");
        assert_eq!(fplain.len(), 4);
        assert_eq!(eval_set(filter_body, "FAlias"), fplain);
        assert_eq!(eval_set(filter_body, "FHelper"), fplain);

        // `exists_subset` over `SUBSET (1..20)` with `LET`-wrapped binder `E`.
        let exists_body = r#"
    EXTENDS Integers, FiniteSets
    VARIABLE x
    Init == x = {}
    Next ==
      \E E \in SUBSET (1..20) :
        /\ (\A e \in (LET a == 1 IN E) : e <= 2)
        /\ 1 \in (LET b == E IN b)
        /\ x' = E
    "#;
        let succs = next_successors(exists_body, CFG, vec![Value::empty_set()]);
        assert_eq!(succs.len(), 2);
        assert_eq!(succs[0][0], Value::set_from(vec![Value::Int(1)]).unwrap());
        assert_eq!(succs[1][0], Value::set_from(vec![Value::Int(1), Value::Int(2)]).unwrap());

        // Primed-variable action `subsetfilter` over `SUBSET (1..28)` (2^28 subsets)
        // using both `(LET ... IN x')`, `(LET ... IN x)'`, and a 0-ary helper.
        let primed_body = r#"
    EXTENDS Integers
    VARIABLE x
    Target == LET a == 1 IN x'
    Init == x = {}
    Next ==
      /\ x' \in SUBSET (1..28)
      /\ (1..26) \subseteq Target
      /\ 27 \notin (LET b == 2 IN x)'
      /\ 28 \in (LET c == 3 IN x')
    "#;
        let primed_succs = next_successors(primed_body, CFG, vec![Value::empty_set()]);
        assert_eq!(primed_succs.len(), 1);
        let mut expected: Vec<Value> = (1..=26).map(Value::Int).collect();
        expected.push(Value::Int(28));
        assert_eq!(primed_succs[0][0], Value::set_from(expected).unwrap());
    }
}

/// Regression for `LET L == a` / `LET L(u) == ...` capturing a by-name state
/// variable or effectful `TLCSet` argument inside `[k \in S |-> ...]`,
/// `{k \in S : ...}`, and quantifier guards: normal and paranoid modes must
/// agree across states and never suppress effects, hoist effectful quantifier
/// guards, or reuse stale cached values across state changes.
#[test]
fn let_capturing_by_name_state_and_effects_in_lazy_fn_filter_and_quant_guard() {
    let body = r#"EXTENDS Integers, TLC, FiniteSets
VARIABLE x

\* Action-level wrappers force by-name argument passing (`def_by_name`).
\* Outer 0-ary `LET L == a` (checked across states) and outer 1-ary `LET L(u) == ...`
\* plus inner `LET L == a` (evaluated per binder element, catching bogus memoization
\* or quantifier guard hoisting in `LazyMemo`, `FilterSet`, and `code/quant.rs`).
WithByNameFn0(a) ==
    LET L == a
    IN (LET f == [k \in 1..2 |-> L + k] IN f[1] + f[2])
       + IF FALSE THEN x' ELSE 0

WithByNameFnPerElem(a) ==
    LET L(u) == a + u
    IN (LET f == [k \in 1..2 |-> L(k)] IN f[1] + f[2])
       + IF FALSE THEN x' ELSE 0

WithByNameInnerLetFn(a) ==
    (LET f == [k \in 1..2 |-> LET L == a IN L + k] IN f[1] + f[2])
    + IF FALSE THEN x' ELSE 0

WithByNameFilter(a) ==
    LET L(u) == a = u
    IN Cardinality({k \in 1..3 : L(k)})
       + IF FALSE THEN x' ELSE 0

WithByNameQuantGuard(a) ==
    LET L(u) == a /\ u > 0
    IN (\E k \in 1..3 : L(1) /\ k = 2)
       /\ (TRUE \/ x' = x)

WithByNameInnerLetQuantGuard(a) ==
    (\E k \in 1..3 : (LET L == a IN L) /\ k = 2)
    /\ (TRUE \/ x' = x)

Tick(n) == TLCSet(1, TLCGet(1) + n) /\ TRUE
TickVal(n) == IF TLCSet(1, TLCGet(1) + n) THEN n ELSE 0

CheckFnState == WithByNameFn0(x)
CheckFilterState == WithByNameFilter(x)
CheckFn0Effect ==
    /\ TLCSet(1, 0)
    /\ WithByNameFn0(TickVal(1)) = 5
    /\ TLCGet(1) = 1
CheckFnPerElemEffect ==
    /\ TLCSet(1, 0)
    /\ WithByNameFnPerElem(TickVal(1)) = 5
    /\ TLCGet(1) = 2
CheckInnerLetFnEffect ==
    /\ TLCSet(1, 0)
    /\ WithByNameInnerLetFn(TickVal(1)) = 5
    /\ TLCGet(1) = 2
CheckFilterEffect ==
    /\ TLCSet(1, 0)
    /\ WithByNameFilter(TickVal(2)) = 1
    /\ TLCGet(1) = 6
CheckQuantGuardEffect ==
    /\ TLCSet(1, 0)
    /\ WithByNameQuantGuard(Tick(1))
    /\ TLCGet(1) = 2
CheckInnerLetQuantGuardEffect ==
    /\ TLCSet(1, 0)
    /\ WithByNameInnerLetQuantGuard(Tick(1))
    /\ TLCGet(1) = 2
"#;
    let (_dir, path) = write_spec("LetPurity", body);
    for paranoid in [false, true] {
        let prog = Program::load(&path, &[]).unwrap();
        let mut ip = Interp::new(prog, Default::default()).unwrap();
        Arc::get_mut(&mut ip).unwrap().set_paranoid(paranoid);
        let eval_in_state = |name: &str, x_val: i64| {
            let d = ip.root_def(name).unwrap();
            let e = tlx_sema::hir::Expr::new(ExprKind::Apply { op: OpRef::Def(d), args: vec![] }, Default::default());
            let s0 = [tlx_value::Value::Int(x_val)];
            let s1 = [Some(tlx_value::Value::Int(x_val))];
            ip.eval(&e, &Env::default(), &Ctx::action(&s0, &s1, 0)).unwrap()
        };
        // Across distinct states `x = 1` vs `x = 10`, `f` and filter must see the live `x`.
        assert_eq!(eval_in_state("CheckFnState", 1), tlx_value::Value::Int(5), "paranoid={paranoid}");
        assert_eq!(eval_in_state("CheckFnState", 10), tlx_value::Value::Int(23), "paranoid={paranoid}");
        assert_eq!(eval_in_state("CheckFilterState", 2), tlx_value::Value::Int(1), "paranoid={paranoid}");
        assert_eq!(eval_in_state("CheckFilterState", 9), tlx_value::Value::Int(0), "paranoid={paranoid}");
        // Effectful `TLCSet` captured through `LET` must not be memoized or hoisted out of binders.
        for check_name in [
            "CheckFn0Effect",
            "CheckFnPerElemEffect",
            "CheckInnerLetFnEffect",
            "CheckFilterEffect",
            "CheckQuantGuardEffect",
            "CheckInnerLetQuantGuardEffect",
        ] {
            assert_eq!(eval_in_state(check_name, 0), tlx_value::Value::Bool(true), "{check_name} (paranoid={paranoid})");
        }
    }
}

#[test]
fn choose_streams_normalized_intervals() {
    let body = "\
EXTENDS Integers\n\
Dom(n) == 0..n\n\
Pick(S, k) == CHOOSE z \\in S : z > k\n\
ReproTrue == CHOOSE x \\in 1..411248002 : TRUE\n\
PickGt10 == CHOOSE i \\in 1..411248002 : i > 10\n\
PickNeg == CHOOSE i \\in -500000000..500000000 : i >= -499999995\n\
PickSq == CHOOSE i \\in 1..411248002 : i * i > 100\n\
PickHelper == Pick(Dom(411248002), 5)\n\
PickShortCircuit == CHOOSE i \\in 1..411248002 : IF i = 3 THEN TRUE ELSE IF i < 3 THEN FALSE ELSE (1 \\div 0 = 0)\n\
PickMaxValid == CHOOSE x \\in 1..2147483647 : TRUE\n\
PickEmpty == CHOOSE x \\in 10..5 : TRUE\n\
PickOverflow == CHOOSE x \\in 0..2147483647 : TRUE\n\
PickTuple == CHOOSE <<a, b>> \\in 1..411248002 : TRUE\n\
PickCupLimit == CHOOSE x \\in (1..2000000) \\cup {} : TRUE\n\
PickFilterLimit == CHOOSE x \\in {i \\in 1..2000000 : TRUE} : TRUE\n\
PickFar == CHOOSE i \\in 1..411248002 : i > 1000\n";
    let (_dir, path) = write_spec("ChooseInterval", body);
    for paranoid in [false, true] {
        let prog = Program::load(&path, &[]).unwrap_or_else(|e| panic!("{e:?}"));
        let mut ip = Interp::new(prog, Default::default()).unwrap_or_else(|e| panic!("{e}"));
        Arc::get_mut(&mut ip).unwrap().set_paranoid(paranoid);
        let eval_def = |name: &str| {
            let d = ip.root_def(name).unwrap();
            let e = tlx_sema::hir::Expr::new(ExprKind::Apply { op: OpRef::Def(d), args: vec![] }, Default::default());
            ip.eval(&e, &Env::default(), &Ctx::NONE)
        };
        for (name, want) in [
            ("ReproTrue", "1"),
            ("PickGt10", "11"),
            ("PickNeg", "-499999995"),
            ("PickSq", "11"),
            ("PickHelper", "6"),
            ("PickShortCircuit", "3"),
            ("PickMaxValid", "1"),
        ] {
            let got = eval_def(name).unwrap_or_else(|e| panic!("{name} (paranoid={paranoid}): {e}"));
            assert_eq!(got.to_string(), want, "{name} (paranoid={paranoid})");
        }
        for (name, needle) in [
            ("PickEmpty", "no element of S satisfied P"),
            ("PickOverflow", "maximum representable size"),
            ("PickTuple", "non-tuple"),
            ("PickCupLimit", "Attempted to construct a set with too many elements (>1000000)"),
            ("PickFilterLimit", "Attempted to construct a set with too many elements (>1000000)"),
        ] {
            let err = eval_def(name).expect_err(&format!("{name} (paranoid={paranoid}) must fail"));
            assert!(err.to_string().contains(needle), "{name} (paranoid={paranoid}): {err}");
        }
        // Fuel accounting stops unbounded interval scans deterministically while
        // allowing early-witness picks within the same budget.
        let ok = ip.with_eval_fuel(100, || eval_def("PickShortCircuit")).unwrap();
        assert_eq!(ok.to_string(), "3", "budgeted PickShortCircuit (paranoid={paranoid})");
        let exhausted = ip.with_eval_fuel(100, || eval_def("PickFar")).expect_err("PickFar must hit eval fuel");
        assert!(exhausted.is_fuel_exhausted(), "PickFar (paranoid={paranoid}): {exhausted}");
    }
}
