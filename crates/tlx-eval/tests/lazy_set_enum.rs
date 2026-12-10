use tlx_eval::env::Env;
use tlx_eval::eval::Ctx;
use tlx_eval::{Interp, InterpModel};
use tlx_runtime::{explore, Options, Outcome};
use tlx_sema::hir::{ExprKind, OpRef, RootSymbol};
use tlx_sema::Program;

fn write_spec(name: &str, body: &str) -> (tlx_testkit::TempDir, std::path::PathBuf) {
    let dir = tlx_testkit::TempDir::new("lazy_set_enum");
    let path = dir.write(&format!("{name}.tla"), &tlx_testkit::module(name, body));
    (dir, path)
}

#[test]
fn is_finite_set_preserves_lazy_set_enum_semantics() {
    let body = r#"EXTENDS Integers, Sequences, FiniteSets, TLC
CONSTANTS m1, m2

\* Exact #473 repro and heterogeneous / oversized-interval set literals
ASSUME IsFiniteSet({[i \in Int |-> 1], [i \in Int |-> 2]})
ASSUME IsFiniteSet({1, "a"})
ASSUME IsFiniteSet({<<1>>, "a", TRUE})
ASSUME IsFiniteSet({1..2147483647, 0..2147483647})
ASSUME IsFiniteSet({0..2147483647, 1..2147483647})

\* Symmetric \cup with untyped model values and intervals
InfPair == {[i \in Int |-> 1], [i \in Int |-> 2]}
ASSUME IsFiniteSet(InfPair \cup {m1})
ASSUME IsFiniteSet({m1} \cup InfPair)
ASSUME m1 \in (InfPair \cup {m1})
ASSUME m1 \in ({m1} \cup InfPair)
ASSUME m2 \notin ({m1} \cup InfPair)
ASSUME IsFiniteSet((1..2) \cup {m1, 3})
ASSUME m1 \in ((1..2) \cup {m1, 3})
ASSUME IsFiniteSet((2..1) \cup InfPair)

\* Emptiness through Product / FcnSet / infinite union without normalizing LHS
ASSUME IsFiniteSet(InfPair \X {})
ASSUME IsFiniteSet([InfPair -> {}])
ASSUME ~IsFiniteSet(InfPair \cup Int)

\* Strict left-to-right element evaluation order (side effects preserved)
SideEffectOrder ==
    /\ TLCSet(1, 0)
    /\ IsFiniteSet({TLCSet(1, TLCGet(1) * 10 + 1), TLCSet(1, TLCGet(1) * 10 + 2)})
    /\ TLCGet(1) = 12

\* Negative soundness controls (must still fail)
ErrCardInf == Cardinality({[i \in Int |-> 1], [i \in Int |-> 2]})
ErrStrInf == ToString({[i \in Int |-> 1], [i \in Int |-> 2]})
ErrEqHet == {1, "a"} = {1, "a"}
ErrCardHuge == Cardinality({1..2147483647, 0..2147483647})
ErrDivZero == IsFiniteSet({1, 1 \div 0})
ErrNonSet == IsFiniteSet(1)
ErrIntvInf == IsFiniteSet((1..2) \cup InfPair)

VARIABLE b
Init == b = IsFiniteSet({[i \in Int |-> 1], [i \in Int |-> 2]})
Next == b' = IsFiniteSet({[i \in Int |-> IF b THEN 1 ELSE 2], [i \in Int |-> 3]})
Inv == b /\ IsFiniteSet({[i \in Int |-> 1], [i \in Int |-> 2]})
"#;
    let cfg = "CONSTANTS m1 = m1 m2 = m2\nINIT Init\nNEXT Next\nINVARIANT Inv\n";
    let (_dir, path) = write_spec("LazySetEnumEval", body);
    let mut prog = Program::load(&path, &[]).unwrap_or_else(|e| panic!("{e:?}"));
    let def = |p: &mut Program, name: &str| match p.lookup_root(name) {
        Some(RootSymbol::Def(d)) => d,
        _ => panic!("missing {name}"),
    };
    let side_effect = def(&mut prog, "SideEffectOrder");
    let err_defs: Vec<(&str, _, &str)> = [
        ("ErrCardInf", "FiniteSets.Cardinality"),
        ("ErrStrInf", "TLC.ToString"),
        ("ErrEqHet", "compare"),
        ("ErrCardHuge", "32bits"),
        ("ErrDivZero", "\\div is 0"),
        ("ErrNonSet", "FiniteSets.IsFiniteSet"),
        ("ErrIntvInf", "integer interval"),
    ]
    .into_iter()
    .map(|(n, needle)| (n, def(&mut prog, n), needle))
    .collect();

    let cfg = tlx_front::cfg::parse_cfg(cfg).unwrap();
    let ip = Interp::new(prog, cfg).unwrap_or_else(|e| panic!("{e}"));
    let model = InterpModel::new(ip.clone()).unwrap_or_else(|e| panic!("{e}"));
    model.check_assumes().unwrap_or_else(|e| panic!("ASSUME failed: {e}"));

    let report = explore(&model, &Options { workers: 1, check_deadlock: false, ..Default::default() });
    assert_eq!(report.outcome, Outcome::Ok);
    assert_eq!((report.stats.distinct, report.stats.generated), (1, 2));

    let eval_def = |d| {
        let e = tlx_sema::hir::Expr::new(ExprKind::Apply { op: OpRef::Def(d), args: vec![] }, Default::default());
        ip.eval(&e, &Env::default(), &Ctx::NONE)
    };
    assert_eq!(eval_def(side_effect).unwrap(), tlx_value::Value::TRUE);

    for (name, d, needle) in err_defs {
        let msg = eval_def(d).expect_err(&format!("{name} must fail")).to_string();
        assert!(msg.to_lowercase().contains(&needle.to_lowercase()), "{name}: unexpected error: {msg}");
    }
}

#[test]
fn set_one_fast_path_agrees_with_paranoid_oracle_on_lazy_singletons() {
    use std::sync::Arc;

    let body = r#"EXTENDS Integers, FiniteSets
CONSTANT m1
VARIABLE x

OkSingletonUnion == IsFiniteSet({m1} \cup {[i \in Int |-> x]})
OkEmptyIntvUnion == IsFiniteSet((2..1) \cup {[i \in Int |-> x]})

ErrSelfEqModel == LET S == {m1} \cup {[i \in Int |-> x]} IN S = S
ErrSelfEqEmpty == LET S == (2..1) \cup {[i \in Int |-> x]} IN S = S
ErrHugeNotInEmpty == (1..2147483647) \notin ((2..1) \cup {0..2147483647})
ErrHugeNotInModel == (1..2147483647) \notin ({m1} \cup {0..2147483647})
ErrHugeDiff == IsFiniteSet({1..2147483647} \ {0..2147483647})
"#;
    let (_dir, path) = write_spec("SetOneParity", body);
    let state = [tlx_value::Value::Int(1)];
    let cx = Ctx::state(&state, 0);

    for paranoid in [false, true] {
        let mut prog = Program::load(&path, &[]).unwrap_or_else(|e| panic!("{e:?}"));
        let def = |p: &mut Program, name: &str| match p.lookup_root(name) {
            Some(RootSymbol::Def(d)) => d,
            _ => panic!("missing {name}"),
        };
        let oks = [("OkSingletonUnion", def(&mut prog, "OkSingletonUnion")), ("OkEmptyIntvUnion", def(&mut prog, "OkEmptyIntvUnion"))];
        let errs = [
            ("ErrSelfEqModel", def(&mut prog, "ErrSelfEqModel"), "overridden value int"),
            ("ErrSelfEqEmpty", def(&mut prog, "ErrSelfEqEmpty"), "overridden value int"),
            ("ErrHugeNotInEmpty", def(&mut prog, "ErrHugeNotInEmpty"), "32bits"),
            ("ErrHugeNotInModel", def(&mut prog, "ErrHugeNotInModel"), "32bits"),
            ("ErrHugeDiff", def(&mut prog, "ErrHugeDiff"), "32bits"),
        ];
        let cfg = tlx_front::cfg::parse_cfg("CONSTANT m1 = m1\n").unwrap();
        let mut ip = Interp::new(prog, cfg).unwrap_or_else(|e| panic!("{e}"));
        Arc::get_mut(&mut ip).expect("unique Interp").set_paranoid(paranoid);

        let eval_def = |d: tlx_sema::hir::DefId| {
            let tlx_sema::hir::DefKind::Op(body) = &ip.prog.defs[d.idx()].kind else { panic!("Op") };
            ip.eval(body, &Env::default(), &cx)
        };
        for (name, d) in oks {
            assert_eq!(eval_def(d).unwrap(), tlx_value::Value::TRUE, "{name} (paranoid={paranoid})");
        }
        for (name, d, needle) in errs {
            let msg = eval_def(d).expect_err(&format!("{name} (paranoid={paranoid}) must fail")).to_string();
            assert!(msg.to_lowercase().contains(needle), "{name} (paranoid={paranoid}): unexpected error: {msg}");
        }
    }
}
