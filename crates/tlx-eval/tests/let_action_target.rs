//! Regression tests for `LET`-wrapped assignment targets in `Init` and `Next`,
//! plus `subsetfilter` and `exists_subset` recognition of `LET`-wrapped
//! variable/local references.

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
