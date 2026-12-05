//! Nondeterministic and side-effecting builtins (RandomElement,
//! RandomSubset, ...) must not be folded into constants at compile time:
//! they are evaluated every time the action runs.

use std::sync::Arc;

use tlx_compile::ir::{ExprKind, Stmt};
use tlx_compile::lower::Lowerer;
use tlx_compile::types::Typing;
use tlx_layout::{Layout, Shape};

const SPEC: &str = r#"---- MODULE Volatile ----
EXTENDS Naturals, FiniteSets, TLC, Randomization
VARIABLE x
Pick(S) == RandomElement(S)
Sub == RandomSubset(3, 1..10)
Init == x = 0
A1 == x' = RandomElement(1..1000)
A2 == x' = Pick(1..1000)
A3 == x' = Cardinality(RandomSubset(3, 1..10))
A4 == x' = Cardinality(RandomSetOfSubsets(2, 2, 1..5))
A5 == x' = LET s == RandomSubset(2, 1..10) IN Cardinality(s)
Next == A1 \/ A2 \/ A3 \/ A4 \/ A5
====
"#;

/// The values assigned in `s`.
fn assigned(s: &Stmt, out: &mut Vec<ExprKind>) {
    if let Stmt::Assign { value, .. } = s {
        out.push((*value.kind).clone());
    }
    s.for_each_sub_stmt(&mut |b| assigned(b, out));
}

#[test]
fn random_builtins_are_not_constants() {
    let model = tlx_testkit::spec::load(SPEC, "INIT Init\nNEXT Next\n");
    let mut lw = Lowerer::with_typing(&model.ip, Typing::new(Arc::new(Layout::new(vec![Shape::Int { lo: 0, hi: 1000 }]))));
    let mut n = 0;
    for a in model.actions() {
        let f = lw.lower_action(a).unwrap_or_else(|e| panic!("lower {}: {}", a.name, e.0));
        let mut vals = Vec::new();
        assigned(&f.body, &mut vals);
        for v in vals {
            n += 1;
            assert!(!matches!(v, ExprKind::Const(_)), "action {}: a random value was folded into a constant", a.name);
        }
    }
    assert_eq!(n, 5);
}

#[test]
fn enc_model_forwards_can_pipeline_successors() {
    use tlx_compile::enc::EncModel;
    use tlx_compile::settings::Settings;
    use tlx_runtime::Model;

    let pure_base = Arc::new(tlx_testkit::spec::load(
        "---- MODULE PureEnc ----\nEXTENDS Naturals\nVARIABLE x\nInit == x = 0\nNext == x' \\in 0..10\n====\n",
        "INIT Init\nNEXT Next\n",
    ));
    let layout = Arc::new(Layout::new(vec![Shape::Int { lo: 0, hi: 10 }]));
    let settings = Settings::from_lookup(|_| None).unwrap();
    let pure_enc = EncModel::new(pure_base, layout, Vec::new(), &settings);
    assert!(pure_enc.can_pipeline_successors());

    let volatile_base = Arc::new(tlx_testkit::spec::load(SPEC, "INIT Init\nNEXT Next\n"));
    let vol_layout = Arc::new(Layout::new(vec![Shape::Int { lo: 0, hi: 1000 }]));
    let volatile_enc = EncModel::new(volatile_base, vol_layout, Vec::new(), &settings);
    assert!(!volatile_enc.can_pipeline_successors());
}

#[test]
fn enc_model_view_error_after_violation_preserves_exact_generated_count() {
    use tlx_compile::enc::EncModel;
    use tlx_compile::settings::Settings;
    use tlx_runtime::{explore, Model, Options, Outcome};

    let tla = "---- MODULE QueueView ----\n\
               EXTENDS Naturals, Sequences\n\
               VARIABLE queue\n\
               Init == queue = <<0>>\n\
               Next == \\E x \\in {1, 2} : queue' = IF x = 1 THEN <<1>> ELSE <<>>\n\
               Inv == queue # <<1>>\n\
               OkInv == TRUE\n\
               V == Head(queue)\n\
               ====\n";
    let settings = Settings::from_lookup(|_| None).unwrap();
    let seq_shape = Shape::Seq { elem: Box::new(Shape::Int { lo: 0, hi: 2 }), max_len: 2 };
    let layout = Arc::new(Layout::new(vec![seq_shape]));

    let base_viol = Arc::new(tlx_testkit::spec::load(tla, "INIT Init\nNEXT Next\nINVARIANT Inv\nVIEW V\n"));
    let enc_viol = EncModel::new(base_viol, layout.clone(), Vec::new(), &settings);
    assert!(enc_viol.can_pipeline_successors());
    let r_viol = explore(&enc_viol, &Options { workers: 1, check_deadlock: false, ..Default::default() });
    assert_eq!(r_viol.outcome, Outcome::InvariantViolated("Inv".into()));
    assert_eq!(r_viol.stats.distinct, 2);
    assert_eq!(r_viol.stats.generated, 2);

    let base_err = Arc::new(tlx_testkit::spec::load(tla, "INIT Init\nNEXT Next\nINVARIANT OkInv\nVIEW V\n"));
    let enc_err = EncModel::new(base_err, layout, Vec::new(), &settings);
    assert!(enc_err.can_pipeline_successors());
    let r_err = explore(&enc_err, &Options { workers: 1, check_deadlock: false, ..Default::default() });
    assert!(matches!(r_err.outcome, Outcome::Error(_)), "expected VIEW error, got {:?}", r_err.outcome);
    assert_eq!(r_err.stats.distinct, 2);
    assert_eq!(r_err.stats.generated, 3);
}
