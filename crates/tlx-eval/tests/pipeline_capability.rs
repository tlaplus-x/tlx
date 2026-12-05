//! Eligibility tests for `InterpModel::can_pipeline_successors`.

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
