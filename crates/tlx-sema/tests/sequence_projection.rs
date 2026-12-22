use tlx_front::cfg::parse_cfg;
use tlx_sema::{
    hir::{Expr, ExprKind, OpRef, RootSymbol},
    optimize::{sequence_length_projection, FieldProjection, ProofCertKind},
    Program,
};

fn project(spec: &str) -> Option<FieldProjection> {
    let dir = tlx_testkit::TempDir::new("length-sema");
    let path = dir.write("Length.tla", spec);
    let mut p = Program::load(&path, &[]).unwrap();
    p.resolve_all_root();
    let roots = ["Init", "Next", "TypeOK"].map(|name| {
        let Some(RootSymbol::Def(id)) = p.lookup_root(name) else { panic!("missing {name}") };
        Expr::new(ExprKind::Apply { op: OpRef::Def(id), args: vec![] }, p.defs[id.idx()].span)
    });
    sequence_length_projection(&p, &parse_cfg("INIT Init\nNEXT Next\nINVARIANT TypeOK\n").unwrap(), &roots[0], &roots[1], &roots[2..])
}

#[test]
fn multiple_lengths_and_dependent_transfers_have_a_connected_certificate() {
    let proj = project(include_str!("../../../proofs/length/Length.tla")).unwrap();
    assert_eq!(proj.certificate.kind, ProofCertKind::SequenceLength);
    let proof = &proj.certificate;
    assert!(proof.contains("abbrev Key := Fin 2"));
    assert!(proof.contains("Transfer.append"));
    assert!(proof.contains("Transfer.reset"));
    assert!(proof.contains("Length holes"));
    assert!(proof.contains("theorem counterexample_lifts"));
}

#[test]
fn content_and_next_state_length_inputs_remain_uncertified() {
    let spec = include_str!("../../../proofs/length/Length.tla");
    for spec in [
        spec.replace("seen' = Len(log)", "seen' = (Len(log))'"),
        spec.replace("seen' = Len(log)", "seen' = Len(log')"),
        spec.replace("seen' = Len(log)", "seen' = IF Len(log) = 0 THEN 0 ELSE Head(log)"),
        spec.replace("seen' = Len(log)", "seen' = IF Len(log) = 0 THEN 0 ELSE Len(Tail(log))"),
    ] {
        // The unaffected `audit` sequence still certifies on its own with a
        // connected `LengthCertificate`, while the uncertifiable `log` is
        // excluded from both the VIEW and the certificate.
        let proj = project(&spec).expect("unaffected certifiable sequence variable must still project");
        assert_eq!(proj.fields, ["audit.contents"]);
        assert_eq!(proj.certificate.kind, ProofCertKind::SequenceLength);
        assert!(proj.certificate.contains("namespace TlxOptimization.GeneratedLength"));
        assert!(proj.certificate.contains("abbrev Key := Fin 1"));
        assert!(!proj.certificate.contains("abbrev Key := Fin 2"));
    }

    // When every sequence variable is uncertifiable, projection returns None.
    let all_uncertifiable = spec.replace("seen' = Len(log)", "seen' = IF Len(log) = 0 THEN Len(Tail(audit)) ELSE Head(log)");
    assert!(project(&all_uncertifiable).is_none());
    let both_primed = spec.replace("seen' = Len(log)", "seen' = Len(log') + Len(audit')");
    assert!(project(&both_primed).is_none());
}
