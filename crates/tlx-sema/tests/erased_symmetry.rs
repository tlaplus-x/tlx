use std::collections::BTreeSet;
use std::sync::Arc;
use tlx_front::cfg::parse_cfg;
use tlx_sema::{
    hir::{Expr, ExprKind, OpRef, RootSymbol, VarId},
    optimize::{
        phase_projection_with_spec_avoiding, symmetry_projection_certificate, symmetry_projection_certificate_with_typed_groups,
        threshold_counter_projection_with_spec, CheckSpec, SymGroup,
    },
    Program,
};
fn certificate(source: &str, kept: &[u32]) -> Option<String> {
    let dir = tlx_testkit::TempDir::new("erased-symmetry");
    let path = dir.write("Erased.tla", source);
    let mut p = Program::load(&path, &[]).unwrap();
    p.resolve_all_root();
    let roots = ["Init", "Next", "Inv"].map(|name| {
        let Some(RootSymbol::Def(id)) = p.lookup_root(name) else { panic!("missing {name}") };
        Expr::new(ExprKind::Apply { op: OpRef::Def(id), args: vec![] }, p.defs[id.idx()].span)
    });
    let view = Expr::new(
        ExprKind::Tuple(kept.iter().map(|i| Expr::new(ExprKind::Var(VarId(*i)), p.vars[*i as usize].span)).collect()),
        roots[0].span,
    );
    symmetry_projection_certificate(
        &p,
        &parse_cfg(include_str!("../../../proofs/symmetry/Erased.cfg")).unwrap(),
        &roots[0],
        &roots[1],
        &roots[2..],
        &[vec!["p1".into(), "p2".into(), "p3".into()]],
        &view,
    )
}
#[test]
fn erasure_and_symmetry_share_actual_map_and_hidden_transfers() {
    let proof = certificate(include_str!("../../../proofs/symmetry/Erased.tla"), &[2]).unwrap();
    for text in [
        "GeneratedErasedEquivSymmetry",
        "ErasedEquivRule.Model",
        "def hiddenUpdate",
        "sem.hiddenUpdate",
        "h ⟨0,",
        "h ⟨1,",
        "theorem erasure_certificate",
        "theorem orbit_key_equivalent",
    ] {
        assert!(proof.contains(text), "missing {text}");
    }
}
#[test]
fn observed_or_partial_hidden_values_and_wrong_views_refuse() {
    let source = include_str!("../../../proofs/symmetry/Erased.tla");
    for source in [
        source.replace("pc[p].n <= Limit", "pc[p].n <= Limit /\\ snapshot = FALSE"),
        source.replace("pc[p].n < Limit", "pc[p].n < Limit /\\ snapshot = FALSE"),
        source.replace("previous' = snapshot", "previous' = snapshot + 1"),
        source.replace("![p].done = TRUE", "![p].done = snapshot"),
    ] {
        assert!(certificate(&source, &[2]).is_none(), "accepted {source}");
    }
    assert!(certificate(source, &[2, 2]).is_none());
    assert!(certificate(source, &[2, 1]).is_none());
    assert!(certificate(source, &[0, 1, 2]).is_none());
}

fn multi_key_certificate(source: &str, kept: &[u32], groups: &[Vec<String>]) -> Option<String> {
    let dir = tlx_testkit::TempDir::new("erased-equiv-symmetry");
    let path = dir.write("ErasedMultiKey.tla", source);
    let mut p = Program::load(&path, &[]).unwrap();
    p.resolve_all_root();
    let roots = ["Init", "Next", "Inv"].map(|name| {
        let Some(RootSymbol::Def(id)) = p.lookup_root(name) else { panic!("missing {name}") };
        Expr::new(ExprKind::Apply { op: OpRef::Def(id), args: vec![] }, p.defs[id.idx()].span)
    });
    let view = Expr::new(
        ExprKind::Tuple(kept.iter().map(|i| Expr::new(ExprKind::Var(VarId(*i)), p.vars[*i as usize].span)).collect()),
        roots[0].span,
    );
    symmetry_projection_certificate(
        &p,
        &parse_cfg(include_str!("../../../proofs/symmetry/ErasedMultiKey.cfg")).unwrap(),
        &roots[0],
        &roots[1],
        &roots[2..],
        groups,
        &view,
    )
}

#[test]
fn erased_equiv_symmetry_emits_connected_composition_certificate() {
    let source = include_str!("../../../proofs/symmetry/ErasedMultiKey.tla");
    let groups = [vec!["n1".into(), "n2".into(), "n3".into()]];
    // Variables: msgs(0), log(1), audit(2), lastAction(3), stats(4); kept = <<msgs, log>>.
    let proof = multi_key_certificate(source, &[0, 1], &groups).expect("expected GeneratedErasedEquivSymmetry");
    for text in [
        "namespace TlxOptimization.GeneratedErasedEquivSymmetry",
        "ErasedEquivRule.Model",
        "def hiddenUpdate",
        "sem.hiddenUpdate",
        "theorem erasure_certificate",
        "theorem orbit_key_equivalent",
        "theorem counterexample_lifts",
        "theorem deadlock_preserved",
    ] {
        assert!(proof.contains(text), "missing {text}");
    }
    assert!(!proof.contains("sorry"));
}

#[test]
fn erased_equiv_symmetry_refuses_observed_partial_overflow_primed_and_wrong_views() {
    let source = include_str!("../../../proofs/symmetry/ErasedMultiKey.tla");
    let groups = [vec!["n1".into(), "n2".into(), "n3".into()]];
    for mutated in [
        // Observed hidden variable in invariant.
        source.replace("Len(log) <= 2", "Len(log) <= 2 /\\ lastAction.kind # \"bad\""),
        // Observed hidden variable in guard.
        source.replacen("Cardinality(msgs) < 2", "Cardinality(msgs) < 2 /\\ stats[p] = FALSE", 1),
        // Partial hidden update (Head of empty sequence).
        source.replace("lastAction' = [kind |-> \"drop\", actor |-> \"none\"]", "lastAction' = Head(<<>>)"),
        // Overflowing hidden update.
        source.replace("lastAction' = [kind |-> \"drop\", actor |-> \"none\"]", "lastAction' = [kind |-> 2147483647 + 1]"),
        // Primed read in hidden RHS.
        source.replace("lastAction' = [kind |-> \"drop\", actor |-> \"none\"]", "lastAction' = [kind |-> \"drop\", actor |-> log']"),
        // Duplicate binding of hidden variable.
        source.replace("UNCHANGED <<msgs, audit, stats>>", "UNCHANGED <<msgs, audit, stats>> /\\ audit' = {}"),
    ] {
        assert!(multi_key_certificate(&mutated, &[0, 1], &groups).is_none(), "unexpectedly accepted:\n{mutated}");
    }
    // Wrong views: duplicate retained var, all vars kept, missing retained var.
    assert!(multi_key_certificate(source, &[0, 0], &groups).is_none());
    assert!(multi_key_certificate(source, &[0, 1, 2, 3, 4], &groups).is_none());
    assert!(multi_key_certificate(source, &[0], &groups).is_none());
    // A retained tuple in another variable order is the same view re-encoded,
    // so the projection slots follow that order and the certificate stands.
    assert!(multi_key_certificate(source, &[1, 0], &groups).is_some());
    // Unused second group must refuse.
    let extra_group = [vec!["n1".into(), "n2".into(), "n3".into()], vec!["x1".into(), "x2".into()]];
    assert!(multi_key_certificate(source, &[0, 1], &extra_group).is_none());
}

#[test]
fn opaque_string_scalarsets_certify_all_composed_projection_families_and_refuse_collisions() {
    // 1. ErasedEquivCertificate on Str scalarset (Erased.tla).
    {
        let dir = tlx_testkit::TempDir::new("erased-keyed-str");
        let path = dir.write("Erased.tla", include_str!("../../../proofs/symmetry/Erased.tla"));
        let mut p = Program::load(&path, &[]).unwrap();
        p.resolve_all_root();
        let roots = ["Init", "Next", "Inv"].map(|name| {
            let Some(RootSymbol::Def(id)) = p.lookup_root(name) else { panic!("missing {name}") };
            Expr::new(ExprKind::Apply { op: OpRef::Def(id), args: vec![] }, p.defs[id.idx()].span)
        });
        let view = Expr::new(ExprKind::Tuple(vec![Expr::new(ExprKind::Var(VarId(2)), p.vars[2].span)]), roots[0].span);
        let cfg = parse_cfg("CONSTANTS Proc = {\"p1\", \"p2\", \"p3\"}\n  Limit = 2\nINIT Init\nNEXT Next\nINVARIANT Inv\n").unwrap();
        let groups = [SymGroup::str(vec!["p1".into(), "p2".into(), "p3".into()])];
        let proof = symmetry_projection_certificate_with_typed_groups(
            &p,
            &cfg,
            &roots[0],
            &roots[1],
            CheckSpec::invariants_only(&roots[2..]),
            &groups,
            &view,
        )
        .expect("Erased.tla with Str scalarset should certify");
        assert!(proof.contains("namespace TlxOptimization.GeneratedErasedEquivSymmetry"));
        assert!(proof.contains("theorem erasure_certificate"));
    }

    // 2. ErasedEquivCertificate on Str scalarset.
    {
        let dir = tlx_testkit::TempDir::new("erased-equiv-str");
        let path = dir.write("ErasedMultiKey.tla", include_str!("../../../proofs/symmetry/ErasedMultiKey.tla"));
        let mut p = Program::load(&path, &[]).unwrap();
        p.resolve_all_root();
        let roots = ["Init", "Next", "Inv"].map(|name| {
            let Some(RootSymbol::Def(id)) = p.lookup_root(name) else { panic!("missing {name}") };
            Expr::new(ExprKind::Apply { op: OpRef::Def(id), args: vec![] }, p.defs[id.idx()].span)
        });
        let view = Expr::new(
            ExprKind::Tuple(vec![Expr::new(ExprKind::Var(VarId(0)), p.vars[0].span), Expr::new(ExprKind::Var(VarId(1)), p.vars[1].span)]),
            roots[0].span,
        );
        let cfg = parse_cfg("CONSTANT Node = {\"n1\", \"n2\", \"n3\"}\nINIT Init\nNEXT Next\nINVARIANT Inv\n").unwrap();
        let groups = [SymGroup::str(vec!["n1".into(), "n2".into(), "n3".into()])];
        let proof = symmetry_projection_certificate_with_typed_groups(
            &p,
            &cfg,
            &roots[0],
            &roots[1],
            CheckSpec::invariants_only(&roots[2..]),
            &groups,
            &view,
        )
        .expect("ErasedMultiKey.tla with Str scalarset should certify");
        assert!(proof.contains("namespace TlxOptimization.GeneratedErasedEquivSymmetry"));
        assert!(proof.contains("theorem erasure_certificate"));
    }

    // 3. FieldSymCertificate on Str scalarset, including a dead field whose domain IS the moved Str
    //    group (so sentinel avoidance must skip moved Str keys and fall back to FALSE).
    {
        let field_str_spec = r#"---- MODULE FieldSymStr ----
EXTENDS Naturals
CONSTANT Actors
VARIABLE r
Init == r = [a \in Actors |-> [mode |-> "idle", peer |-> a]]
Start == \E a, b \in Actors :
           /\ r[a].mode = "idle"
           /\ r' = [r EXCEPT ![a].mode = "busy", ![a].peer = b]
Finish == \E a \in Actors :
            /\ r[a].mode = "busy"
            /\ r[a].peer \in Actors
            /\ r' = [r EXCEPT ![a].mode = "idle"]
Next == Start \/ Finish
Inv == \A a \in Actors : r[a].mode \in {"idle", "busy"}
====
"#;
        let dir = tlx_testkit::TempDir::new("field-sym-str");
        let path = dir.write("FieldSymStr.tla", field_str_spec);
        let mut p = Program::load(&path, &[]).unwrap();
        p.resolve_all_root();
        let roots = ["Init", "Next", "Inv"].map(|name| {
            let Some(RootSymbol::Def(id)) = p.lookup_root(name) else { panic!("missing {name}") };
            Expr::new(ExprKind::Apply { op: OpRef::Def(id), args: vec![] }, p.defs[id.idx()].span)
        });
        let cfg = parse_cfg("CONSTANT Actors = {\"a1\", \"a2\", \"a3\"}\nINIT Init\nNEXT Next\nINVARIANT Inv\n").unwrap();
        let groups = [SymGroup::str(vec!["a1".into(), "a2".into(), "a3".into()])];
        let avoid: BTreeSet<Arc<str>> = ["a1", "a2", "a3"].into_iter().map(Arc::from).collect();
        let check = CheckSpec::invariants_only(&roots[2..]);

        // Avoiding moved Str keys produces an equivariant sentinel (FALSE) that FieldSym certifies!
        let proj = phase_projection_with_spec_avoiding(&p, &cfg, &roots[0], &roots[1], check, &avoid)
            .expect("phase projection with Str avoid_keys should succeed");
        let proof = symmetry_projection_certificate_with_typed_groups(&p, &cfg, &roots[0], &roots[1], check, &groups, &proj.view)
            .expect("FieldSymCertificate should certify Str scalarset with avoided dead-field sentinel");
        assert!(proof.contains("namespace TlxOptimization.GeneratedFieldSymmetry"));
        assert!(proof.contains("theorem field_certificate"));

        // Without avoiding moved Str keys, the dead-field sentinel picks `"a1"` (a moved Str key),
        // which FieldSymCertificate MUST refuse!
        let unvoided_proj = phase_projection_with_spec_avoiding(&p, &cfg, &roots[0], &roots[1], check, &BTreeSet::new())
            .expect("unavoided phase projection should succeed");
        assert!(
            symmetry_projection_certificate_with_typed_groups(&p, &cfg, &roots[0], &roots[1], check, &groups, &unvoided_proj.view)
                .is_none(),
            "non-equivariant moved-Str dead-field sentinel must refuse FieldSymCertificate"
        );

        // Record control field or data field colliding with a moved Str key (`a1`) MUST refuse!
        for (label, bad_spec) in
            [("FieldSymCtrlCollide", field_str_spec.replace("mode", "a1")), ("FieldSymDataCollide", field_str_spec.replace("peer", "a1"))]
        {
            let bdir = tlx_testkit::TempDir::new(label);
            let bpath = bdir.write("FieldSymStr.tla", &bad_spec);
            let mut bp = Program::load(&bpath, &[]).unwrap();
            bp.resolve_all_root();
            let broots = ["Init", "Next", "Inv"].map(|name| {
                let Some(RootSymbol::Def(id)) = bp.lookup_root(name) else { panic!("missing {name}") };
                Expr::new(ExprKind::Apply { op: OpRef::Def(id), args: vec![] }, bp.defs[id.idx()].span)
            });
            let bcheck = CheckSpec::invariants_only(&broots[2..]);
            if let Some(bproj) = phase_projection_with_spec_avoiding(&bp, &cfg, &broots[0], &broots[1], bcheck, &avoid) {
                assert!(
                    symmetry_projection_certificate_with_typed_groups(&bp, &cfg, &broots[0], &broots[1], bcheck, &groups, &bproj.view)
                        .is_none(),
                    "{label} must fail closed on colliding record field name"
                );
            }
        }
    }

    // 4. ThresholdSymCertificate on Str scalarset (including constrained).
    {
        let dir = tlx_testkit::TempDir::new("threshold-sym-str");
        let path = dir.write("ThresholdProtocol.tla", include_str!("../../../proofs/counter/ThresholdProtocol.tla"));
        let mut p = Program::load(&path, &[]).unwrap();
        p.resolve_all_root();
        let mut resolve = |name: &str| {
            let Some(RootSymbol::Def(id)) = p.lookup_root(name) else { panic!("missing {name}") };
            Expr::new(ExprKind::Apply { op: OpRef::Def(id), args: vec![] }, p.defs[id.idx()].span)
        };
        let init = resolve("Init");
        let next = resolve("Next");
        let invs = [resolve("TypeOK"), resolve("EscalatedImpliesRetries"), resolve("DegradedImpliesFailure")];
        let cons = [resolve("TypeOK")];
        let cfg = parse_cfg("CONSTANT Actor = {\"a1\", \"a2\", \"a3\"}\nINIT Init\nNEXT Next\nINVARIANTS TypeOK EscalatedImpliesRetries DegradedImpliesFailure\nCONSTRAINT TypeOK\n").unwrap();
        let groups = [SymGroup::str(vec!["a1".into(), "a2".into(), "a3".into()])];
        let check = CheckSpec { invariants: &invs, constraints: &cons, ..CheckSpec::default() };
        let proj = threshold_counter_projection_with_spec(&p, &cfg, &init, &next, check)
            .expect("threshold counter projection should succeed on Str Actor");
        let proof = symmetry_projection_certificate_with_typed_groups(&p, &cfg, &init, &next, check, &groups, &proj.view)
            .expect("ThresholdSymCertificate should certify Str scalarset");
        assert!(proof.contains("namespace TlxOptimization.GeneratedThresholdSymmetry"));
        assert!(proof.contains("theorem threshold_constrained_certificate"));
        assert!(proof.contains("theorem constrained_certificate"));
    }
}

#[test]
fn threshold_domain_handling_preserves_plain_vs_sym_distinction() {
    // Plain ThresholdCounterCertificate allows `DOMAIN c` on a fixed-domain map
    // counter as an independent fixed atom (`ALLOW_MAP_DOMAIN = true`), whereas
    // ThresholdSymCertificate fails closed on `DOMAIN c` (`ALLOW_MAP_DOMAIN = false`)
    // because `c` is a projected map counter, not a core variable in `LowerCtx`.
    let dom_eq_spec = r#"---- MODULE ThresholdDomainCore ----
EXTENDS Naturals
CONSTANT Actor
VARIABLE c, seen
Init == c = [a \in Actor |-> 0] /\ seen = {}
Next ==
  \/ \E a \in Actor : c' = [c EXCEPT ![a] = c[a] + 1] /\ seen' = seen
  \/ \E a \in Actor : c[a] >= 2 /\ seen' = DOMAIN c /\ UNCHANGED c
Inv == seen \subseteq DOMAIN c
====
"#;
    let dir = tlx_testkit::TempDir::new("threshold-domain-core");
    let path = dir.write("ThresholdDomainCore.tla", dom_eq_spec);
    let mut p = Program::load(&path, &[]).unwrap();
    p.resolve_all_root();
    let mut resolve = |name: &str| {
        let Some(RootSymbol::Def(id)) = p.lookup_root(name) else { panic!("missing {name}") };
        Expr::new(ExprKind::Apply { op: OpRef::Def(id), args: vec![] }, p.defs[id.idx()].span)
    };
    let init = resolve("Init");
    let next = resolve("Next");
    let invs = [resolve("Inv")];
    let cfg = parse_cfg("CONSTANT Actor = {a1, a2}\nINIT Init\nNEXT Next\nINVARIANT Inv\n").unwrap();
    let check = CheckSpec::invariants_only(&invs);
    let proj = threshold_counter_projection_with_spec(&p, &cfg, &init, &next, check)
        .expect("plain ThresholdCounterCertificate must accept DOMAIN map_counter in core assignment/inv");
    assert!(proj.certificate.contains("namespace TlxOptimization.GeneratedThresholdCounter"));
    let groups = [SymGroup::model(vec!["a1".into(), "a2".into()])];
    assert!(
        symmetry_projection_certificate_with_typed_groups(&p, &cfg, &init, &next, check, &groups, &proj.view).is_none(),
        "ThresholdSymCertificate must fail closed on DOMAIN map_counter in core expressions"
    );
}
