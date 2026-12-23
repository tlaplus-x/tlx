use tlx_front::cfg::parse_cfg;
use tlx_sema::{
    hir::{BoundVars, ExceptKey, Expr, ExprKind},
    optimize::SymNormalizer,
    visit,
};

use super::{load_single, root_call, symmetry_certificate};

fn any_node(e: &Expr, pred: &mut impl FnMut(&Expr) -> bool) -> bool {
    if pred(e) {
        return true;
    }
    let mut found = false;
    visit::children(e, &mut |c| found |= any_node(c, pred));
    found
}

#[test]
fn case_without_other_preserves_missing_arm_error_node() {
    let spec = r#"---- MODULE CaseNoOther ----
VARIABLE x
Init == x = 0
Next == x' = CASE x = 0 -> 1 [] x = 1 -> 0
====
"#;
    let p = load_single("CaseNoOther", spec);
    let next_raw = root_call(&p, "Next");
    let norm = SymNormalizer::new(&p).normalize(&next_raw).unwrap();
    assert!(
        any_node(&norm, &mut |e| matches!(&*e.kind, ExprKind::Case { other: None, .. })),
        "CASE without OTHER must not be rewritten into IF (would drop no-arm-matched error)"
    );
}

#[test]
fn tuple_destructuring_desugars_only_when_arity_is_provable() {
    let spec = r#"---- MODULE TupleDestruct ----
EXTENDS Naturals
CONSTANT Proc
VARIABLE pc, mixed
Init == /\ pc = [p \in Proc |-> 0]
        /\ mixed = {<<1, 2, 3>>}
StepTimes == \E <<p, v>> \in Proc \X {0, 1} : pc' = [pc EXCEPT ![p] = v] /\ UNCHANGED mixed
FilterTimes == {<<p, v>> \in Proc \X {0, 1} : v = 1}
UnsafeTuple == \E <<a, b>> \in mixed : a = b /\ UNCHANGED <<pc, mixed>>
Next == StepTimes
Inv == \A <<p, q>> \in Proc \X Proc : pc[p] \in {0, 1} /\ pc[q] \in {0, 1}
====
"#;
    let p = load_single("TupleDestruct", spec);
    let cfg = parse_cfg("CONSTANT Proc = {p1, p2, p3}\nINIT Init\nNEXT Next\nINVARIANT Inv\n").unwrap();
    let step_raw = root_call(&p, "StepTimes");
    let filt_raw = root_call(&p, "FilterTimes");
    let unsafe_raw = root_call(&p, "UnsafeTuple");
    let init_raw = root_call(&p, "Init");
    let next_raw = root_call(&p, "Next");
    let inv_raw = root_call(&p, "Inv");

    let step_norm = SymNormalizer::new(&p).normalize(&step_raw).unwrap();
    assert!(!any_node(&step_norm, &mut |e| matches!(
        &*e.kind,
        ExprKind::Quant { bounds, .. } if bounds.iter().any(|b| matches!(b.vars, BoundVars::Tuple(_)))
    )));

    let filt_norm = SymNormalizer::new(&p).normalize(&filt_raw).unwrap();
    assert!(!any_node(&filt_norm, &mut |e| matches!(
        &*e.kind,
        ExprKind::SetFilter { bound, .. } if matches!(bound.vars, BoundVars::Tuple(_))
    )));

    let unsafe_norm = SymNormalizer::new(&p).normalize(&unsafe_raw).unwrap();
    assert!(any_node(&unsafe_norm, &mut |e| matches!(
        &*e.kind,
        ExprKind::Quant { bounds, .. } if bounds.iter().any(|b| matches!(b.vars, BoundVars::Tuple(_)))
    )));

    let cert = symmetry_certificate(&p, &cfg, &init_raw, &next_raw, &[inv_raw], &[vec!["p1".into(), "p2".into(), "p3".into()]]);
    assert!(cert.is_some(), "tuple destructuring over Proc \\X {{0, 1}} should certify");
}

#[test]
fn multi_arg_except_nested_flattening_and_aliasing_refusal() {
    let spec = r#"---- MODULE ExceptNorm ----
EXTENDS Naturals
CONSTANT P
VARIABLE m, g, aux
Init == /\ m = [p \in P |-> [x |-> 0, f |-> [q \in P |-> 0]]]
        /\ g = [p \in P, q \in P |-> 0]
        /\ aux = [p \in P |-> 0]
Nested == \E i, j \in P :
            /\ m' = [m EXCEPT ![i] = [@ EXCEPT !.f = [@ EXCEPT ![j] = 1]]]
            /\ g' = [g EXCEPT ![i, j] = g[i, j] + 1]
            /\ aux' = [aux EXCEPT ![i] = 1, ![j] = [aux EXCEPT ![i] = @ + 1][i]]
Aliasing == \E i, j \in P : aux' = [aux EXCEPT ![i] = 1, ![j] = @ + 1] /\ UNCHANGED <<m, g>>
FallibleInner == \E i \in P : m' = [m EXCEPT ![i] = [@ EXCEPT ![1 \div 0] = 2]] /\ UNCHANGED <<g, aux>>
====
"#;
    let p = load_single("ExceptNorm", spec);
    let nested_raw = root_call(&p, "Nested");
    let alias_raw = root_call(&p, "Aliasing");
    let fallible_raw = root_call(&p, "FallibleInner");

    let nested = SymNormalizer::new(&p).normalize(&nested_raw).expect("nested + multi-arg EXCEPT");
    assert!(!any_node(&nested, &mut |e| match &*e.kind {
        ExprKind::FnApp { args, .. } => args.len() > 1,
        ExprKind::Except { updates, .. } =>
            updates.iter().any(|(path, _)| path.iter().any(|k| matches!(k, ExceptKey::Index(args) if args.len() > 1))),
        _ => false,
    }));
    assert!(any_node(&nested, &mut |e| matches!(
        &*e.kind,
        ExprKind::Except { updates, .. } if updates.iter().any(|(path, _)| path.len() == 3)
    )));

    assert!(SymNormalizer::new(&p).normalize(&alias_raw).is_none());

    let fallible = SymNormalizer::new(&p).normalize(&fallible_raw).unwrap();
    assert!(!any_node(&fallible, &mut |e| matches!(
        &*e.kind,
        ExprKind::Except { updates, .. } if updates.iter().any(|(path, _)| path.len() >= 2)
    )));
}

#[test]
fn domain_of_fixed_map_certifies() {
    let spec = r#"---- MODULE DomainFixedMap ----
EXTENDS Naturals
CONSTANT Proc
VARIABLE pc
Init == pc = [p \in Proc |-> 0]
Step(p) == pc[p] < 2 /\ pc' = [pc EXCEPT ![p] = @ + 1]
Reset == (\A p \in DOMAIN pc : pc[p] = 2) /\ pc' = [p \in DOMAIN pc |-> 0]
Next == (\E p \in DOMAIN pc : Step(p)) \/ Reset
Inv == \A p \in DOMAIN pc : pc[p] \in 0..2
====
"#;
    let p = load_single("DomainFixedMap", spec);
    let cfg = parse_cfg("CONSTANT Proc = {p1, p2, p3}\nINIT Init\nNEXT Next\nINVARIANT Inv\n").unwrap();
    let (init, next, inv) = (root_call(&p, "Init"), root_call(&p, "Next"), root_call(&p, "Inv"));
    let cert = symmetry_certificate(&p, &cfg, &init, &next, &[inv], &[vec!["p1".into(), "p2".into(), "p3".into()]]);
    assert!(cert.is_some(), "DOMAIN pc over fixed map should certify via EquivSymCertificate");
}

#[test]
fn multi_bound_fn_construct_preserves_tuple_binder_grouping() {
    let spec = r#"---- MODULE FnTupleGroup ----
EXTENDS Naturals
A == {1, 2}
B == {3, 4}
C == {5, 6}
Multi == [<<x, y>> \in A \X B, z \in C |-> x + y + z]
Single == [<<x, y>> \in A \X B |-> x + y]
====
"#;
    let p = load_single("FnTupleGroup", spec);
    let multi_raw = root_call(&p, "Multi");
    let multi_norm = SymNormalizer::new(&p).normalize(&multi_raw).expect("normalize Multi");
    let ExprKind::FnConstruct { bounds, .. } = &*multi_norm.kind else {
        panic!("expected FnConstruct, got {multi_norm:?}");
    };
    assert_eq!(bounds.len(), 2, "multi-bound FnConstruct must preserve 2 outer argument slots, got {bounds:?}");
    assert!(matches!(&bounds[0].vars, BoundVars::Many(ids) if ids.len() == 1));
    assert!(matches!(&*bounds[0].set.kind, ExprKind::Builtin { op: tlx_sema::builtins::Builtin::Times, args } if args.len() == 2));
    assert!(matches!(&bounds[1].vars, BoundVars::Many(ids) if ids.len() == 1));

    let single_raw = root_call(&p, "Single");
    let single_norm = SymNormalizer::new(&p).normalize(&single_raw).expect("normalize Single");
    let ExprKind::FnConstruct { bounds: single_bounds, .. } = &*single_norm.kind else {
        panic!("expected FnConstruct, got {single_norm:?}");
    };
    assert_eq!(single_bounds.len(), 2, "sole tuple binder over A \\X B splits cleanly into two bounds");
}

#[test]
fn except_at_preserves_lexical_scope_across_lambda_and_let() {
    let spec = r#"---- MODULE LexicalAt ----
EXTENDS Naturals, Sequences
Put(F(_)) == [<<1>> EXCEPT ![1] = F(0)]
LamOuter == [<<0>> EXCEPT ![1] = Put(LAMBDA u : @)]
LetOuter == [<<0>> EXCEPT ![1] = LET x == @ IN [<<1>> EXCEPT ![1] = x]]
AliasedOuter == [<<0>> EXCEPT ![1] = 9, ![1] = Put(LAMBDA u : @)]
====
"#;
    let p = load_single("LexicalAt", spec);

    for name in ["LamOuter", "LetOuter"] {
        let raw = root_call(&p, name);
        let norm = SymNormalizer::new(&p).normalize(&raw).unwrap_or_else(|| panic!("{name} should normalize"));
        let dbg = format!("{norm:?}");
        assert!(
            dbg.contains("Num(0)") && dbg.contains("FnApp") && !dbg.contains("At"),
            "{name} must bind @ to outer <<0>>[1] rather than inner <<1>>[1], got {dbg}"
        );
        let ExprKind::Except { updates, .. } = &*norm.kind else { panic!("expected outer Except, got {norm:?}") };
        let ExprKind::Except { updates: inner_updates, .. } = &*updates[0].1.kind else {
            panic!("expected inner Except, got {:?}", updates[0].1)
        };
        let ExprKind::FnApp { func, .. } = &*inner_updates[0].1.kind else {
            panic!("expected FnApp for outer @, got {:?}", inner_updates[0].1)
        };
        let ExprKind::Tuple(elems) = &*func.kind else { panic!("expected <<0>> tuple, got {func:?}") };
        assert!(matches!(&*elems[0].kind, ExprKind::Num(0)), "{name} captured wrong @ base: {elems:?}");
    }

    let aliased_raw = root_call(&p, "AliasedOuter");
    assert!(
        SymNormalizer::new(&p).normalize(&aliased_raw).is_none(),
        "reading outer @ inside a lambda after an aliasing update must fail closed"
    );
}
