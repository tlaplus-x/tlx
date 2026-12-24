use super::{load_single, root_call};
use std::collections::BTreeSet;
use std::sync::Arc;
use tlx_front::cfg::parse_cfg;
use tlx_sema::{
    hir::Expr,
    optimize::{
        symmetry_projection_certificate_with_typed_groups, unobserved_projection_with_spec_avoiding, CheckSpec, FieldProjection, SymGroup,
    },
    Program,
};

fn load_roots(name: &str, tla: &str) -> (Program, Expr, Expr, Vec<Expr>) {
    let p = load_single(name, tla);
    let [init, next, inv] = ["Init", "Next", "Inv"].map(|sym| root_call(&p, sym));
    (p, init, next, vec![inv])
}

fn run_erasure(name: &str, tla: &str, cfg_src: &str, avoid: &BTreeSet<Arc<str>>) -> Option<FieldProjection> {
    let (p, init, next, invs) = load_roots(name, tla);
    let cfg = parse_cfg(cfg_src).expect("parse cfg");
    unobserved_projection_with_spec_avoiding(&p, &cfg, &init, &next, CheckSpec::invariants_only(&invs), avoid)
}

const DEFAULT_CFG: &str = "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";

#[test]
fn erases_fixed_schema_record_fields_across_forms_and_perturbations() {
    let base = r#"---- MODULE Perturb ----
EXTENDS Naturals, TLC
VARIABLES x, rec
Helper(r, k) == ("deadA" :> k) @@ r
Init == x = 0 /\ rec = [live |-> 0, deadA |-> 0, deadB |-> "init"]
Next ==
    \/ (x < 2 /\ x' = x + 1 /\ rec' = Helper([rec EXCEPT !.deadB = "merge"], x))
    \/ (rec.live < 2 /\ x' = x /\ rec' = [rec EXCEPT !.live = @ + 1, !.deadB = "inc"])
    \/ (x' = x /\ rec' = IF x = 0 THEN [live |-> rec.live, deadA |-> 1, deadB |-> "z"]
                         ELSE CASE x = 1 -> ("deadB" :> "one" @@ "deadA" :> 2) @@ rec
                                [] OTHER -> [rec EXCEPT !.deadA = 3, !.deadB = "o"])
Inv == x \in 0..2 /\ "live" \in DOMAIN rec /\ rec.live \in 0..2
====
"#;
    // Perturbation 1: renamed & reordered vars/fields, reordered `@@` operands.
    let renamed = r#"---- MODULE Perturb ----
EXTENDS Naturals, TLC
VARIABLES box, alpha
Helper(k, r) == ("obs_a" :> k) @@ r
Init == box = [obs_b |-> "init", kept_val |-> 0, obs_a |-> 0] /\ alpha = 0
Next ==
    \/ (alpha < 2 /\ box' = Helper(alpha, [box EXCEPT !.obs_b = "merge"]) /\ alpha' = alpha + 1)
    \/ (box.kept_val < 2 /\ box' = [box EXCEPT !.obs_b = "inc", !.kept_val = @ + 1] /\ alpha' = alpha)
    \/ (alpha' = alpha /\ box' = IF alpha = 0 THEN [obs_a |-> 1, kept_val |-> box.kept_val, obs_b |-> "z"]
                                 ELSE CASE alpha = 1 -> ("obs_a" :> 2 @@ "obs_b" :> "one") @@ box
                                        [] OTHER -> [box EXCEPT !.obs_b = "o", !.obs_a = 3])
Inv == "kept_val" \in DOMAIN box /\ box.kept_val \in 0..2 /\ alpha \in 0..2
====
"#;
    for (label, src, expect_removed) in
        [("base", base, vec!["rec.deadA", "rec.deadB"]), ("renamed", renamed, vec!["box.obs_a", "box.obs_b"])]
    {
        let proj = run_erasure("Perturb", src, DEFAULT_CFG, &BTreeSet::new()).unwrap_or_else(|| panic!("{label}: expected erasure"));
        assert_eq!(proj.fields, expect_removed, "{label}");
        let cert = &proj.certificate;
        assert!(cert.contains("namespace TlxOptimization.GeneratedErasure"), "{label}");
        assert!(cert.contains("theorem project_equivariant"), "{label}");
        assert!(cert.contains("theorem reduced_automorphism_of_concrete"), "{label}");
    }
}

#[test]
fn atat_left_bias_keeps_left_live_and_erases_shadowed_right() {
    // In `("live" :> x @@ "dead" :> 1) @@ ("live" :> 1 \div 0 @@ rec)`:
    // the left operand shadows `"live"` on the right, so the right's `"live"` is never used;
    // conversely if the dead field on the left errors (`"dead" :> 1 \div 0`), erasure must refuse.
    let ok = r#"---- MODULE Bias ----
EXTENDS Naturals, TLC
VARIABLES x, rec
Init == x = 0 /\ rec = [live |-> 0, dead |-> "a"]
Next == x' = 1 - x /\ rec' = ("dead" :> "b" @@ rec) @@ ("dead" :> "shadowed")
Inv == x \in {0, 1} /\ rec.live = 0
====
"#;
    let proj = run_erasure("Bias", ok, DEFAULT_CFG, &BTreeSet::new()).expect("expected erasure");
    assert_eq!(proj.fields, vec!["rec.dead"]);

    let err_left = r#"---- MODULE BiasErr ----
EXTENDS Naturals, TLC
VARIABLES x, rec
Init == x = 0 /\ rec = [live |-> 0, dead |-> 0]
Next == x' = 1 - x /\ rec' = ("dead" :> (1 \div x)) @@ rec
Inv == x \in {0, 1} /\ rec.live = 0
====
"#;
    assert!(run_erasure("BiasErr", err_left, DEFAULT_CFG, &BTreeSet::new()).is_none());
}

#[test]
fn dead_record_field_may_read_retained_prime_and_allows_retained_printt() {
    let spec = r#"---- MODULE PrimeAndPrint ----
EXTENDS Naturals, TLC
VARIABLES x, rec
Init == x = 0 /\ rec = [live |-> 0, dead |-> 0]
Next ==
    /\ x' = 1 - x
    /\ IF x = 0 THEN PrintT("branch") ELSE TRUE
    /\ rec' = ("dead" :> x') @@ [rec EXCEPT !.live = x]
Inv == x \in {0, 1} /\ rec.live \in {0, 1}
====
"#;
    let proj = run_erasure("PrimeAndPrint", spec, DEFAULT_CFG, &BTreeSet::new()).expect("expected erasure");
    assert_eq!(proj.fields, vec!["rec.dead"]);

    // PrintT inside a dead field RHS must be refused so output effects are never dropped.
    let print_in_dead = r#"---- MODULE PrintInDead ----
EXTENDS Naturals, TLC
VARIABLES x, rec
Init == x = 0 /\ rec = [live |-> 0, dead |-> TRUE]
Next == x' = 1 - x /\ rec' = ("dead" :> PrintT("hidden")) @@ rec
Inv == x \in {0, 1} /\ rec.live = 0
====
"#;
    assert!(run_erasure("PrintInDead", print_in_dead, DEFAULT_CFG, &BTreeSet::new()).is_none());
}

#[test]
fn refuses_unsound_record_patterns_and_moved_field_keys() {
    let cases = [
        (
            "out-of-schema-atat",
            r#"---- MODULE Neg ----
EXTENDS Naturals, TLC
VARIABLES x, rec
Init == x = 0 /\ rec = [live |-> 0, dead |-> 0]
Next == x' = 1 - x /\ rec' = ("extra" :> 1) @@ rec
Inv == x \in {0, 1} /\ rec.live = 0
====
"#,
        ),
        (
            "bad-fn-app-dead-rhs",
            r#"---- MODULE Neg ----
EXTENDS Naturals, TLC
VARIABLES x, rec
Init == x = 0 /\ rec = [live |-> 0, dead |-> 0]
Next == x' = 1 - x /\ rec' = [rec EXCEPT !.dead = [k \in {1} |-> k][x]]
Inv == x \in {0, 1} /\ rec.live = 0
====
"#,
        ),
        (
            "opaque-recursive-reads-dead-field",
            r#"---- MODULE Neg ----
EXTENDS Naturals, TLC
VARIABLES x, rec
RECURSIVE Walk(_, _)
Walk(n, r) == IF n = 0 THEN r.dead ELSE Walk(n - 1, r)
Init == x = 0 /\ rec = [live |-> 0, dead |-> 0]
Next == x' = 1 - x /\ rec' = [rec EXCEPT !.dead = x]
Inv == x \in {0, 1} /\ Walk(x, rec) \in {0, 1}
====
"#,
        ),
        (
            "bare-record-equality",
            r#"---- MODULE Neg ----
EXTENDS Naturals, TLC
VARIABLES x, rec
Init == x = 0 /\ rec = [live |-> 0, dead |-> 0]
Next == x' = 1 - x /\ rec' = [rec EXCEPT !.dead = x]
Inv == x \in {0, 1} /\ rec = rec
====
"#,
        ),
        (
            "dynamic-record-index",
            r#"---- MODULE Neg ----
EXTENDS Naturals, TLC
VARIABLES x, rec
Init == x = 0 /\ rec = [live |-> 0, dead |-> 0]
Next == x' = 1 - x /\ rec' = [rec EXCEPT !.dead = x]
Inv == x \in {0, 1} /\ rec[IF x = 0 THEN "live" ELSE "dead"] \in {0, 1}
====
"#,
        ),
        (
            "partial-case-without-other",
            r#"---- MODULE Neg ----
EXTENDS Naturals, TLC
VARIABLES x, rec
Init == x = 0 /\ rec = [live |-> 0, dead |-> 0]
Next == x' = 1 - x /\ rec' = CASE x = 0 -> [rec EXCEPT !.dead = 1]
Inv == x \in {0, 1} /\ rec.live = 0
====
"#,
        ),
        (
            "shadowed-atat-div-zero",
            r#"---- MODULE Neg ----
EXTENDS Integers, TLC
VARIABLES x, rec
Init == x = 0 /\ rec = [live |-> 0, dead |-> 0]
Next == x' = x /\ rec' = ("dead" :> 1) @@ ("dead" :> (1 \div x)) @@ rec
Inv == x = 0 /\ rec.live = 0
====
"#,
        ),
        (
            "collapsed-if-cond-div-zero",
            r#"---- MODULE Neg ----
EXTENDS Integers, TLC
VARIABLES x, rec
Init == x = 0 /\ rec = [live |-> 0, dead |-> 0]
Next == x' = x /\ rec' = IF (1 \div x) = 0 THEN [live |-> 0, dead |-> 1] ELSE [live |-> 0, dead |-> 2]
Inv == x = 0 /\ rec.live = 0
====
"#,
        ),
        (
            "and-true-non-boolean-type-err",
            r#"---- MODULE Neg ----
EXTENDS Naturals, TLC
VARIABLES x, rec
Init == x = 0 /\ rec = [live |-> 0, dead |-> TRUE]
Next ==
    \/ (x' = 0 /\ rec' = [live |-> 0, dead |-> 1])
    \/ (x' = 0 /\ rec' = [live |-> 0, dead |-> (rec.dead /\ TRUE)])
Inv == x = 0 /\ rec.live = 0
====
"#,
        ),
        (
            "set-enum-incomparable-sibling-err",
            r#"---- MODULE Neg ----
EXTENDS Naturals, TLC
VARIABLES x, dead
Init == x = 0 /\ dead = 0
Next ==
    \/ (x' = 0 /\ dead' = "a")
    \/ (x' = 0 /\ dead' = <<0, {1, dead}>>[1])
Inv == x = 0
====
"#,
        ),
        (
            "init-unassigned-var-sibling-err",
            r#"---- MODULE Neg ----
EXTENDS Naturals, TLC
VARIABLES x, dead
Init == dead = <<0, x>>[1] /\ x = 0
Next == x' = 0 /\ dead' = 0
Inv == x = 0
====
"#,
        ),
    ];
    for (label, src) in cases {
        assert!(run_erasure("Neg", src, DEFAULT_CFG, &BTreeSet::new()).is_none(), "{label}: must refuse erasure");
    }

    // Symmetry moving a record field name must block erasing fields of that record.
    let moved_spec = r#"---- MODULE MovedKey ----
EXTENDS Naturals, TLC
VARIABLES x, rec
Init == x = 0 /\ rec = [live |-> 0, dead |-> 0]
Next == x' = 1 - x /\ rec' = [rec EXCEPT !.dead = x]
Inv == x \in {0, 1} /\ rec.live = 0
====
"#;
    let avoid = BTreeSet::from([Arc::<str>::from("dead")]);
    assert!(run_erasure("MovedKey", moved_spec, DEFAULT_CFG, &avoid).is_none());
}

#[test]
fn partial_record_field_erasure_composes_with_erased_equiv_symmetry() {
    let src = include_str!("../../../proofs/symmetry/ErasedRecordFieldsSym.tla");
    let cfg_src = include_str!("../../../proofs/symmetry/ErasedRecordFieldsSym.cfg");
    let cfg = parse_cfg(cfg_src).expect("parse cfg");
    let (p, init, next, invs) = load_roots("ErasedRecordFieldsSym", src);
    let spec = CheckSpec::invariants_only(&invs);
    let proj = unobserved_projection_with_spec_avoiding(&p, &cfg, &init, &next, spec, &BTreeSet::new()).expect("expected erasure");
    assert_eq!(proj.fields, vec!["meta.pc", "meta.step"]);
    let groups = [SymGroup::model(vec!["s1".into(), "s2".into(), "s3".into()])];
    let proof = symmetry_projection_certificate_with_typed_groups(&p, &cfg, &init, &next, spec, &groups, &proj.view)
        .expect("expected GeneratedErasedEquivSymmetry");
    assert!(proof.contains("namespace TlxOptimization.GeneratedErasedEquivSymmetry"));
    assert!(proof.contains("theorem erasure_certificate"));
    assert!(proof.contains("theorem orbit_key_equivalent"));
}

#[test]
fn all_dead_fixed_schema_record_with_domain_and_retained_prime_erases_cleanly() {
    for (label, spec) in [
        (
            "domain-in-inv",
            r#"---- MODULE DomainAllDead ----
EXTENDS Naturals, TLC
VARIABLES x, rec, ghost
Init == x = 0 /\ rec = [a |-> 0, b |-> 0] /\ ghost = 0
Next == x' = 1 - x /\ rec' = [a |-> x, b |-> x] /\ ghost' = x
Inv == x \in {0, 1} /\ "a" \in DOMAIN rec
====
"#,
        ),
        (
            "domain-in-next-and-retained-prime",
            r#"---- MODULE DomainAllDead ----
EXTENDS Naturals, TLC
VARIABLES x, rec, ghost
Init == x = 0 /\ rec = [a |-> 0, b |-> 0] /\ ghost = 0
Next == x' = 1 - x /\ "a" \in DOMAIN rec /\ rec' = ("a" :> x') @@ rec /\ ghost' = x
Inv == x \in {0, 1}
====
"#,
        ),
    ] {
        let proj = run_erasure("DomainAllDead", spec, DEFAULT_CFG, &BTreeSet::new())
            .unwrap_or_else(|| panic!("{label}: expected all-dead record + ghost erasure"));
        assert_eq!(proj.fields, vec!["rec", "ghost"], "{label}");
        let cert = &proj.certificate;
        assert!(cert.contains("namespace TlxOptimization.GeneratedErasure"), "{label}");
        assert!(cert.contains("theorem project_equivariant"), "{label}");
    }
}

#[test]
fn unassigned_and_fallible_const_projections_refuse_erasure_while_assigned_and_bound_locals_simplify() {
    // Unassigned CONSTANT omitted from .cfg must not be dropped by simplify_pure_const
    // in record field projections, record indexing, tuple projections, or DOMAIN checks.
    for (label, rhs) in [
        ("field-dot", "[a |-> UnassignedConst, b |-> 2].b"),
        ("field-index", "[a |-> UnassignedConst, b |-> 2][\"b\"]"),
        ("tuple-index", "<<UnassignedConst, 2>>[2]"),
        ("domain-in", "IF \"b\" \\in DOMAIN [a |-> UnassignedConst, b |-> 2] THEN 2 ELSE 0"),
    ] {
        let tla = format!(
            "---- MODULE Unassigned ----\n\
             EXTENDS Naturals\n\
             CONSTANT UnassignedConst\n\
             VARIABLES x, dead\n\
             Init == x = 0 /\\ dead = 0\n\
             Next == x' = 1 - x /\\ dead' = {rhs}\n\
             Inv == x \\in {{0, 1}}\n\
             ====\n"
        );
        assert!(
            run_erasure("Unassigned", &tla, DEFAULT_CFG, &BTreeSet::new()).is_none(),
            "{label}: unassigned constant sibling must refuse erasure"
        );
    }

    // Operator override `C <- FallibleOp` and chain `C <- UnassignedConst` must also refuse.
    let fallible_override = r#"---- MODULE FallibleConst ----
EXTENDS Integers
CONSTANT C
VARIABLES x, dead
FallibleOp == 1 \div 0
Init == x = 0 /\ dead = 0
Next == x' = 1 - x /\ dead' = [a |-> C, b |-> 2].b
Inv == x \in {0, 1}
====
"#;
    let fallible_cfg = format!("{DEFAULT_CFG}CONSTANT C <- FallibleOp\n");
    assert!(
        run_erasure("FallibleConst", fallible_override, &fallible_cfg, &BTreeSet::new()).is_none(),
        "C <- FallibleOp must refuse erasure"
    );

    let unassigned_chain = r#"---- MODULE ChainConst ----
EXTENDS Naturals
CONSTANT C, U
VARIABLES x, dead
Init == x = 0 /\ dead = 0
Next == x' = 1 - x /\ dead' = [a |-> C, b |-> 2].b
Inv == x \in {0, 1}
====
"#;
    let chain_cfg = format!("{DEFAULT_CFG}CONSTANT C <- U\n");
    assert!(
        run_erasure("ChainConst", unassigned_chain, &chain_cfg, &BTreeSet::new()).is_none(),
        "C <- UnassignedConst must refuse erasure"
    );

    // Assigned scalar / set / model-value .cfg constants and bound quantifier / function /
    // comprehension locals still simplify cleanly and certify erasure.
    let assigned_and_bound = r#"---- MODULE AssignedAndBound ----
EXTENDS Naturals
CONSTANT C, S, M
VARIABLES x, rec
Init == x = 0 /\ rec = [live |-> 0, dead |-> [a |-> C, b |-> 2].b]
Next ==
    /\ x' = 1 - x
    /\ \A k \in {1, 2} : [a |-> k, b |-> 2].b = 2
    /\ rec' = [live |-> x,
               dead |-> IF "b" \in DOMAIN [a |-> S, m |-> M, b |-> 2]
                        THEN [k \in {1, 2} |-> [a |-> k, b |-> 2].b][1]
                        ELSE 0]
Inv == x \in {0, 1} /\ rec.live \in {0, 1}
====
"#;
    let assigned_cfg = format!("{DEFAULT_CFG}CONSTANT C = 5\nCONSTANT S = {{1, 2}}\nCONSTANT M = m1\n");
    let proj = run_erasure("AssignedAndBound", assigned_and_bound, &assigned_cfg, &BTreeSet::new())
        .expect("assigned constants and bound locals must simplify and certify");
    assert_eq!(proj.fields, vec!["rec.dead"]);

    // Equivariant symmetry + erasure composition (`equiv_sym/mod.rs`) also refuses when an
    // unassigned constant sits in a dropped record sibling, and accepts when assigned.
    let view_tla = r#"---- MODULE SymUnassigned ----
EXTENDS Naturals
CONSTANT Nodes, Extra
VARIABLES cur, dead
Init == cur = {} /\ dead = 0
Next == \E n \in Nodes : cur' = cur \union {n} /\ dead' = [a |-> Extra, b |-> 2].b
Inv == cur \subseteq Nodes
====
"#;
    let p_sym = load_single("SymUnassigned", view_tla);
    let [init, next, inv] = ["Init", "Next", "Inv"].map(|s| root_call(&p_sym, s));
    let invs = [inv];
    let spec = CheckSpec::invariants_only(&invs);
    let groups = [SymGroup::model(vec!["n1".into(), "n2".into()])];
    let cfg_present = parse_cfg("INIT Init\nNEXT Next\nINVARIANT Inv\nCONSTANT Nodes = {n1, n2}\nCONSTANT Extra = 7\n").unwrap();
    let proj_sym = unobserved_projection_with_spec_avoiding(&p_sym, &cfg_present, &init, &next, spec, &BTreeSet::new())
        .expect("erasure must certify once Extra is assigned");
    assert!(
        symmetry_projection_certificate_with_typed_groups(&p_sym, &cfg_present, &init, &next, spec, &groups, &proj_sym.view).is_some(),
        "equiv_sym must certify once Extra is assigned a cfg value"
    );
    let cfg_missing = parse_cfg("INIT Init\nNEXT Next\nINVARIANT Inv\nCONSTANT Nodes = {n1, n2}\n").unwrap();
    assert!(
        symmetry_projection_certificate_with_typed_groups(&p_sym, &cfg_missing, &init, &next, spec, &groups, &proj_sym.view).is_none(),
        "equiv_sym must refuse unassigned Extra in dropped record sibling"
    );
}
