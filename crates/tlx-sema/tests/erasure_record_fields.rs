use super::{load_single, root_call, verify_lean, verify_lean_rejects};
use std::collections::BTreeSet;
use std::sync::Arc;
use tlx_front::cfg::parse_cfg;
use tlx_sema::{
    hir::Expr,
    optimize::{
        sequential_projection_with_spec_avoiding_keys, symmetry_projection_certificate_with_typed_groups,
        symmetry_projection_certificate_with_typed_groups_and_layout_with_oracle, unobserved_projection_with_spec_avoiding,
        unobserved_temporal_projection_with_spec_avoiding, CheckSpec, FieldProjection, ScalarsetLayout, SymGroup, TemporalSpec,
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

#[test]
fn nested_record_leaf_erasure_across_forms_depths_and_perturbations() {
    let base = r#"---- MODULE NestedPerturb ----
EXTENDS Naturals, TLC
VARIABLES x, rec
MergeCfg(c, tag) == ("trace" :> tag @@ "trace" :> "shadowed") @@ c
Init ==
    /\ x = 0
    /\ rec = [cfg |-> [live |-> 0, trace |-> "init", dbg |-> [ok |-> TRUE, tag |-> "boot"]], note |-> 0]
Next ==
    \/ /\ x < 2
       /\ x' = x + 1
       /\ rec' = [rec EXCEPT !.cfg.live = @ + 1, !.cfg.trace = "multi", !.cfg.dbg.tag = "step"]
    \/ /\ rec.cfg.live < 2
       /\ x' = x
       /\ LET nextDbg == [rec.cfg.dbg EXCEPT !.ok = ~@, !.tag = "flip"]
          IN rec' = [rec EXCEPT !.cfg = [live |-> @.live, trace |-> "let", dbg |-> nextDbg], !.note = x + 1]
    \/ /\ x' = x
       /\ rec' =
            IF x = 0
            THEN ("note" :> 1 @@ "note" :> 99) @@ [rec EXCEPT !.cfg = MergeCfg(@, "merge")]
            ELSE CASE x = 1 -> [rec EXCEPT !.cfg = [@ EXCEPT !.dbg = [@ EXCEPT !.tag = "nested"]]]
                   [] OTHER -> [rec EXCEPT !.cfg.trace = "other", !.cfg.dbg.tag = "c2", !.note = 3]
Inv ==
    /\ x \in 0..2
    /\ "cfg" \in DOMAIN rec
    /\ "live" \in DOMAIN rec.cfg
    /\ "ok" \in DOMAIN rec.cfg.dbg
    /\ rec.cfg.live \in 0..2
    /\ rec.cfg.dbg.ok \in BOOLEAN
====
"#;

    // Perturbation: renamed & reordered vars/fields/disjuncts, swapped helper args, mixed dot and string indexing.
    let perturbed = r#"---- MODULE NestedPerturb ----
EXTENDS Naturals, TLC
VARIABLES box, step
ApplyInner(tag, inner) == ("obs_t" :> tag @@ "obs_t" :> "shadowed") @@ inner
Init ==
    /\ box = [memo |-> 0, outer |-> [sub |-> [lbl |-> "boot", keep_ok |-> TRUE], obs_t |-> "init", keep_n |-> 0]]
    /\ step = 0
Next ==
    \/ /\ step' = step
       /\ box' =
            IF step = 0
            THEN [box EXCEPT !.outer = ApplyInner("merge", @)] @@ ("memo" :> 99 @@ "memo" :> 1)
            ELSE CASE step = 1 -> [box EXCEPT !.outer = [@ EXCEPT !.sub = [@ EXCEPT !.lbl = "nested"]]]
                   [] OTHER -> [box EXCEPT !.memo = 3, !.outer.sub.lbl = "c2", !.outer.obs_t = "other"]
    \/ /\ box["outer"]["keep_n"] < 2
       /\ step' = step
       /\ LET upd == [box.outer["sub"] EXCEPT !.lbl = "flip", !.keep_ok = ~@]
          IN box' = [box EXCEPT !.memo = step + 1, !.outer = [sub |-> upd, obs_t |-> "let", keep_n |-> @["keep_n"]]]
    \/ /\ step < 2
       /\ box' = [box EXCEPT !.outer.sub.lbl = "step", !.outer.obs_t = "multi", !.outer.keep_n = @ + 1]
       /\ step' = step + 1
Inv ==
    /\ "keep_ok" \in DOMAIN box["outer"]["sub"]
    /\ "keep_n" \in DOMAIN box["outer"]
    /\ "outer" \in DOMAIN box
    /\ box.outer["sub"].keep_ok \in BOOLEAN
    /\ box["outer"].keep_n \in 0..2
    /\ step \in 0..2
====
"#;

    for (label, src, expect_removed) in [
        ("base", base, vec!["rec.cfg.dbg.tag", "rec.cfg.trace", "rec.note"]),
        ("perturbed", perturbed, vec!["box.memo", "box.outer.obs_t", "box.outer.sub.lbl"]),
    ] {
        let proj = run_erasure("NestedPerturb", src, DEFAULT_CFG, &BTreeSet::new()).unwrap_or_else(|| panic!("{label}: expected erasure"));
        assert_eq!(proj.fields, expect_removed, "{label}");
        let cert = &proj.certificate;
        for needle in [
            "namespace TlxOptimization.GeneratedErasure",
            "theorem schema_invariant",
            "theorem project_reconstruct",
            "theorem reconstruct_project_valid",
            "theorem extract_reconstruct",
            "theorem live_sibling_reads_original",
            "theorem domain_preserved",
            "theorem init_shadowed_ok",
            "theorem step_shadowed_ok",
            "theorem shadowed_init_defined",
            "theorem shadowed_step_defined",
            "theorem raw_optimization_correct",
            "def validatedStepShadowed : List ShadowedObl := [⟨",
        ] {
            assert!(cert.contains(needle), "{label}: missing {needle}");
        }
    }
}

#[test]
fn nested_one_field_containers_subrecord_swaps_and_cross_var_copies() {
    // 1-field outer container `[meta |-> [live, dead]]`.
    let one_outer = r#"---- MODULE OneOuter ----
EXTENDS Naturals
VARIABLES x, rec
Init == x = 0 /\ rec = [meta |-> [live |-> 0, dead |-> 0]]
Next == x' = 1 - x /\ rec' = [rec EXCEPT !.meta.live = x, !.meta.dead = x + 1]
Inv == x \in {0, 1} /\ rec.meta.live \in {0, 1}
====
"#;
    let p_outer = run_erasure("OneOuter", one_outer, DEFAULT_CFG, &BTreeSet::new()).expect("1-field outer");
    assert_eq!(p_outer.fields, vec!["rec.meta.dead"]);

    // 1-field inner sub-records `[keep |-> [only], drop |-> [only]]`.
    let one_inner = r#"---- MODULE OneInner ----
EXTENDS Naturals
VARIABLES x, rec
Init == x = 0 /\ rec = [keep |-> [only |-> 0], drop |-> [only |-> 0]]
Next == x' = 1 - x /\ rec' = [rec EXCEPT !.keep.only = x, !.drop.only = x + 1]
Inv == x \in {0, 1} /\ rec.keep.only \in {0, 1} /\ "only" \in DOMAIN rec.drop
====
"#;
    let p_inner = run_erasure("OneInner", one_inner, DEFAULT_CFG, &BTreeSet::new()).expect("1-field inner");
    assert_eq!(p_inner.fields, vec!["rec.drop.only"]);

    // 1-field whole-dead record with DOMAIN check erases wholly.
    let one_whole = r#"---- MODULE OneWhole ----
EXTENDS Naturals
VARIABLES x, rec
Init == x = 0 /\ rec = [only |-> 0]
Next == x' = 1 - x /\ rec' = [rec EXCEPT !.only = x]
Inv == x \in {0, 1} /\ "only" \in DOMAIN rec
====
"#;
    let p_whole = run_erasure("OneWhole", one_whole, DEFAULT_CFG, &BTreeSet::new()).expect("1-field whole dead");
    assert_eq!(p_whole.fields, vec!["rec"]);

    // Sibling sub-record swap `[a |-> rec.b, b |-> rec.a]`: observing `rec.a.live` keeps
    // both `rec.a.live` and `rec.b.live` via backward demand while erasing both dead leaves.
    let swap = r#"---- MODULE SwapSub ----
EXTENDS Naturals
VARIABLES x, rec
Init == x = 0 /\ rec = [a |-> [live |-> 0, dead |-> 0], b |-> [live |-> 1, dead |-> 1]]
Next ==
    \/ (x' = 1 - x /\ rec' = [a |-> rec.b, b |-> rec.a])
    \/ (x' = x /\ rec' = [rec EXCEPT !.a.dead = x, !.b.dead = x + 1])
Inv == x \in {0, 1} /\ rec.a.live \in {0, 1}
====
"#;
    let p_swap = run_erasure("SwapSub", swap, DEFAULT_CFG, &BTreeSet::new()).expect("sibling swap");
    assert_eq!(p_swap.fields, vec!["rec.a.dead", "rec.b.dead"]);

    // Cross-variable fixed-record copy propagates liveness backward from `r2.sub.live` to `r1.sub.live`.
    let cross = r#"---- MODULE CrossCopy ----
EXTENDS Naturals
VARIABLES x, r1, r2
Init ==
    /\ x = 0
    /\ r1 = [sub |-> [live |-> 0, dead |-> 0]]
    /\ r2 = [sub |-> [live |-> 0, dead |-> 0]]
Next ==
    \/ (x' = 1 - x /\ r1' = [r1 EXCEPT !.sub.live = x, !.sub.dead = x + 1] /\ r2' = r1)
    \/ (x' = x /\ r1' = r1 /\ r2' = [r2 EXCEPT !.sub = r1.sub])
Inv == x \in {0, 1} /\ r2.sub.live \in {0, 1}
====
"#;
    let p_cross = run_erasure("CrossCopy", cross, DEFAULT_CFG, &BTreeSet::new()).expect("cross-var copy");
    assert_eq!(p_cross.fields, vec!["r1.sub.dead", "r2.sub.dead"]);
}

#[test]
fn nested_partial_schema_coarsening_and_moved_str_key_coarsening() {
    // Inner sub-record changes shape (`inner' = 5`), so GFP coarsens `inner` to a single
    // leaf while preserving the outer fixed schema and still erasing `rec.outer_dead`.
    let coarsen = r#"---- MODULE Coarsen ----
EXTENDS Naturals
VARIABLES x, rec
Init == x = 0 /\ rec = [inner |-> [a |-> 0, b |-> 1], outer_live |-> 0, outer_dead |-> 0]
Next ==
    \/ (x' = 1 /\ rec' = [rec EXCEPT !.inner = 5, !.outer_live = 1, !.outer_dead = 2])
    \/ (x' = 0 /\ rec' = [rec EXCEPT !.outer_live = 0, !.outer_dead = 3])
Inv == x \in {0, 1} /\ rec.outer_live \in {0, 1} /\ rec.inner # 99
====
"#;
    let p_coarsen = run_erasure("Coarsen", coarsen, DEFAULT_CFG, &BTreeSet::new()).expect("partial coarsen");
    assert_eq!(p_coarsen.fields, vec!["rec.outer_dead"]);

    // Symmetry moving a string key `"moved"` that only occurs inside `rec.inner` coarsens
    // `rec.inner` to a leaf so `rec.inner.moved` is not erased, while `rec.outer_dead` still erases.
    let moved_inner = r#"---- MODULE MovedInner ----
EXTENDS Naturals
VARIABLES x, rec
Init == x = 0 /\ rec = [inner |-> [live |-> 0, moved |-> 0], outer_dead |-> 0]
Next == x' = 1 - x /\ rec' = [rec EXCEPT !.inner.live = x, !.inner.moved = x, !.outer_dead = x]
Inv == x \in {0, 1} /\ rec.inner.live \in {0, 1}
====
"#;
    let avoid = BTreeSet::from([Arc::<str>::from("moved")]);
    let p_avoid = run_erasure("MovedInner", moved_inner, DEFAULT_CFG, &avoid).expect("outer dead still erases");
    assert_eq!(p_avoid.fields, vec!["rec.outer_dead"]);
}

#[test]
fn nested_record_erasure_negative_controls_and_temporal_depth_cap() {
    // 1. Enclosing sub-record read `rec.cfg = rec.cfg` blocks erasing inside `rec.cfg`
    //    while still letting an unrelated sibling `rec.note` erase.
    let enclosing = r#"---- MODULE Enclosing ----
EXTENDS Naturals
VARIABLES x, rec
Init == x = 0 /\ rec = [cfg |-> [live |-> 0, dead |-> 0], note |-> 0]
Next == x' = 1 - x /\ rec' = [rec EXCEPT !.cfg.live = x, !.cfg.dead = x, !.note = x]
Inv == x \in {0, 1} /\ rec.cfg = rec.cfg
====
"#;
    let p_enc = run_erasure("Enclosing", enclosing, DEFAULT_CFG, &BTreeSet::new()).expect("note should still erase");
    assert_eq!(p_enc.fields, vec!["rec.note"]);

    // 2. Dynamic selector on nested sub-record blocks erasing inside `rec.cfg`.
    let dyn_sel = r#"---- MODULE DynSel ----
EXTENDS Naturals
VARIABLES x, rec
Init == x = 0 /\ rec = [cfg |-> [live |-> 0, dead |-> 0], note |-> 0]
Next == x' = 1 - x /\ rec' = [rec EXCEPT !.cfg.dead = x, !.note = x]
Inv == x \in {0, 1} /\ rec.cfg[IF x = 0 THEN "live" ELSE "dead"] \in {0, 1}
====
"#;
    let p_dyn = run_erasure("DynSel", dyn_sel, DEFAULT_CFG, &BTreeSet::new()).expect("note still erases");
    assert_eq!(p_dyn.fields, vec!["rec.note"]);

    // 3. Out-of-schema nested selector, guard reading hidden nested leaf, failing shadowed
    //    nested update, and escaping sub-record into opaque RECURSIVE helper all refuse.
    for (label, src) in [
        (
            "out-of-schema-nested-selector",
            r#"---- MODULE NegNested ----
EXTENDS Naturals
VARIABLES x, rec
Init == x = 0 /\ rec = [cfg |-> [live |-> 0, dead |-> 0]]
Next == x' = 1 - x /\ rec' = [rec EXCEPT !.cfg.dead = x]
Inv == x \in {0, 1} /\ rec.cfg.missing = 0
====
"#,
        ),
        (
            "guard-reads-hidden-nested-leaf",
            r#"---- MODULE NegNested ----
EXTENDS Naturals
VARIABLES x, rec
Init == x = 0 /\ rec = [cfg |-> [live |-> 0, dead |-> 0]]
Next == rec.cfg.dead = 0 /\ x' = 1 - x /\ rec' = [rec EXCEPT !.cfg.dead = x]
Inv == x \in {0, 1} /\ rec.cfg.live = 0
====
"#,
        ),
        (
            "failing-shadowed-nested-update",
            r#"---- MODULE NegNested ----
EXTENDS Integers, TLC
VARIABLES x, rec
Init == x = 0 /\ rec = [cfg |-> [live |-> 0, dead |-> 0]]
Next == x' = x /\ rec' = [rec EXCEPT !.cfg = ("dead" :> 1 @@ "dead" :> (1 \div x)) @@ @]
Inv == x = 0 /\ rec.cfg.live = 0
====
"#,
        ),
        (
            "escaping-nested-subrecord-recursive",
            r#"---- MODULE NegNested ----
EXTENDS Naturals
VARIABLES x, rec
RECURSIVE Walk(_, _)
Walk(n, sub) == IF n = 0 THEN sub.dead ELSE Walk(n - 1, sub)
Init == x = 0 /\ rec = [cfg |-> [live |-> 0, dead |-> 0]]
Next == x' = 1 - x /\ rec' = [rec EXCEPT !.cfg.dead = x]
Inv == x \in {0, 1} /\ Walk(x, rec.cfg) \in {0, 1}
====
"#,
        ),
    ] {
        assert!(run_erasure("NegNested", src, DEFAULT_CFG, &BTreeSet::new()).is_none(), "{label}: must refuse erasure");
    }

    // 4. Temporal erasure stays capped at depth 1 (declines depth-2 nested-only leaf erasure).
    let temporal_depth2 = r#"---- MODULE TempDepth2 ----
EXTENDS Naturals
VARIABLES x, rec
Init == x = 0 /\ rec = [cfg |-> [live |-> 0, dead |-> 0]]
Next == x' = 1 - x /\ rec' = [rec EXCEPT !.cfg.live = x, !.cfg.dead = x]
Inv == x \in {0, 1} /\ rec.cfg.live \in {0, 1}
====
"#;
    let (p_t, init_t, next_t, invs_t) = load_roots("TempDepth2", temporal_depth2);
    let cfg_t = parse_cfg(DEFAULT_CFG).expect("parse cfg");
    let safety_proj =
        unobserved_projection_with_spec_avoiding(&p_t, &cfg_t, &init_t, &next_t, CheckSpec::invariants_only(&invs_t), &BTreeSet::new());
    assert_eq!(safety_proj.map(|p| p.fields), Some(vec!["rec.cfg.dead".to_string()]));
    let temporal_proj = unobserved_temporal_projection_with_spec_avoiding(
        &p_t,
        &cfg_t,
        &init_t,
        &next_t,
        CheckSpec::invariants_only(&invs_t),
        TemporalSpec::default(),
        &BTreeSet::new(),
    );
    assert!(temporal_proj.is_none(), "temporal erasure must decline depth >= 2 nested record erasure");
}

#[test]
fn nested_record_erasure_composes_with_equiv_symmetry_and_int_scalarset() {
    // Nested record erasure + `GeneratedErasedEquivSymmetry` over Model and Int scalarsets.
    let sym_tla = r#"---- MODULE NestedSym ----
EXTENDS Naturals, TLC
CONSTANT Server
VARIABLES active, meta
Init == active = {} /\ meta = [cfg |-> [seen |-> {}, tag |-> "init"], note |-> 0]
Next ==
    \/ \E s \in Server :
        /\ active' = active \union {s}
        /\ meta' = [meta EXCEPT !.cfg.seen = @ \union {s}, !.cfg.tag = "add", !.note = 1]
    \/ /\ active' = {}
       /\ meta' = [cfg |-> [seen |-> {}, tag |-> "reset"], note |-> 0]
Inv == active \subseteq Server /\ meta.cfg.seen \subseteq Server
====
"#;
    for (label, cfg_src, group, expect_int_layout) in [
        (
            "model",
            "CONSTANT Server = {s1, s2, s3}\nINIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n",
            SymGroup::model(vec!["s1".into(), "s2".into(), "s3".into()]),
            false,
        ),
        (
            "int",
            "CONSTANT Server = {1, 2, 3}\nINIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n",
            SymGroup::int(vec![1, 2, 3]),
            true,
        ),
    ] {
        let (p, init, next, invs) = load_roots("NestedSym", sym_tla);
        let cfg = parse_cfg(cfg_src).expect("parse cfg");
        let spec = CheckSpec::invariants_only(&invs);
        let proj = unobserved_projection_with_spec_avoiding(&p, &cfg, &init, &next, spec, &BTreeSet::new())
            .unwrap_or_else(|| panic!("{label}: expected nested erasure"));
        assert_eq!(proj.fields, vec!["meta.cfg.tag", "meta.note"], "{label}");
        let cert = symmetry_projection_certificate_with_typed_groups_and_layout_with_oracle(
            &p,
            &cfg,
            &init,
            &next,
            spec,
            &[group],
            &proj.view,
            None,
        )
        .unwrap_or_else(|| panic!("{label}: expected GeneratedErasedEquivSymmetry"));
        assert!(cert.certificate.contains("namespace TlxOptimization.GeneratedErasedEquivSymmetry"), "{label}");
        for needle in [
            "theorem schema_well_formed",
            "theorem live_origin_valid",
            "theorem dead_slot_complete",
            "theorem partial_var_left",
            "theorem partial_var_right",
            "theorem init_matches_schema",
            "theorem step_matches_schema",
            "theorem init_shadowed_ok",
            "theorem step_shadowed_ok",
            "theorem schema_invariant",
            "theorem project_reconstruct",
            "theorem reconstruct_project_valid",
            "theorem extract_reconstruct",
            "theorem live_sibling_reads_original",
            "theorem domain_preserved",
            "theorem shadowed_init_defined",
            "theorem shadowed_step_defined",
            "theorem erasure_certificate",
        ] {
            assert!(cert.certificate.contains(needle), "{label}: missing {needle}");
        }
        if expect_int_layout {
            assert!(cert.certificate.contains("theorem sorts_valid"), "{label}: missing sorts_valid");
            let vls = cert.var_layouts.expect("expected var_layouts for Int scalarset");
            assert_eq!(vls.len(), 2);
            let ScalarsetLayout::Record(outer) = &vls[1] else { panic!("expected Record var_layout, got {:?}", vls[1]) };
            let ScalarsetLayout::Record(inner) = &outer["cfg"] else { panic!("expected inner Record var_layout, got {:?}", outer["cfg"]) };
            assert!(matches!(inner.get("seen"), Some(ScalarsetLayout::Set(_))), "expected Set(IntKey) at meta.cfg.seen: {inner:?}");
            // Verify the emitted Lean `varSort` table narrowed `meta` to only `cfg.seen` (omitting `cfg.tag` and `note`).
            let vs_idx = cert.certificate.find("def varSort").expect("missing def varSort");
            let vs_end = cert.certificate[vs_idx..].find("\ndef ").map(|n| vs_idx + n).unwrap_or(cert.certificate.len());
            let vs_block = &cert.certificate[vs_idx..vs_end];
            assert!(
                vs_block.contains("(SortTy.record [(0, (SortTy.record [(1, (SortTy.set (SortTy.key ⟨0, by decide⟩)))]))])"),
                "narrowed varSort did not prune dead nested record fields:\n{vs_block}"
            );
        }
        let mut expected = vec![
            "init_matches_schema",
            "step_matches_schema",
            "schema_invariant",
            "project_reconstruct",
            "live_sibling_reads_original",
            "erasure_certificate",
            "certificate",
        ];
        if expect_int_layout {
            expected.push("sorts_valid");
        }
        verify_lean(&format!("nested_sym_{label}"), &cert.certificate, &expected);
        // Negative check: swapping `"seen"` <-> `"tag"` consistently across ALL schema/path tables
        // keeps every schema-table bijection true yet MUST fail `init_matches_schema`/`step_matches_schema`.
        let swapped = swap_keys_in_schema_tables(&cert.certificate, "\"seen\"", "\"tag\"");
        verify_lean_rejects(&format!("nested_sym_{label}_sibling_swap"), &swapped);
    }
}

#[test]
fn nested_record_erasure_composes_with_sequential_derived_state() {
    // Sequential composition: Stage 1 DerivedState (depth-1 record field `rec.nTimeout`)
    // feeding into Stage 2 nested Erasure (`rec.cfg.trace`, `rec.note`) on the same record.
    let seq_tla = r#"---- MODULE DerivedPlusNested ----
EXTENDS Naturals, TLC
VARIABLES x, rec
Init == x = 0 /\ rec = [nTimeout |-> 0, cfg |-> [live |-> 0, trace |-> "init"], note |-> 0]
Next ==
    /\ x < 2
    /\ x' = x + 1
    /\ rec' = [rec EXCEPT !.cfg = ("trace" :> "step" @@ "trace" :> "shadowed") @@ [@ EXCEPT !.live = x'], !.note = rec.nTimeout]
Inv == x \in 0..2 /\ rec.nTimeout = 0 /\ rec.cfg.live \in 0..2
====
"#;
    let (p_s, init_s, next_s, invs_s) = load_roots("DerivedPlusNested", seq_tla);
    let cfg_s = parse_cfg(DEFAULT_CFG).expect("parse cfg");
    let seq = sequential_projection_with_spec_avoiding_keys(
        &p_s,
        &cfg_s,
        &init_s,
        &next_s,
        CheckSpec::invariants_only(&invs_s),
        &BTreeSet::new(),
        &BTreeSet::new(),
    )
    .expect("expected sequential DerivedState + nested Erasure");
    assert!(seq.has_derived, "expected DerivedState stage");
    assert!(seq.has_erasure, "expected nested Erasure stage");
    assert_eq!(seq.rule_name(), "sequential-state-projection");
    assert!(seq.projection.fields.contains(&"rec.nTimeout".to_string()), "fields: {:?}", seq.projection.fields);
    assert!(seq.projection.fields.contains(&"rec.cfg.trace".to_string()), "fields: {:?}", seq.projection.fields);
    assert!(seq.projection.fields.contains(&"rec.note".to_string()), "fields: {:?}", seq.projection.fields);
    for needle in [
        "namespace TlxOptimization.GeneratedSequentialProjection",
        "ErasureRule.RecordModel",
        "theorem schema_well_formed",
        "theorem live_origin_valid",
        "theorem dead_slot_complete",
        "theorem schema_invariant",
        "theorem project_reconstruct",
        "theorem live_sibling_reads_original",
        "theorem domain_preserved",
        "theorem init_shadowed_ok",
        "theorem step_shadowed_ok",
        "theorem shadowed_init_defined",
        "theorem shadowed_step_defined",
        "def validatedStepShadowed : List ShadowedObl := [⟨",
    ] {
        assert!(seq.projection.certificate.contains(needle), "DerivedPlusNested: missing {needle}");
    }
    verify_lean(
        "derived_plus_nested",
        &seq.projection.certificate,
        &[
            "schema_well_formed",
            "live_origin_valid",
            "dead_slot_complete",
            "init_shadowed_ok",
            "step_shadowed_ok",
            "schema_invariant",
            "project_reconstruct",
            "live_sibling_reads_original",
            "shadowed_step_defined",
            "certificate",
        ],
    );
    let bad_live = replace_once(
        &seq.projection.certificate,
        "  | 0 => (⟨0, by decide⟩, [\"cfg\", \"live\"])",
        "  | 0 => (⟨0, by decide⟩, [\"cfg\", \"trace\"])",
    );
    verify_lean_rejects("derived_plus_nested_sibling_swap", &bad_live);
    verify_lean_rejects("derived_plus_nested_shadowed_delete", &delete_first_step_shadowed_obl(&seq.projection.certificate));
    verify_lean_rejects("derived_plus_nested_shadowed_foreign_guard", &substitute_foreign_guard_step_obl(&seq.projection.certificate));
}

fn replace_once(src: &str, from: &str, to: &str) -> String {
    assert_eq!(src.matches(from).count(), 1, "expected unique match for {from:?}");
    src.replacen(from, to, 1)
}

fn swap_keys_in_schema_tables(cert: &str, key_a: &str, key_b: &str) -> String {
    let start = cert.find("def partialSchema").expect("missing partialSchema");
    let end = cert[start..].find("\ndef partialVar").map(|n| start + n).expect("missing partialVar");
    let region = &cert[start..end];
    let placeholder = "\"__TLX_SWAP_KEY__\"";
    let swapped = region.replace(key_a, placeholder).replace(key_b, key_a).replace(placeholder, key_b);
    assert_ne!(region, swapped, "expected key swap to alter schema tables");
    format!("{}{swapped}{}", &cert[..start], &cert[end..])
}

fn first_step_shadowed_obl(cert: &str) -> (usize, usize, String) {
    let start = cert.find("def stepBranchObls").expect("missing stepBranchObls");
    let end = cert[start..].find("\ntheorem ").map(|n| start + n).expect("missing theorem after stepBranchObls");
    let block = &cert[start..end];
    let rel = block.find('⟨').expect("missing ShadowedObl entry in stepBranchObls");
    let abs = start + rel;
    let close = cert[abs..].find('⟩').map(|n| abs + n + '⟩'.len_utf8()).expect("missing closing '⟩'");
    (abs, close, cert[abs..close].to_string())
}

fn delete_first_step_shadowed_obl(cert: &str) -> String {
    let (abs, mut close, _) = first_step_shadowed_obl(cert);
    if cert[close..].starts_with(", ") {
        close += 2;
    }
    format!("{}{}", &cert[..abs], &cert[close..])
}

fn substitute_foreign_guard_step_obl(cert: &str) -> String {
    let (_, _, obl) = first_step_shadowed_obl(cert);
    let inner = obl.trim_start_matches('⟨').trim_end_matches('⟩');
    let nums: Vec<usize> = inner.split(", ").map(|s| s.parse().expect("obl nat")).collect();
    assert_eq!(nums.len(), 3);
    let foreign = format!("⟨{}, {}, {}⟩", nums[0], nums[1] + 1, nums[2] + 1);
    let mutated = cert.replace(&obl, &foreign);
    assert_ne!(mutated, cert);
    mutated
}

#[test]
fn fully_live_copy_source_preserves_erasure_in_standalone_and_equiv_symmetry() {
    // Both direct `r2' = r1` and expanded `[sub |-> [live |-> r1.sub.live, dead |-> r1.sub.dead]]`
    // must erase `r2.sub.dead` even when `r1` is completely live (`r1.sub.dead` observed in `Inv`).
    let direct = r#"---- MODULE LiveCopyDirect ----
EXTENDS Naturals
VARIABLES x, r1, r2
Init ==
    /\ x = 0
    /\ r1 = [sub |-> [live |-> 0, dead |-> 0]]
    /\ r2 = [sub |-> [live |-> 0, dead |-> 0]]
Next ==
    \/ (x' = 1 - x /\ r1' = [r1 EXCEPT !.sub.live = x, !.sub.dead = x + 1] /\ r2' = r1)
    \/ (x' = x /\ r1' = r1 /\ r2' = [r2 EXCEPT !.sub.dead = 2])
Inv == x \in {0, 1} /\ r2.sub.live \in {0, 1} /\ r1.sub.dead \in 0..2
====
"#;
    let expanded = r#"---- MODULE LiveCopyExpanded ----
EXTENDS Naturals
VARIABLES x, r1, r2
Init ==
    /\ x = 0
    /\ r1 = [sub |-> [live |-> 0, dead |-> 0]]
    /\ r2 = [sub |-> [live |-> 0, dead |-> 0]]
Next ==
    \/ (x' = 1 - x /\ r1' = [r1 EXCEPT !.sub.live = x, !.sub.dead = x + 1]
        /\ r2' = [sub |-> [live |-> r1.sub.live, dead |-> r1.sub.dead]])
    \/ (x' = x /\ r1' = r1 /\ r2' = [r2 EXCEPT !.sub.dead = 2])
Inv == x \in {0, 1} /\ r2.sub.live \in {0, 1} /\ r1.sub.dead \in 0..2
====
"#;
    for (label, name, src) in [("direct", "LiveCopyDirect", direct), ("expanded", "LiveCopyExpanded", expanded)] {
        let proj = run_erasure(name, src, DEFAULT_CFG, &BTreeSet::new()).unwrap_or_else(|| panic!("{label}: expected erasure"));
        assert_eq!(proj.fields, vec!["r2.sub.dead"], "{label}");
        assert!(proj.certificate.contains("namespace TlxOptimization.GeneratedErasure"), "{label}");
    }

    // Same pattern composed with equivariant symmetry (`GeneratedErasedEquivSymmetry`).
    let sym_direct = r#"---- MODULE LiveCopySym ----
EXTENDS Naturals
CONSTANT Server
VARIABLES r1, r2
Init ==
    /\ r1 = [sub |-> [live |-> {}, dead |-> {}]]
    /\ r2 = [sub |-> [live |-> {}, dead |-> {}]]
Next ==
    \/ \E s \in Server :
        /\ r1' = [r1 EXCEPT !.sub.live = @ \union {s}, !.sub.dead = @ \union {s}]
        /\ r2' = r1
    \/ /\ r1' = r1
       /\ r2' = [r2 EXCEPT !.sub.dead = {}]
Inv == r2.sub.live \subseteq Server /\ r1.sub.dead \subseteq Server
====
"#;
    let sym_expanded = r#"---- MODULE LiveCopySymExp ----
EXTENDS Naturals
CONSTANT Server
VARIABLES r1, r2
Init ==
    /\ r1 = [sub |-> [live |-> {}, dead |-> {}]]
    /\ r2 = [sub |-> [live |-> {}, dead |-> {}]]
Next ==
    \/ \E s \in Server :
        /\ r1' = [r1 EXCEPT !.sub.live = @ \union {s}, !.sub.dead = @ \union {s}]
        /\ r2' = [sub |-> [live |-> r1.sub.live, dead |-> r1.sub.dead]]
    \/ /\ r1' = r1
       /\ r2' = [r2 EXCEPT !.sub.dead = {}]
Inv == r2.sub.live \subseteq Server /\ r1.sub.dead \subseteq Server
====
"#;
    let sym_cfg = "CONSTANT Server = {s1, s2, s3}\nINIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";
    let groups = [SymGroup::model(vec!["s1".into(), "s2".into(), "s3".into()])];
    for (label, name, src) in [("sym_direct", "LiveCopySym", sym_direct), ("sym_expanded", "LiveCopySymExp", sym_expanded)] {
        let (p, init, next, invs) = load_roots(name, src);
        let cfg = parse_cfg(sym_cfg).expect("parse cfg");
        let spec = CheckSpec::invariants_only(&invs);
        let proj = unobserved_projection_with_spec_avoiding(&p, &cfg, &init, &next, spec, &BTreeSet::new())
            .unwrap_or_else(|| panic!("{label}: expected erasure"));
        assert_eq!(proj.fields, vec!["r2.sub.dead"], "{label}");
        let cert = symmetry_projection_certificate_with_typed_groups(&p, &cfg, &init, &next, spec, &groups, &proj.view)
            .unwrap_or_else(|| panic!("{label}: expected GeneratedErasedEquivSymmetry"));
        assert!(cert.contains("theorem init_matches_schema"), "{label}");
        assert!(cert.contains("theorem step_matches_schema"), "{label}");
        if label == "sym_direct" {
            verify_lean(label, &cert, &["init_matches_schema", "step_matches_schema", "erasure_certificate", "certificate"]);
        }
    }
}

#[test]
fn whole_record_shadowed_assignment_emits_shadowed_proof_inputs_and_lean_rejects_none() {
    let spec = r#"---- MODULE WholeShadowed ----
EXTENDS Naturals, TLC
VARIABLES x, rec
Init == x = 0 /\ rec = [cfg |-> ("tag" :> 0 @@ "tag" :> 42) @@ [tag |-> 7, note |-> 0]]
Next == x' = 1 - x /\ rec' = [rec EXCEPT !.cfg = ("tag" :> 1 @@ "tag" :> 99) @@ @]
Inv == x \in {0, 1} /\ "tag" \in DOMAIN rec.cfg
====
"#;
    let proj = run_erasure("WholeShadowed", spec, DEFAULT_CFG, &BTreeSet::new()).expect("expected whole-record erasure");
    assert_eq!(proj.fields, vec!["rec"]);
    assert!(proj.certificate.contains("def validatedInitShadowed : List ShadowedObl := [⟨"), "missing init obl:\n{}", &*proj.certificate);
    assert!(proj.certificate.contains("def validatedStepShadowed : List ShadowedObl := [⟨"), "missing step obl:\n{}", &*proj.certificate);
    verify_lean(
        "whole_shadowed",
        &proj.certificate,
        &["init_shadowed_ok", "step_shadowed_ok", "shadowed_init_defined", "shadowed_step_defined", "certificate"],
    );
    verify_lean_rejects("whole_shadowed_delete", &delete_first_step_shadowed_obl(&proj.certificate));
    verify_lean_rejects("whole_shadowed_foreign_guard", &substitute_foreign_guard_step_obl(&proj.certificate));

    // Same whole-record shadowed update under `GeneratedErasedEquivSymmetry`.
    let sym_spec = r#"---- MODULE WholeShadowedSym ----
EXTENDS Naturals, TLC
CONSTANT Server
VARIABLES active, rec
Init == active = {} /\ rec = [cfg |-> [tag |-> 0, note |-> 0]]
Next ==
    \E s \in Server :
        /\ active' = active \union {s}
        /\ rec' = [rec EXCEPT !.cfg = ("tag" :> 1 @@ "tag" :> 99) @@ @]
Inv == active \subseteq Server /\ "tag" \in DOMAIN rec.cfg
====
"#;
    let (p, init, next, invs) = load_roots("WholeShadowedSym", sym_spec);
    let cfg = parse_cfg("CONSTANT Server = {s1, s2, s3}\nINIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n").unwrap();
    let cs = CheckSpec::invariants_only(&invs);
    let sym_proj = unobserved_projection_with_spec_avoiding(&p, &cfg, &init, &next, cs, &BTreeSet::new()).expect("whole erasure");
    assert_eq!(sym_proj.fields, vec!["rec"]);
    let groups = [SymGroup::model(vec!["s1".into(), "s2".into(), "s3".into()])];
    let sym_cert = symmetry_projection_certificate_with_typed_groups(&p, &cfg, &init, &next, cs, &groups, &sym_proj.view)
        .expect("expected GeneratedErasedEquivSymmetry");
    assert!(sym_cert.contains("def validatedStepShadowed : List ShadowedObl := [⟨"), "missing step obl in ErasedEquiv cert");
    verify_lean("whole_shadowed_sym", &sym_cert, &["step_shadowed_ok", "shadowed_step_defined", "erasure_certificate", "certificate"]);
    verify_lean_rejects("whole_shadowed_sym_delete", &delete_first_step_shadowed_obl(&sym_cert));
    verify_lean_rejects("whole_shadowed_sym_foreign_guard", &substitute_foreign_guard_step_obl(&sym_cert));
}

#[test]
fn partial_nested_erasure_declines_unbridged_phase_field_stage() {
    // When Erasure performs a partial nested record split alongside a PhaseField
    // opportunity, sequential composition must NOT emit an unbridged flat
    // `ErasureRule.Model -> FieldRule` certificate skipping the nested split.
    let spec = r#"---- MODULE PartialPlusField ----
EXTENDS Naturals
CONSTANT Server
VARIABLES state, payload, rec
Init ==
    /\ state = [s \in Server |-> "IDLE"]
    /\ payload = [s \in Server |-> 0]
    /\ rec = [cfg |-> [live |-> 0, dead |-> 0]]
Next ==
    \/ \E s \in Server :
        /\ state[s] = "IDLE"
        /\ state' = [state EXCEPT ![s] = "BUSY"]
        /\ payload' = [payload EXCEPT ![s] = 1]
        /\ rec' = [rec EXCEPT !.cfg.live = 1, !.cfg.dead = 2]
    \/ \E s \in Server :
        /\ state[s] = "BUSY"
        /\ state' = [state EXCEPT ![s] = "IDLE"]
        /\ payload' = payload
        /\ rec' = [rec EXCEPT !.cfg.live = 0, !.cfg.dead = 3]
Inv ==
    /\ \A s \in Server : state[s] = "BUSY" => payload[s] = 1
    /\ rec.cfg.live \in {0, 1}
====
"#;
    let (p, init, next, invs) = load_roots("PartialPlusField", spec);
    let cfg = parse_cfg("CONSTANT Server = {s1, s2}\nINIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n").unwrap();
    let seq = sequential_projection_with_spec_avoiding_keys(
        &p,
        &cfg,
        &init,
        &next,
        CheckSpec::invariants_only(&invs),
        &BTreeSet::new(),
        &BTreeSet::new(),
    )
    .expect("expected certified single-stage erasure");
    assert!(seq.has_erasure);
    assert!(!seq.has_field, "unbridged PhaseField stage must be declined when partial record split is active");
    assert!(seq.projection.certificate.contains("ErasureRule.RecordModel"));
}

#[test]
fn erased_equiv_no_shared_parent_with_unrelated_first_string_mutates_retained_key_atom() {
    // No live and dead leaves share a parent (`meta.cfg.seen` vs `meta.note`), and an
    // unrelated phase literal (`"idle"`) appears before `"cfg"` in `keyAtom`.
    let spec = r#"---- MODULE NestedNoSharedParent ----
EXTENDS Naturals, TLC
CONSTANT Server
VARIABLES phase, active, meta
Init == phase = "idle" /\ active = {} /\ meta = [cfg |-> [seen |-> {}], note |-> 0]
Next ==
    \/ \E s \in Server :
        /\ phase' = "busy"
        /\ active' = active \union {s}
        /\ meta' = [meta EXCEPT !.cfg.seen = @ \union {s}, !.note = 1]
    \/ /\ phase' = "idle"
       /\ active' = {}
       /\ meta' = [cfg |-> [seen |-> {}], note |-> 2]
Inv == phase \in {"idle", "busy"} /\ active \subseteq Server /\ meta.cfg.seen \subseteq Server
====
"#;
    let (p, init, next, invs) = load_roots("NestedNoSharedParent", spec);
    let cfg = parse_cfg("CONSTANT Server = {s1, s2, s3}\nINIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n").unwrap();
    let cs = CheckSpec::invariants_only(&invs);
    let proj = unobserved_projection_with_spec_avoiding(&p, &cfg, &init, &next, cs, &BTreeSet::new()).expect("erasure");
    assert_eq!(proj.fields, vec!["meta.note"]);
    let groups = [SymGroup::model(vec!["s1".into(), "s2".into(), "s3".into()])];
    let cert = symmetry_projection_certificate_with_typed_groups(&p, &cfg, &init, &next, cs, &groups, &proj.view)
        .expect("expected GeneratedErasedEquivSymmetry");
    let ka_start = cert.find("def keyAtom").expect("missing def keyAtom");
    let ka_end = cert[ka_start..].find("\ntheorem ").map(|n| ka_start + n).expect("missing theorem after keyAtom");
    let ka_block = &cert[ka_start..ka_end];
    let idle_pos = ka_block.find("\"idle\" =>").expect("missing idle in keyAtom");
    let cfg_pos = ka_block.find("\"cfg\" =>").expect("missing cfg in keyAtom");
    assert!(idle_pos < cfg_pos, "expected unrelated phase string before record key in:\n{ka_block}");

    // Verify `proofs/check_generated.py`'s fallback selects a retained `liveOrigin` key
    // (leaving `"idle"` untouched) and Lean rejects the exact emitted mutation.
    let tmp = tlx_testkit::TempDir::new("tlx-erasure-keyatom-fallback");
    let cert_path = tmp.path().join("Optimization.lean");
    let full = format!("{}\n{}", super::RULES_LEAN, &*cert);
    std::fs::write(&cert_path, &full).expect("write cert");
    let out_path = tmp.path().join("Mutated.lean");
    let proofs_dir = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../../proofs");
    let py = std::process::Command::new("python3")
        .arg("-c")
        .arg(
            "import sys; from pathlib import Path; sys.path.insert(0, sys.argv[1]); \
             import check_generated as cg; \
             _, _, _, muts = cg.plan_certificate('fake-lean', Path(sys.argv[2]), negative=True, run_positive=False); \
             hit = [m for m in muts if m[1] == 'corrupted keyAtom binding against EquivRule branches']; \
             assert len(hit) == 1, [m[1] for m in muts]; \
             Path(sys.argv[3]).write_text((hit[0][2] or '') + hit[0][0])",
        )
        .arg(&proofs_dir)
        .arg(&cert_path)
        .arg(&out_path)
        .output()
        .expect("run plan_certificate");
    assert!(py.status.success(), "plan_certificate failed:\n{}", String::from_utf8_lossy(&py.stderr));
    let mutated_full = std::fs::read_to_string(&out_path).expect("read mutated");
    let idle_line = ka_block.lines().find(|l| l.contains("\"idle\" =>")).expect("missing idle line");
    let cfg_line = ka_block.lines().find(|l| l.contains("\"cfg\" =>")).expect("missing cfg line");
    assert!(mutated_full.contains(&format!("{idle_line}\n")), "fallback must not mutate unrelated string: {idle_line}");
    assert!(!mutated_full.contains(&format!("{cfg_line}\n")), "fallback must mutate retained liveOrigin key: {cfg_line}");
    verify_lean("nested_no_shared_parent", &cert, &["init_matches_schema", "step_matches_schema", "erasure_certificate", "certificate"]);
    let mutated_body = mutated_full.strip_prefix(super::RULES_LEAN).unwrap_or(&mutated_full).trim_start_matches('\n');
    verify_lean_rejects("nested_no_shared_parent_keyatom", mutated_body);
}
