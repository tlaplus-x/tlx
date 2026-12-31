//! End-to-end Lean-verified symmetry certification tests for:
//! 1. De Morgan negated-`\A` `CHOOSE` witnesses (including multi-binder and
//!    `CASE`/`OTHER` perturbations and negative controls).
//! 2. Post-conjunct primed bounds (`\A m \in inTransit' : m.age <= DELTA`,
//!    `\A i \in Proc : procPause'[i] <= PHI`, direct scalar/set bounds, and
//!    reversed/strict/interval/pre-placed perturbations).

use super::{
    angle_action, load_with_cfg as load, partial_equiv_symmetry_certificate_with_spec, root_call as def_call, std_roots,
    symmetry_certificate_with_typed_groups_and_layout, temporal_symmetry_certificate_with_typed_groups_and_layout, verify_lean,
    SAFETY_THEOREMS, TEMPORAL_THEOREMS,
};
use tlx_sema::optimize::{CheckSpec, SymGroup, TemporalFairness, TemporalSpec};

#[test]
fn disksynod_demorgan_choose_certifies_and_verifies_in_lean() {
    let tla = r#"---- MODULE DiskSynodDeMorgan ----
CONSTANTS Proc, Inputs, NotAnInput
VARIABLES output, chosen
Init == output = [p \in Proc |-> NotAnInput] /\ chosen = NotAnInput
Decide(p, v) ==
  /\ output[p] = NotAnInput
  /\ output' = [output EXCEPT ![p] = v]
  /\ chosen' =
       IF chosen # NotAnInput \/ (\A q \in Proc : ~(output'[q] # NotAnInput))
       THEN chosen
       ELSE output'[CHOOSE q \in Proc : output'[q] # NotAnInput]
Next == \E p \in Proc, v \in Inputs : Decide(p, v)
Inv == chosen \in Inputs \cup {NotAnInput}
====
"#;
    let cfg_src = "CONSTANTS\n  Proc = {p1, p2}\n  Inputs = {i1, i2}\n  NotAnInput = NotAnInput\nINIT Init\nNEXT Next\nINVARIANT Inv\n";
    let (p, cfg) = load("DiskSynodDeMorgan", tla, cfg_src);
    let [init, next, inv] = std_roots(&p);
    let groups = [SymGroup::model(vec!["i1".into(), "i2".into()])];
    let certified = symmetry_certificate_with_typed_groups_and_layout(&p, &cfg, &init, &next, CheckSpec::invariants_only(&[inv]), &groups)
        .expect("DiskSynod-like negated-forall CHOOSE must certify");
    assert!(certified.certificate.contains("namespace TlxOptimization.GeneratedEquivSymmetry"));
    verify_lean("disksynod-demorgan-choose", &certified.certificate, SAFETY_THEOREMS);
}

#[test]
fn demorgan_multi_binder_and_implication_choose_certify() {
    let tla = r#"---- MODULE DeMorganMultiBinder ----
EXTENDS Naturals
CONSTANTS Proc, Disk, Inputs, NotAnInput
VARIABLES grid, active, cnt, chosen
Init ==
  /\ grid = [p \in Proc |-> [d \in Disk |-> NotAnInput]]
  /\ active = {}
  /\ cnt = [p \in Proc |-> 0]
  /\ chosen = NotAnInput
Write(p, d, v) ==
  /\ grid[p][d] = NotAnInput
  /\ grid' = [grid EXCEPT ![p][d] = v]
  /\ active' = active \cup {p}
  /\ cnt' = [cnt EXCEPT ![p] = 1]
  /\ chosen' =
       IF \A q \in Proc, k \in Disk : ~(grid'[q][k] # NotAnInput)
       THEN chosen
       ELSE LET w == CHOOSE q \in Proc : \E k \in Disk : grid'[q][k] # NotAnInput
                r == IF \A q \in Proc : q \in active' => grid'[q][d] = NotAnInput
                     THEN w
                     ELSE CHOOSE q \in Proc : q \in active' /\ grid'[q][d] # NotAnInput
                c == IF \A q \in Proc : cnt'[q] < 1
                     THEN r
                     ELSE CHOOSE q \in Proc : cnt'[q] >= 1
            IN grid'[c][d]
Next == \E p \in Proc, d \in Disk, v \in Inputs : Write(p, d, v)
Inv == chosen \in Inputs \cup {NotAnInput}
====
"#;
    let cfg_src = "CONSTANTS\n  Proc = {p1, p2}\n  Disk = {d1, d2}\n  Inputs = {i1, i2}\n  NotAnInput = NotAnInput\nINIT Init\nNEXT Next\nINVARIANT Inv\n";
    let (p, cfg) = load("DeMorganMultiBinder", tla, cfg_src);
    let [init, next, inv] = std_roots(&p);
    let groups = [SymGroup::model(vec!["i1".into(), "i2".into()])];
    let certified = symmetry_certificate_with_typed_groups_and_layout(&p, &cfg, &init, &next, CheckSpec::invariants_only(&[inv]), &groups)
        .expect("multi-binder, implication, and relational De Morgan CHOOSE must certify");
    assert!(certified.certificate.contains("namespace TlxOptimization.GeneratedEquivSymmetry"));
}

#[test]
fn post_conjunct_primed_bounds_temporal_and_equiv_certify_and_verify_in_lean() {
    let tla = r#"---- MODULE EnvControllerPostBounds ----
EXTENDS Naturals, FiniteSets
CONSTANTS Proc, DELTA, PHI
VARIABLES inTransit, procPause
vars == <<inTransit, procPause>>
Init ==
  /\ inTransit = {}
  /\ procPause = [i \in Proc |-> 0]
Send(p) ==
  /\ inTransit' = inTransit \cup {[src |-> p, age |-> 0]}
  /\ procPause' = [procPause EXCEPT ![p] = 0]
EnvTick ==
  /\ inTransit' = {[m EXCEPT !.age = @ + 1] : m \in inTransit}
  /\ procPause' = [i \in Proc |-> procPause[i] + 1]
Deliver ==
  /\ \E sub \in SUBSET inTransit : inTransit' = inTransit \ sub
  /\ UNCHANGED procPause
DELTAConstraint == \A m \in inTransit' : m.age <= DELTA
PHIConstraint == \A i \in Proc : procPause'[i] <= PHI
Next == ((\E p \in Proc : Send(p)) \/ EnvTick \/ Deliver) /\ DELTAConstraint /\ PHIConstraint
Inv == (\A m \in inTransit : m.age <= DELTA) /\ (\A i \in Proc : procPause[i] <= PHI)
AllIdle == \A i \in Proc : procPause[i] = 0
====
"#;
    let cfg_src = "CONSTANTS\n  Proc = {1, 2, 3}\n  DELTA = 2\n  PHI = 2\nINIT Init\nNEXT Next\nINVARIANT Inv\n";
    let (p, cfg) = load("EnvControllerPostBounds", tla, cfg_src);
    let [init, next, inv] = std_roots(&p);
    let vars = def_call(&p, "vars");
    let groups = [SymGroup::int(vec![1, 2, 3])];

    let equiv = symmetry_certificate_with_typed_groups_and_layout(
        &p,
        &cfg,
        &init,
        &next,
        CheckSpec::invariants_only(std::slice::from_ref(&inv)),
        &groups,
    )
    .expect("post-conjunct primed bounds must certify equivariant symmetry");
    assert!(equiv.certificate.contains("namespace TlxOptimization.GeneratedEquivSymmetry"));
    verify_lean("env-post-bounds-equiv", &equiv.certificate, SAFETY_THEOREMS);

    let wf_step = angle_action(def_call(&p, "Deliver"), vars);
    let state_atoms = [def_call(&p, "AllIdle")];
    let action_atoms = [wf_step.clone()];
    let fairness = [TemporalFairness { strong: false, step: &wf_step, enabled_pred: None }];
    let temporal = temporal_symmetry_certificate_with_typed_groups_and_layout(
        &p,
        &cfg,
        &init,
        &next,
        CheckSpec::invariants_only(&[inv]),
        TemporalSpec { state_atoms: &state_atoms, action_atoms: &action_atoms, fairness: &fairness },
        &groups,
    )
    .expect("post-conjunct primed bounds must certify temporal symmetry over Int scalarset");
    assert!(temporal.certificate.contains("namespace TlxOptimization.GeneratedTemporalSymmetry"));
    verify_lean("env-post-bounds-temporal", &temporal.certificate, TEMPORAL_THEOREMS);
}

#[test]
fn post_conjunct_direct_scalar_set_elem_and_record_union_bounds_certify() {
    let tla = r#"---- MODULE PostBoundsDirectAndUnion ----
EXTENDS Naturals, FiniteSets
CONSTANTS Proc, LIMIT
VARIABLES count, ages, msgs
Init == count = 0 /\ ages = {} /\ msgs = {}
Step(p) ==
  /\ count' = count + 1
  /\ ages' = {a + 1 : a \in ages} \cup {0}
  /\ msgs' = {[m EXCEPT !.age = @ + 1] : m \in msgs} \cup {[kind |-> "a", src |-> p, age |-> 0], [kind |-> "b", src |-> p, age |-> 0]}
Reset == count' = 0 /\ ages' = {} /\ msgs' = {}
Next ==
  /\ ((\E p \in Proc : Step(p)) \/ Reset)
  /\ count' <= LIMIT
  /\ (\A a \in ages' : a <= LIMIT)
  /\ (\A m \in msgs' : 0 <= m.age /\ m.age <= LIMIT)
Inv == count <= LIMIT /\ (\A a \in ages : a <= LIMIT) /\ (\A m \in msgs : m.age <= LIMIT)
====
"#;
    let cfg_src = "CONSTANTS\n  Proc = {p1, p2}\n  LIMIT = 2\nINIT Init\nNEXT Next\nINVARIANT Inv\n";
    let (p, cfg) = load("PostBoundsDirectAndUnion", tla, cfg_src);
    let [init, next, inv] = std_roots(&p);
    let groups = [SymGroup::model(vec!["p1".into(), "p2".into()])];
    let certified = symmetry_certificate_with_typed_groups_and_layout(&p, &cfg, &init, &next, CheckSpec::invariants_only(&[inv]), &groups)
        .expect("direct scalar, set-elem, and record-union post-conjunct bounds must certify");
    assert!(certified.certificate.contains("namespace TlxOptimization.GeneratedEquivSymmetry"));
}

#[test]
fn trailing_bound_cannot_hide_earlier_lookup_error_and_limit_60_certifies() {
    let cfg_src = "CONSTANTS\n  Proc = {p1, p2}\nINIT Init\nNEXT Next\nINVARIANT Inv\n";
    let groups = [SymGroup::model(vec!["p1".into(), "p2".into()])];

    let bad_tla = r#"---- MODULE TrailingBoundReject ----
EXTENDS Naturals
CONSTANTS Proc
VARIABLES x, p
Init == x = 0 /\ p \in Proc
Next ==
  /\ (x' = x + 1 \/ x' = 0)
  /\ (\A q \in Proc : (q # p \/ x' <= 2) /\ [i \in 0..2 |-> TRUE][x'])
  /\ x' <= 2
  /\ p' \in Proc
Inv == x >= 0 /\ p \in Proc
====
"#;
    let (p, cfg) = load("TrailingBoundReject", bad_tla, cfg_src);
    let [init, next, inv] = std_roots(&p);
    assert!(
        symmetry_certificate_with_typed_groups_and_layout(&p, &cfg, &init, &next, CheckSpec::invariants_only(&[inv]), &groups).is_none(),
        "trailing x' <= 2 must NOT certify when earlier lookup can fail on candidate x' = 3"
    );

    let good_tla = r#"---- MODULE LeadingBoundAccept ----
EXTENDS Naturals
CONSTANTS Proc
VARIABLES x, p
Init == x = 0 /\ p \in Proc
Next ==
  /\ (x' = x + 1 \/ x' = 0)
  /\ x' <= 2
  /\ (\A q \in Proc : (q # p \/ x' <= 2) /\ [i \in 0..2 |-> TRUE][x'])
  /\ p' \in Proc
Inv == x >= 0 /\ p \in Proc
====
"#;
    let (p, cfg) = load("LeadingBoundAccept", good_tla, cfg_src);
    let [init, next, inv] = std_roots(&p);
    let cert = symmetry_certificate_with_typed_groups_and_layout(&p, &cfg, &init, &next, CheckSpec::invariants_only(&[inv]), &groups)
        .expect("x' <= 2 before lookup must certify");
    assert!(cert.certificate.contains("namespace TlxOptimization.GeneratedEquivSymmetry"));

    let limit60_tla = r#"---- MODULE Limit60Cert ----
EXTENDS Naturals
CONSTANTS Proc
VARIABLES x, p
Init == x = 0 /\ p \in Proc
Next == (x' = x + 1 \/ x' = 0) /\ x' <= 60 /\ p' \in Proc
Inv == x >= 0 /\ p \in Proc
====
"#;
    let (p, cfg) = load("Limit60Cert", limit60_tla, cfg_src);
    let [init, next, inv] = std_roots(&p);
    let cert = symmetry_certificate_with_typed_groups_and_layout(&p, &cfg, &init, &next, CheckSpec::invariants_only(&[inv]), &groups)
        .expect("x' <= 60 above WIDEN_ROUND must certify");
    assert!(cert.certificate.contains("namespace TlxOptimization.GeneratedEquivSymmetry"));

    let unguarded60_tla = r#"---- MODULE Unguarded60Reject ----
EXTENDS Naturals
CONSTANTS Proc
VARIABLES x, p
Init == x = 0 /\ p \in Proc
Next == ((x' = x + 1 /\ x' <= 60) \/ x' = x + 1) /\ p' \in Proc
Inv == x >= 0 /\ p \in Proc
====
"#;
    let (p, cfg) = load("Unguarded60Reject", unguarded60_tla, cfg_src);
    let [init, next, inv] = std_roots(&p);
    assert!(
        symmetry_certificate_with_typed_groups_and_layout(&p, &cfg, &init, &next, CheckSpec::invariants_only(&[inv]), &groups).is_none(),
        "unguarded sibling at limit 60 must be rejected"
    );
}

#[test]
fn intersection_with_lazy_subset_element_rejects_in_both_orders_while_direct_subset_certifies() {
    let cfg_src = "CONSTANT Proc = {p1, p2}\nCONSTANT None = None\n";
    let groups = [SymGroup::model(vec!["p1".into(), "p2".into()])];

    // Negative controls: `tlx-value`'s `intersect` filters whichever operand is
    // reducible/enumerable and preserves its elements, so intersecting `{SUBSET s}`
    // with `SUBSET (SUBSET s)` in either operand order can bind `x` to a lazy
    // `SUBSET s` whose membership check against an untyped model value raises a
    // non-enumerable-value error.
    for (name, dom) in [("CapLazyLeft", "({SUBSET s} \\cap SUBSET (SUBSET s))"), ("CapLazyRight", "(SUBSET (SUBSET s) \\cap {SUBSET s})")] {
        let tla = format!(
            "---- MODULE {name} ----\n\
             CONSTANTS Proc, None\n\
             VARIABLES p, s\n\
             Init == p \\in Proc /\\ s = {{1}}\n\
             Next == UNCHANGED <<p, s>>\n\
             Inv == \\A q \\in Proc :\n\
                      \\A x \\in {dom} :\n\
                        q # p /\\ None \\in x\n\
             ====\n"
        );
        let (p, cfg) = load(name, &tla, cfg_src);
        let [init, next, inv] = std_roots(&p);
        assert!(
            symmetry_certificate_with_typed_groups_and_layout(&p, &cfg, &init, &next, CheckSpec::invariants_only(&[inv]), &groups)
                .is_none(),
            "{name} must reject intersection that can bind a lazy SUBSET element"
        );
    }

    // Positive controls: direct `SUBSET` enumeration and intersection of two
    // `SUBSET` domains always yield materialized `Value::Set` elements.
    for (name, dom) in [("DirectSubsetAccept", "SUBSET s"), ("CapBothSubsetAccept", "(SUBSET s \\cap SUBSET s)")] {
        let tla = format!(
            "---- MODULE {name} ----\n\
             CONSTANTS Proc, None\n\
             VARIABLES p, s\n\
             Init == p \\in Proc /\\ s = {{1}}\n\
             Next == UNCHANGED <<p, s>>\n\
             Inv == \\A q \\in Proc :\n\
                      \\A x \\in {dom} :\n\
                        q # p /\\ None \\in x\n\
             ====\n"
        );
        let (p, cfg) = load(name, &tla, cfg_src);
        let [init, next, inv] = std_roots(&p);
        let cert = symmetry_certificate_with_typed_groups_and_layout(&p, &cfg, &init, &next, CheckSpec::invariants_only(&[inv]), &groups)
            .unwrap_or_else(|| panic!("{name} must certify when every yielded set element is materialized"));
        assert!(cert.certificate.contains("namespace TlxOptimization.GeneratedEquivSymmetry"));
    }
}

#[test]
fn action_or_and_case_branch_joins_certify_and_refuse_unsound_controls() {
    let cfg_src = "CONSTANTS\n  Proc = {p1, p2}\nINIT Init\nNEXT Next\nINVARIANT Inv\n";
    let groups = [SymGroup::model(vec!["p1".into(), "p2".into()])];
    let raw_groups = vec![vec!["p1".into(), "p2".into()]];

    // 1. 3-branch CASE and 3-arm Or in Init + Next: disjunct 1 feeds a 3-branch CASE with
    //    an unreachable out-of-range arm (`x' = 99 /\ 0 = 1`) directly into `[i \in 0..2 |-> TRUE][x']`
    //    (requiring the unreachable arm to be skipped in `joined_primes`), while disjunct 2 exercises
    //    a distributed 3-arm Or with a trailing `x' <= 2` guard before the lookup.
    let case_and_or_tla = r#"---- MODULE CaseOrJoinCert ----
EXTENDS Naturals
CONSTANTS Proc
VARIABLES x, p
Init ==
  CASE TRUE -> (x = 0 /\ p \in Proc)
    [] FALSE -> (x = 1 /\ p \in Proc)
    [] OTHER -> (x = 2 /\ p \in Proc)
Next ==
  /\ ( ( (CASE x = 0 -> (x' = 99 /\ 0 = 1)
            [] x = 1 -> (x' = 2)
            [] OTHER -> (x' = 0 \/ x' = 1))
         /\ [i \in 0..2 |-> TRUE][x'] )
       \/ ( (x' = x + 1 \/ x' = 0 \/ x' = 1)
            /\ x' <= 2
            /\ [i \in 0..2 |-> TRUE][x'] ) )
  /\ p' \in Proc
Inv == x \in 0..2 /\ p \in Proc
====
"#;
    let (p, cfg) = load("CaseOrJoinCert", case_and_or_tla, cfg_src);
    let [init, next, inv] = std_roots(&p);
    let cert = symmetry_certificate_with_typed_groups_and_layout(&p, &cfg, &init, &next, CheckSpec::invariants_only(&[inv]), &groups)
        .expect("3-branch CASE + 3-arm Or with unreachable arm and guarded bound must certify");
    assert!(cert.certificate.contains("namespace TlxOptimization.GeneratedEquivSymmetry"));
    verify_lean("case-or-join-cert", &cert.certificate, SAFETY_THEOREMS);

    // 2. Partial Init with 3-branch CASE mixing post-assignment predicate mode and pre-assignment action mode.
    let partial_case_init = r#"---- MODULE PartialCaseInit ----
EXTENDS Naturals, Sequences
CONSTANTS Proc
VARIABLES x, s, p
Guard == p \in Proc \/ (CHOOSE n \in 1..2 : n > 2) = 1
Init ==
  CASE TRUE -> (p \in Proc /\ x = 0 /\ s = <<>> /\ Guard)
    [] FALSE -> (p \in Proc /\ Guard /\ x = 1 /\ s = <<>>)
    [] OTHER -> (p \in Proc /\ x = 2 /\ s = <<>> /\ Guard)
Next == UNCHANGED <<x, s, p>>
Inv == x \in 0..2 /\ p \in Proc
====
"#;
    let (p, cfg) = load("PartialCaseInit", partial_case_init, cfg_src);
    let [init, next, inv] = std_roots(&p);
    let partial_cert =
        partial_equiv_symmetry_certificate_with_spec(&p, &cfg, &init, &next, CheckSpec::invariants_only(&[inv]), &raw_groups)
            .expect("3-branch CASE partial Init must certify with per-arm InitEvalPlan");
    assert_eq!(
        partial_cert.matches("(Form.ofExpr (Expr.ofForm ").count(),
        2,
        "arms 1 and OTHER lower Guard as Predicate (2 wraps); arm 2 stays enumerative"
    );

    // 3. Negative controls: conflicting reachable primed bounds (0..3 vs 0..2 lookup),
    //    CASE without OTHER, and distributed 3-arm Or with an earlier invalid lookup.
    let bad_conflict = r#"---- MODULE CaseConflictReject ----
EXTENDS Naturals
CONSTANTS Proc
VARIABLES x, p
Init == x = 0 /\ p \in Proc
Next ==
  /\ (CASE x = 0 -> (x' = 0) [] x = 1 -> (x' = 1) [] OTHER -> (x' = 3))
  /\ [i \in 0..2 |-> TRUE][x']
  /\ p' \in Proc
Inv == x \in 0..3 /\ p \in Proc
====
"#;
    let (p, cfg) = load("CaseConflictReject", bad_conflict, cfg_src);
    let [init, next, inv] = std_roots(&p);
    assert!(
        symmetry_certificate_with_typed_groups_and_layout(&p, &cfg, &init, &next, CheckSpec::invariants_only(&[inv]), &groups).is_none(),
        "conflicting reachable primed bounds (x' = 3) must refuse 0..2 lookup"
    );

    let bad_no_other = r#"---- MODULE CaseNoOtherReject ----
EXTENDS Naturals
CONSTANTS Proc
VARIABLES x, p
Init == x = 0 /\ p \in Proc
Next == (CASE x = 0 -> (x' = 0 /\ p' \in Proc))
Inv == x = 0 /\ p \in Proc
====
"#;
    let (p, cfg) = load("CaseNoOtherReject", bad_no_other, cfg_src);
    let [init, next, inv] = std_roots(&p);
    assert!(
        symmetry_certificate_with_typed_groups_and_layout(&p, &cfg, &init, &next, CheckSpec::invariants_only(&[inv]), &groups).is_none(),
        "CASE without OTHER in Next must refuse"
    );

    let bad_dist_lookup = r#"---- MODULE DistOrLookupReject ----
EXTENDS Naturals
CONSTANTS Proc
VARIABLES x, p
Init == x = 0 /\ p \in Proc
Next ==
  /\ (x' = x + 1 \/ x' = 0 \/ x' = 1)
  /\ (\A q \in Proc : (q # p \/ x' <= 2) /\ [i \in 0..2 |-> TRUE][x'])
  /\ x' <= 2
  /\ p' \in Proc
Inv == x \in 0..2 /\ p \in Proc
====
"#;
    let (p, cfg) = load("DistOrLookupReject", bad_dist_lookup, cfg_src);
    let [init, next, inv] = std_roots(&p);
    assert!(
        symmetry_certificate_with_typed_groups_and_layout(&p, &cfg, &init, &next, CheckSpec::invariants_only(&[inv]), &groups).is_none(),
        "distributed 3-arm Or with trailing guard must NOT hide an earlier invalid lookup"
    );
}
