//! End-to-end Lean-verified symmetry certification tests for affine
//! `Cardinality(S)` quorum guards and `UNION` over indexed set families
//! (`UNION {F(x) : x \in D}`) in `TotalityChecker`.

use super::{load_with_cfg as load, std_roots, symmetry_certificate_with_typed_groups_and_layout, verify_lean, SAFETY_THEOREMS};
use tlx_sema::optimize::{CheckSpec, SymGroup};

fn disksynod_shaped_spec(proc_set: &str, guard_expr: &str, union_dom: &str, extremum_op: &str) -> String {
    format!(
        r#"---- MODULE DiskSynodCardUnion ----
EXTENDS Naturals, FiniteSets
CONSTANTS Disk, OtherDisk, N
VARIABLES blocksRead, active, chosenBal
Proc == {proc_set}
hasRead(p, d, q) == \E br \in blocksRead[p][d] : br.proc = q
Active(d) == active[d]
UnrelatedPred(d) == active[d]
allBlocksRead(p) == {{br.block : br \in UNION {{blocksRead[p][d] : d \in {union_dom}}}}}
Init ==
  /\ blocksRead = [p \in Proc |-> [d \in Disk |-> {{}}]]
  /\ active = [d \in Disk |-> FALSE]
  /\ chosenBal = [p \in Proc |-> 0]
ReadDisk(p, d, b) ==
  /\ blocksRead' = [blocksRead EXCEPT ![p][d] = @ \cup {{[proc |-> p, block |-> [bal |-> b]]}}]
  /\ active' = [active EXCEPT ![d] = TRUE]
  /\ chosenBal' = chosenBal
EndPhase0(p) ==
  /\ {guard_expr}
  /\ LET r == CHOOSE r \in allBlocksRead(p) : \A s \in allBlocksRead(p) : r.bal {extremum_op} s.bal
     IN chosenBal' = [chosenBal EXCEPT ![p] = r.bal]
  /\ UNCHANGED <<blocksRead, active>>
Next == (\E p \in Proc, d \in Disk, b \in 0..2 : ReadDisk(p, d, b)) \/ (\E p \in Proc : EndPhase0(p))
Inv == \A p \in Proc : chosenBal[p] \in 0..2
====
"#
    )
}

const CFG_SRC: &str = "CONSTANTS\n  Disk = {d1, d2, d3}\n  OtherDisk = {d1, d2}\n  N = 3\nINIT Init\nNEXT Next\nINVARIANT Inv\n";

fn disk_group() -> [SymGroup; 1] {
    [SymGroup::model(vec!["d1".into(), "d2".into(), "d3".into()])]
}

#[test]
fn disksynod_quorum_union_choose_certifies_and_verifies_in_lean() {
    let tla = disksynod_shaped_spec("1..2", "Cardinality({d \\in Disk : hasRead(p, d, p)}) * 2 > N", "Disk", ">=");
    let (p, cfg) = load("DiskSynodCardUnion", &tla, CFG_SRC);
    let [init, next, inv] = std_roots(&p);
    let groups = disk_group();
    let certified = symmetry_certificate_with_typed_groups_and_layout(&p, &cfg, &init, &next, CheckSpec::invariants_only(&[inv]), &groups)
        .expect("DiskSynod-shaped affine Cardinality + UNION CHOOSE must certify Permutations(Disk)");
    assert!(certified.certificate.contains("namespace TlxOptimization.GeneratedEquivSymmetry"));
    verify_lean("disksynod-card-union-choose", &certified.certificate, SAFETY_THEOREMS);
}

#[test]
fn disksynod_quorum_union_syntactic_perturbations_certify() {
    let cases = [
        ("2 * Card(S) > N", "1..2", "2 * Cardinality({d \\in Disk : hasRead(p, d, p)}) > N", ">="),
        ("N < Card(S) * 2", "1..2", "N < Cardinality({d \\in Disk : hasRead(p, d, p)}) * 2", ">="),
        ("2 * Card(S) >= N + 1", "1..2", "2 * Cardinality({d \\in Disk : hasRead(p, d, p)}) >= N + 1", ">="),
        ("Card(S) * 3 - 1 >= 2 * N", "1..2", "Cardinality({d \\in Disk : hasRead(p, d, p)}) * 3 - 1 >= 2 * N", ">="),
        ("existential guard", "1..2", "\\E d \\in Disk : hasRead(p, d, p)", ">="),
        ("nested filtered subset", "1..2", "Cardinality({d \\in {x \\in Disk : Active(x)} : hasRead(p, d, p)}) * 2 > N", ">="),
        ("0..n-1 indexing and <= extremum", "0..1", "Cardinality({d \\in Disk : hasRead(p, d, p)}) * 2 > N", "<="),
        ("negated le quorum", "0..1", "~(Cardinality({d \\in Disk : hasRead(p, d, p)}) * 2 <= N)", ">="),
        ("nonzero affine disequality", "1..2", "Cardinality({d \\in Disk : hasRead(p, d, p)}) * 2 # 0", ">="),
        ("decreasing affine bound", "1..2", "10 - Cardinality({d \\in Disk : hasRead(p, d, p)}) < 10", ">="),
        ("interval-bounded Card(Disk) rhs", "1..2", "Cardinality({d \\in Disk : hasRead(p, d, p)}) * 2 > Cardinality(Disk)", ">="),
    ];
    let groups = disk_group();
    for (label, proc_set, guard_expr, extremum_op) in cases {
        let tla = disksynod_shaped_spec(proc_set, guard_expr, "Disk", extremum_op);
        let (p, cfg) = load("DiskSynodCardUnion", &tla, CFG_SRC);
        let [init, next, inv] = std_roots(&p);
        let certified =
            symmetry_certificate_with_typed_groups_and_layout(&p, &cfg, &init, &next, CheckSpec::invariants_only(&[inv]), &groups);
        assert!(certified.is_some(), "syntactic perturbation `{label}` must certify EquivSymCertificate");
    }
}

#[test]
fn disksynod_quorum_union_negative_soundness_mutations_rejected() {
    let cases = [
        ("Card(S) * 2 >= 0 allows empty S", "Cardinality({d \\in Disk : hasRead(p, d, p)}) * 2 >= 0", "Disk"),
        ("10 - Card(S) > 3 allows empty S", "10 - Cardinality({d \\in Disk : hasRead(p, d, p)}) > 3", "Disk"),
        ("UnrelatedPred does not prove blocksRead non-empty", "Cardinality({d \\in Disk : UnrelatedPred(d)}) * 2 > N", "Disk"),
        ("domain mismatch Disk vs OtherDisk", "Cardinality({d \\in Disk : hasRead(p, d, p)}) * 2 > N", "OtherDisk"),
    ];
    let groups = disk_group();
    for (label, guard_expr, union_dom) in cases {
        let tla = disksynod_shaped_spec("1..2", guard_expr, union_dom, ">=");
        let (p, cfg) = load("DiskSynodCardUnion", &tla, CFG_SRC);
        let [init, next, inv] = std_roots(&p);
        let certified =
            symmetry_certificate_with_typed_groups_and_layout(&p, &cfg, &init, &next, CheckSpec::invariants_only(&[inv]), &groups);
        assert!(certified.is_none(), "negative soundness mutation `{label}` must reject EquivSymCertificate");
    }
}

#[test]
fn set_filter_and_union_structural_nonempty_cases_certify_and_reject_unsound() {
    let cfg_src = "CONSTANTS\n  Disk = {d1, d2}\nINIT Init\nNEXT Next\nINVARIANT Inv\n";
    let groups = [SymGroup::model(vec!["d1".into(), "d2".into()])];

    let key_free_tla = r#"---- MODULE KeyFreeUnionFilter ----
EXTENDS Naturals, FiniteSets
CONSTANTS Disk
VARIABLES buckets, chosen
Init == buckets = [d \in Disk |-> {0}] /\ chosen = 0
UncondUnion ==
  /\ buckets' = buckets
  /\ chosen' = CHOOSE v \in UNION {buckets[d] \cup {0} : d \in Disk} : \A w \in UNION {buckets[d] \cup {0} : d \in Disk} : v >= w
CupUnion ==
  /\ buckets' = buckets
  /\ chosen' = CHOOSE v \in UNION ({} \cup {{1}}) : \A w \in UNION ({} \cup {{1}}) : v >= w
FilterWitness ==
  /\ \E v \in 0..1 : \E d \in Disk : v \in buckets[d]
  /\ buckets' = buckets
  /\ chosen' = CHOOSE v \in {x \in 0..1 : \E d \in Disk : x \in buckets[d]} : TRUE
MemberWitness ==
  /\ \E d \in {x \in Disk : buckets[x] # {}} :
       /\ buckets' = buckets
       /\ chosen' = CHOOSE v \in UNION {buckets[k] : k \in Disk} : \A w \in UNION {buckets[k] : k \in Disk} : v >= w
Next == UncondUnion \/ CupUnion \/ FilterWitness \/ MemberWitness
Inv == chosen \in 0..1
====
"#;
    let (p, cfg) = load("KeyFreeUnionFilter", key_free_tla, cfg_src);
    let [init, next, inv] = std_roots(&p);
    let certified = symmetry_certificate_with_typed_groups_and_layout(&p, &cfg, &init, &next, CheckSpec::invariants_only(&[inv]), &groups)
        .expect("unconditional UNION, Cup UNION, existential SetFilter, and proven-member UNION must certify");
    verify_lean("key-free-union-filter", &certified.certificate, SAFETY_THEOREMS);

    // Negative control: unguarded SetFilter CHOOSE over potentially empty filtered set must reject.
    let unguarded_filter_tla = r#"---- MODULE UnguardedFilter ----
EXTENDS Naturals, FiniteSets
CONSTANTS Disk
VARIABLES buckets, chosen
Init == buckets = [d \in Disk |-> {}] /\ chosen = 0
Next ==
  /\ buckets' = buckets
  /\ chosen' = CHOOSE v \in {x \in 0..1 : \E d \in Disk : x \in buckets[d]} : TRUE
Inv == chosen \in 0..1
====
"#;
    let (p, cfg) = load("UnguardedFilter", unguarded_filter_tla, cfg_src);
    let [init, next, inv] = std_roots(&p);
    let rejected = symmetry_certificate_with_typed_groups_and_layout(&p, &cfg, &init, &next, CheckSpec::invariants_only(&[inv]), &groups);
    assert!(rejected.is_none(), "unguarded SetFilter CHOOSE must reject EquivSymCertificate");
}

#[test]
fn prime_capture_in_union_body_and_filter_pred_rejected() {
    let cfg_src = "CONSTANTS\n  Disk = {d1, d2}\nINIT Init\nNEXT Next\nINVARIANT Inv\n";
    let groups = [SymGroup::model(vec!["d1".into(), "d2".into()])];

    // Map body with nested prime `(buckets[k])'` vs equivalent `buckets'[k]`:
    // `i = 0`, `i' = 1`, `buckets'[0] = {}`, `buckets'[1] = {1}`; substituting `i` under
    // prime would falsely conflate `(buckets[k])'` with `buckets'[i']`.
    for (label, body_expr) in [("primed_map_body", "(buckets[k])'"), ("primed_func_app_body", "buckets'[k]")] {
        let tla = format!(
            r#"---- MODULE PrimeMemberBody ----
EXTENDS Naturals
CONSTANT Disk
VARIABLES i, buckets, chosen, active
Init == i = 0 /\ chosen = 0 /\ buckets = [j \in 0..1 |-> IF j = 0 THEN {{}} ELSE {{1}}] /\ active = [d \in Disk |-> FALSE]
Next ==
  /\ i \in {{0}}
  /\ i' = 1
  /\ active' = active
  /\ buckets' = buckets
  /\ buckets'[i'] # {{}}
  /\ chosen' = CHOOSE v \in UNION {{{body_expr} : k \in {{0}}}} : TRUE
Inv == chosen \in 0..1
====
"#
        );
        let (p, cfg) = load("PrimeMemberBody", &tla, cfg_src);
        let [init, next, inv] = std_roots(&p);
        let certified =
            symmetry_certificate_with_typed_groups_and_layout(&p, &cfg, &init, &next, CheckSpec::invariants_only(&[inv]), &groups);
        assert!(certified.is_none(), "prime-capture map body `{label}` must reject EquivSymCertificate");
    }

    // Filter predicate with nested prime `(flag[x])'` vs equivalent `flag'[x]`:
    // `i = 0`, `i' = 1`, `flag'[0] = TRUE`, `flag'[1] = FALSE`; substituting `i` under
    // prime into `(flag[x])'` would falsely derive `flag'[i']` and contradict `~flag'[i']`.
    for (label, pred_expr) in [("primed_filter_pred", "(flag[x])'"), ("primed_func_app_filter_pred", "flag'[x]")] {
        let tla = format!(
            r#"---- MODULE PrimeMemberFilter ----
EXTENDS Naturals
CONSTANT Disk
VARIABLES i, flag, buckets, chosen, active
Init ==
  /\ i = 0
  /\ flag = [j \in 0..1 |-> j = 0]
  /\ buckets = [j \in 0..1 |-> {{}}]
  /\ chosen = 0
  /\ active = [d \in Disk |-> FALSE]
Next ==
  /\ i \in {{x \in {{0}} : {pred_expr}}}
  /\ i' = 1
  /\ flag' = flag
  /\ buckets' = buckets
  /\ active' = active
  /\ ~flag'[i']
  /\ chosen' = CHOOSE v \in UNION {{buckets[k] : k \in {{0}}}} : TRUE
Inv == chosen \in 0..1
====
"#
        );
        let (p, cfg) = load("PrimeMemberFilter", &tla, cfg_src);
        let [init, next, inv] = std_roots(&p);
        let certified =
            symmetry_certificate_with_typed_groups_and_layout(&p, &cfg, &init, &next, CheckSpec::invariants_only(&[inv]), &groups);
        assert!(certified.is_none(), "prime-capture filter pred `{label}` must reject EquivSymCertificate");
    }
}
