//! Regression and differential tests for record set-space membership
//! (`x \in [f1 : S1, ...]`) when a record arm shares a `Sym`-ordered prefix
//! of field names with a mismatching `RecordSet` (both constant
//! `LazySet::RecordSet` and HIR `H::RecordSet`).
//!
//! Covers:
//! 1. Zero-region, zero-boxed-node, zero-interpreter-node native lowering for
//!    tagged-record union invariants across equal and differing field counts,
//!    multi-field shared prefixes, and both `Sym` interning orders.
//! 2. Exact left-to-right short-circuit and comparability-error parity with
//!    `tlx-eval` before and after a field-name mismatch.
//! 3. Syntactic-perturbation invariance and full backend parity across
//!    `-interp`, IR closure executor, Cranelift JIT, C codegen, and
//!    `TLX_PARANOID=1`.

use std::sync::Arc;

use crate::support::{assert_all_tiers_agree, assert_explore_all_backends_and_paranoid as explore_all_backends_and_paranoid};
use tlx_compile::coverage::Coverage;
use tlx_layout::{Layout, Shape};
#[cfg(feature = "jit")]
use tlx_runtime::Model;
use tlx_runtime::Outcome;
use tlx_testkit::diff::{DiffReport, Harness};
use tlx_testkit::module;
use tlx_value::{Sym, Value};

fn assert_zero_boxed_and_zero_regions(h: &Harness, inv_names: &[&str]) {
    assert!(
        h.not_native().is_empty(),
        "expected all functions native, got: {:?}\nlayout: {:?}\n{}",
        h.not_native(),
        h.layout,
        inv_names.iter().map(|n| h.dump(n)).collect::<Vec<_>>().join("\n")
    );
    assert_eq!(
        h.native.mixed,
        0,
        "expected 0 host-region functions, got mixed={} (invariants={:?}):\n{}",
        h.native.mixed,
        h.native.mixed_invariants,
        inv_names.iter().map(|n| h.dump(n)).collect::<Vec<_>>().join("\n")
    );
    for name in inv_names {
        let mut found = false;
        for p in &h.invariants {
            if &*p.name == *name {
                found = true;
                let mut cov = Coverage::default();
                cov.expr(&p.body);
                assert!(cov.fully_typed(), "invariant {name} still has boxed={} interp={} nodes:\n{}", cov.boxed, cov.interp, h.dump(name));
            }
        }
        assert!(found, "invariant {name} not found in lowered invariants");
    }
}

/// Run `src`/`cfg` end-to-end through `-interp` and every compiled backend
/// (`ir`, `c`, `jit`) in both normal and `TLX_PARANOID=1` modes.
fn assert_explore_all_backends_and_paranoid(src: &str, cfg: &str, layout: &Arc<Layout>, label: &str, expected_outcome: Option<&Outcome>) {
    let interp = explore_all_backends_and_paranoid(src, cfg, layout, label);
    if let Some(want) = expected_outcome {
        assert_eq!(&interp.outcome, want, "{label}: unexpected interpreter outcome");
    }
}

// ---------------------------------------------------------------------------
// 1. Zero-region lowering for tagged-record unions (const + HIR + Sym orders)
// ---------------------------------------------------------------------------

#[test]
fn tagged_record_union_shared_prefixes_lower_with_zero_regions() {
    // Shared prefix fields (`rs_type`, `rs_bal`, `rs_src`) are interned BEFORE
    // arm-specific fields (`rs_acc`, `rs_val`, `rs_slot`, `rs_prev`, `rs_sig`),
    // mirroring MultiPaxos (`Messages`) and NanoBlockchain (`Block`) with equal
    // arity (3 vs 3, 4 vs 4) and multi-field shared prefixes of length 1, 2, 3.
    let src = module(
        "TaggedRecordUnionSharedPrefixes",
        r#"EXTENDS Naturals
Node == 1..2
Bal == 1..2
Big == 1..2000
M1 == [rs_type : {"Prepare"}, rs_bal : Bal, rs_acc : Node]
M2 == [rs_type : {"Accept"}, rs_bal : Bal, rs_val : 1..3]
M3 == [rs_type : {"Commit"}, rs_bal : Bal, rs_src : Node, rs_slot : 0..2]
M4 == [rs_type : {"Change"}, rs_bal : Bal, rs_src : Node, rs_prev : Node]
Message == M1 \cup M2 \cup M3 \cup M4
BigM1 == [rs_type : {"Prepare"}, rs_bal : Big, rs_acc : Big]
BigM2 == [rs_type : {"Accept"}, rs_bal : Big, rs_val : Big]
BigM3 == [rs_type : {"Commit"}, rs_bal : Big, rs_src : Big, rs_slot : Big]
BigM4 == [rs_type : {"Change"}, rs_bal : Big, rs_src : Big, rs_prev : Big]
VARIABLES msgs, cur
Init ==
    /\ msgs = {[rs_type |-> "Prepare", rs_bal |-> 1, rs_acc |-> 1]}
    /\ cur = [rs_type |-> "Prepare", rs_bal |-> 1, rs_acc |-> 1]
Next ==
    \/ \E m \in {
            [rs_type |-> "Prepare", rs_bal |-> 2, rs_acc |-> 2],
            [rs_type |-> "Accept", rs_bal |-> 1, rs_val |-> 2],
            [rs_type |-> "Commit", rs_bal |-> 1, rs_src |-> 1, rs_slot |-> 2],
            [rs_type |-> "Change", rs_bal |-> 2, rs_src |-> 2, rs_prev |-> 1]
        } :
        /\ msgs' = msgs \cup {m}
        /\ cur' = m
TypeOKConst == \A m \in msgs : m \in Message
TypeOKHir == \A m \in msgs : m \in BigM1 \/ m \in BigM2 \/ m \in BigM3 \/ m \in BigM4
TypeOKCur == cur \in Message /\ ~(cur \notin Message)
"#,
    );
    let cfg = "INIT Init\nNEXT Next\nINVARIANTS TypeOKConst TypeOKHir TypeOKCur\nCHECK_DEADLOCK FALSE\n";
    let h = Harness::new(&src, cfg);
    assert_zero_boxed_and_zero_regions(&h, &["TypeOKConst", "TypeOKHir", "TypeOKCur"]);
    assert_all_tiers_agree(&h, "tagged-record union shared prefixes", 64, false);
    assert_explore_all_backends_and_paranoid(&src, cfg, &h.layout, "tagged-record union shared prefixes", Some(&Outcome::Ok));
}

#[test]
fn tagged_record_union_mismatch_before_shared_fields_and_disjoint_tag_payloads() {
    // First spec: differing fields (`rev_d1..rev_d4`) are interned BEFORE shared
    // fields (`rev_tag`, `rev_bal`), so field-name mismatches occur at index 0.
    let reversed_src = module(
        "TaggedRecordReversedSymOrder",
        r#"EXTENDS Naturals
S1 == [rev_d1 : 1..2, rev_tag : {"A"}, rev_bal : 1..2]
S2 == [rev_d2 : 1..2, rev_tag : {"B"}, rev_bal : 1..2]
S3 == [rev_d3 : 1..2, rev_tag : {"C"}, rev_bal : 1..2]
S4 == [rev_d4 : 1..2, rev_tag : {"D"}, rev_bal : 1..2]
Msg == S1 \cup S2 \cup S3 \cup S4
VARIABLE msgs
Init == msgs = {[rev_d1 |-> 1, rev_tag |-> "A", rev_bal |-> 1]}
Next ==
    \E m \in {
        [rev_d2 |-> 2, rev_tag |-> "B", rev_bal |-> 2],
        [rev_d3 |-> 1, rev_tag |-> "C", rev_bal |-> 1],
        [rev_d4 |-> 2, rev_tag |-> "D", rev_bal |-> 2]
    } : msgs' = msgs \cup {m}
TypeOK == \A m \in msgs : m \in Msg
"#,
    );
    let reversed_cfg = "INIT Init\nNEXT Next\nINVARIANT TypeOK\nCHECK_DEADLOCK FALSE\n";
    let h_rev = Harness::new(&reversed_src, reversed_cfg);
    assert_zero_boxed_and_zero_regions(&h_rev, &["TypeOK"]);
    assert_all_tiers_agree(&h_rev, "reversed Sym order tagged records", 32, false);
    assert_explore_all_backends_and_paranoid(
        &reversed_src,
        reversed_cfg,
        &h_rev.layout,
        "reversed Sym order tagged records",
        Some(&Outcome::Ok),
    );

    // Second spec: disjoint tag field (`dt_tag`) sorts before a shared field
    // (`dt_payload`) whose runtime type differs between arms (Int vs Str),
    // both with mismatching trailing fields (`m1`) and identical field names
    // (`m2` tested against `SameFieldsStr \cup SameFieldsInt`). Statically
    // false `BitMember` on `dt_tag` short-circuits before `dt_payload` without error.
    let disjoint_src = module(
        "DisjointTagDifferentPayloadTypes",
        r#"EXTENDS Naturals
IntMsg == [dt_tag : {"int"}, dt_payload : 1..3, dt_left : 0..1]
StrMsg == [dt_tag : {"str"}, dt_payload : {"ok", "err"}, dt_right : 0..1]
SameFieldsInt == [dt_tag : {"int"}, dt_payload : 1..3]
SameFieldsStr == [dt_tag : {"str"}, dt_payload : {"ok", "err"}]
AllMsg == IntMsg \cup StrMsg
AllSame == SameFieldsStr \cup SameFieldsInt
VARIABLES m1, m2
Init ==
    /\ m1 = [dt_tag |-> "int", dt_payload |-> 1, dt_left |-> 0]
    /\ m2 = [dt_tag |-> "int", dt_payload |-> 2]
Next ==
    \/ /\ m1' = [dt_tag |-> "int", dt_payload |-> 2, dt_left |-> 1]
       /\ m2' = [dt_tag |-> "int", dt_payload |-> 3]
    \/ /\ m1' = [dt_tag |-> "str", dt_payload |-> "ok", dt_right |-> 0]
       /\ m2' = [dt_tag |-> "int", dt_payload |-> 1]
TypeOK == m1 \in AllMsg /\ m2 \in AllSame
"#,
    );
    let disjoint_cfg = "INIT Init\nNEXT Next\nINVARIANT TypeOK\nCHECK_DEADLOCK FALSE\n";
    let int_tag = Shape::Atom(Arc::from([Value::str("int")]));
    let str_tag = Shape::Atom(Arc::from([Value::str("str")]));
    let str_payload = Shape::Atom(Arc::from([Value::str("err"), Value::str("ok")]));
    let m1_shape = Shape::Union(Arc::from([
        Shape::Record(Arc::from([
            (Sym::new("dt_tag"), int_tag.clone()),
            (Sym::new("dt_payload"), Shape::Int { lo: 1, hi: 3 }),
            (Sym::new("dt_left"), Shape::Int { lo: 0, hi: 1 }),
        ])),
        Shape::Record(Arc::from([
            (Sym::new("dt_tag"), str_tag),
            (Sym::new("dt_payload"), str_payload),
            (Sym::new("dt_right"), Shape::Int { lo: 0, hi: 1 }),
        ])),
    ]));
    let m2_shape = Shape::Record(Arc::from([(Sym::new("dt_tag"), int_tag), (Sym::new("dt_payload"), Shape::Int { lo: 1, hi: 3 })]));
    let h_dis = Harness::with_shapes(&disjoint_src, disjoint_cfg, vec![m1_shape, m2_shape]);
    assert_zero_boxed_and_zero_regions(&h_dis, &["TypeOK"]);
    assert_all_tiers_agree(&h_dis, "disjoint tag with differently typed payload", 16, false);
    assert_explore_all_backends_and_paranoid(
        &disjoint_src,
        disjoint_cfg,
        &h_dis.layout,
        "disjoint tag different payload",
        Some(&Outcome::Ok),
    );
}

// ---------------------------------------------------------------------------
// 2. Short-circuit & comparability-error fidelity before/after mismatch
// ---------------------------------------------------------------------------

#[test]
fn earlier_field_comparability_error_preserved_before_name_mismatch() {
    // (a) Constant RecordSet with `Shape::Int` earlier field (`1 \in {"str"}`)
    //     before later field-name mismatch (`err_b1 != err_b2`).
    let const_int_src = module(
        "EarlierFieldIntErrorConst",
        r#"EXTENDS Naturals
VARIABLE r
Init == r = [err_a |-> 1, err_b1 |-> 2]
Next == UNCHANGED r
Inv == ~(r \in [err_a : {"str"}, err_b2 : {2}])
"#,
    );
    let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";
    let h_const_int = Harness::new(&const_int_src, cfg);
    assert_all_tiers_agree(&h_const_int, "const RecordSet earlier Int error", 5, true);

    // (b) HIR RecordSet (> -maxSetSize via `1..2000` fields) with incomparable
    //     earlier field (`1 \in {"str"}`) before later field-name mismatch.
    let hir_err_src = module(
        "EarlierFieldErrorHir",
        r#"EXTENDS Naturals
Big == 1..2000
VARIABLE r
Init == r = [herr_a |-> 1, herr_b |-> 2, herr_c1 |-> 3]
Next == UNCHANGED r
Inv == ~(r \in [herr_a : {"str"}, herr_b : Big, herr_c2 : Big])
"#,
    );
    let h_hir = Harness::new(&hir_err_src, cfg);
    assert_all_tiers_agree(&h_hir, "HIR RecordSet earlier error", 5, true);

    // (c) Mixed `Shape::Atom([T_1, "str", "other"])` earlier field lowers via
    //     in-IR `truth_error_table` before later field-name mismatch:
    //     - `"str"` / `"other"` must return FALSE (no error),
    //     - typed model value `T_1` must propagate the exact comparability error!
    let atom_err_src = module(
        "EarlierAtomErrorBeforeMismatch",
        r#"EXTENDS Naturals
CONSTANT T1
VARIABLE r
Init == r = [at_a |-> "str", at_b1 |-> 2]
Next == UNCHANGED r
Inv == ~(r \in [at_a : {"str"}, at_b2 : {2}])
"#,
    );
    let atom_cfg = "CONSTANT T1 = T_1\nINIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";
    let mut avals = vec![Value::model_value("T_1"), Value::str("other"), Value::str("str")];
    avals.sort();
    let rec_shape = Shape::Record(Arc::from([
        (Sym::new("at_a"), Shape::Atom(Arc::from(avals.clone()))),
        (Sym::new("at_b1"), Shape::Int { lo: 2, hi: 2 }),
    ]));
    let h_atom = Harness::with_shapes(&atom_err_src, atom_cfg, vec![rec_shape]);
    let mut report = DiffReport::default();
    for v in &avals {
        let rec = Value::record(vec![(Sym::new("at_a"), v.clone()), (Sym::new("at_b1"), Value::Int(2))]);
        h_atom.check_state(&[rec], &mut report);
    }
    report.assert_ok("mixed Atom earlier error before mismatch");
    let (ir, native) = report.tallies.get("invariant Inv").expect("Inv evaluated");
    assert_eq!(ir.wrong + native.wrong + ir.bailout + native.bailout, 0, "{}", report.render());
    assert_eq!(ir.agree, 2, "expected 2 non-error states to agree:\n{}", report.render());
    assert_eq!(native.agree, 2, "expected 2 non-error states to agree natively:\n{}", report.render());
    assert_eq!(ir.both_fail, 1, "expected 1 incomparable state to error:\n{}", report.render());
    assert_eq!(native.both_fail, 1, "expected 1 incomparable state to error natively:\n{}", report.render());

    // (d) 4-field guarded error before mismatch:
    //     `[g_a, g_mid, g_tot, g_tail1]` vs `[g_a : {"yes"}, g_mid : {"str"}, g_tot : 1..2, g_tail2 : {1}]`
    //     - `g_a = "no", g_mid = T_1` MUST short-circuit to FALSE without error!
    //     - `g_a = "yes", g_mid = T_1` MUST raise comparability error!
    //     - `g_a = "yes", g_mid = "str"` evaluates `g_a`, `g_mid`, drops trailing
    //       total `g_tot`, and returns FALSE!
    let guarded_src = module(
        "GuardedPrefixErrorBeforeMismatch",
        r#"EXTENDS Naturals
CONSTANT T1
VARIABLE r
Init == r = [g_a |-> "no", g_mid |-> "str", g_tot |-> 1, g_tail1 |-> 1]
Next == UNCHANGED r
Inv == ~(r \in [g_a : {"yes"}, g_mid : {"str"}, g_tot : 1..2, g_tail2 : {1}])
"#,
    );
    let mut g_vals = vec![Value::str("no"), Value::str("yes")];
    g_vals.sort();
    let mut mid_vals = vec![Value::model_value("T_1"), Value::str("str")];
    mid_vals.sort();
    let guarded_shape = Shape::Record(Arc::from([
        (Sym::new("g_a"), Shape::Atom(Arc::from(g_vals.clone()))),
        (Sym::new("g_mid"), Shape::Atom(Arc::from(mid_vals.clone()))),
        (Sym::new("g_tot"), Shape::Int { lo: 1, hi: 2 }),
        (Sym::new("g_tail1"), Shape::Int { lo: 1, hi: 1 }),
    ]));
    let h_guarded = Harness::with_shapes(&guarded_src, atom_cfg, vec![guarded_shape]);
    let mut g_report = DiffReport::default();
    for ga in &g_vals {
        for gm in &mid_vals {
            let rec = Value::record(vec![
                (Sym::new("g_a"), ga.clone()),
                (Sym::new("g_mid"), gm.clone()),
                (Sym::new("g_tot"), Value::Int(1)),
                (Sym::new("g_tail1"), Value::Int(1)),
            ]);
            h_guarded.check_state(&[rec], &mut g_report);
        }
    }
    g_report.assert_ok("4-field guarded error before mismatch");
    let (gir, gnat) = g_report.tallies.get("invariant Inv").expect("Inv evaluated");
    assert_eq!(gir.wrong + gnat.wrong + gir.bailout + gnat.bailout, 0, "{}", g_report.render());
    assert_eq!(gir.agree, 3, "3 states must succeed without error:\n{}", g_report.render());
    assert_eq!(gnat.agree, 3, "3 states must succeed natively:\n{}", g_report.render());
    assert_eq!(gir.both_fail, 1, "only (yes, T_1) must fail:\n{}", g_report.render());
    assert_eq!(gnat.both_fail, 1, "only (yes, T_1) must fail natively:\n{}", g_report.render());
    #[cfg(feature = "jit")]
    if let Some(c_lib) = &h_guarded.lib {
        let verified = tlx_compile::verify::Program::new(
            &h_guarded.typing,
            h_guarded.init.as_ref(),
            &h_guarded.actions,
            &h_guarded.invariants,
            &h_guarded.aprops,
        )
        .expect("verified IR for JIT");
        let jit = tlx_compile::jit::library(&verified, None, None, h_guarded.base.action_names(), h_guarded.base.invariant_names())
            .expect("Cranelift JIT builds");
        for ga in &g_vals {
            for gm in &mid_vals {
                let rec = Value::record(vec![
                    (Sym::new("g_a"), ga.clone()),
                    (Sym::new("g_mid"), gm.clone()),
                    (Sym::new("g_tot"), Value::Int(1)),
                    (Sym::new("g_tail1"), Value::Int(1)),
                ]);
                let enc_s = h_guarded.encode(&[rec]).expect("state fits layout");
                assert_eq!(c_lib.invariant_raw(&enc_s, 0), jit.lib.invariant_raw(&enc_s, 0), "C vs JIT mismatch for ({ga}, {gm})");
            }
        }
    }

    // (e) Cup of RecordSets: first arm raises earlier-field error before
    //     mismatch while second arm would match — error MUST propagate.
    let cup_err_src = module(
        "CupFirstArmEarlierErrorPropagates",
        r#"EXTENDS Naturals
VARIABLE r
Init == r = [ce_a |-> 1, ce_b |-> 2]
Next == UNCHANGED r
Inv == r \in ([ce_a : {"str"}, ce_c : {2}] \cup [ce_a : {1}, ce_b : {2}])
"#,
    );
    let h_cup_err = Harness::new(&cup_err_src, cfg);
    assert_all_tiers_agree(&h_cup_err, "Cup first arm earlier-field error propagates", 5, true);
}

#[test]
fn earlier_name_mismatch_short_circuits_past_later_incomparable_field() {
    // Field names `sc_pref`, `sc_b`, `sc_c` are interned BEFORE `sc_z`, so
    // `sc_b != sc_c` short-circuits past `2 \in {"str"}` on `sc_z` for both:
    // - mismatch at index 0 (`sc_b != sc_c` before `sc_z`)
    // - mismatch at index 1 after matching prefix (`sc_pref` matches, `sc_b != sc_c` before `sc_z`)
    // across both constant `LazySet::RecordSet` and HIR `H::RecordSet` (`> -maxSetSize`).
    let src = module(
        "MismatchShortCircuitsLaterIncomparable",
        r#"EXTENDS Naturals
Big == 1..2000
VARIABLES r0, r1
Init ==
    /\ r0 = [sc_b |-> 1, sc_z |-> 2]
    /\ r1 = [sc_pref |-> "ok", sc_b |-> 1, sc_z |-> 2]
Next ==
    /\ r0' = [sc_b |-> 1, sc_z |-> 2]
    /\ r1' = [sc_pref |-> "ok", sc_b |-> 1, sc_z |-> 2]
InvConstIdx0 == ~(r0 \in [sc_c : {1}, sc_z : {"str"}])
InvConstIdx1 == ~(r1 \in [sc_pref : {"ok"}, sc_c : {1}, sc_z : {"str"}])
InvHirIdx0 == ~(r0 \in [sc_c : Big, sc_z : {"str"}, sc_extra_bad : Big] \/ r0 \in [sc_c : Big, sc_z : {"str"}])
InvHirIdx1 == ~(r1 \in [sc_pref : {"ok"}, sc_c : Big, sc_z : {"str"}])
"#,
    );
    let cfg = "INIT Init\nNEXT Next\nINVARIANTS InvConstIdx0 InvConstIdx1 InvHirIdx0 InvHirIdx1\nCHECK_DEADLOCK FALSE\n";
    let h = Harness::new(&src, cfg);
    assert_zero_boxed_and_zero_regions(&h, &["InvConstIdx0", "InvConstIdx1", "InvHirIdx0", "InvHirIdx1"]);
    assert_all_tiers_agree(&h, "mismatch short-circuits past later incomparable field", 10, false);
    assert_explore_all_backends_and_paranoid(&src, cfg, &h.layout, "mismatch short-circuits later incomparable", Some(&Outcome::Ok));
}

// ---------------------------------------------------------------------------
// 3. Syntactic-perturbation invariance & multi-backend paranoid parity
// ---------------------------------------------------------------------------

#[test]
fn syntactic_perturbations_nested_unions_and_violation_parity() {
    // Perturbations:
    // - Renamed tag fields (`kind`, `zz_tag`)
    // - 2 vs 4 shared fields before the mismatching field
    // - Nested record-set unions (`hdr \in HdrA \cup HdrB`)
    // - `\in` vs `\notin`
    // - Both passing invariant and deliberate invariant violation
    let pass_src = module(
        "RecordSetPerturbationsPass",
        r#"EXTENDS Naturals
HdrA == [kind : {"h1"}, h_a : 1..2]
HdrB == [kind : {"h2"}, h_b : 1..2]
Hdr == HdrA \cup HdrB
P1 == [zz_tag : {"p1"}, f1 : 1..2, f2 : 1..2, f3 : 1..2, p_x : 1..2]
P2 == [zz_tag : {"p2"}, f1 : 1..2, f2 : 1..2, f3 : 1..2, p_y : 1..2]
P3 == [zz_tag : {"p3"}, f1 : 1..2, p_z : 1..2]
Packet == P1 \cup P2 \cup P3
Wrapped == [hdr : Hdr, pkt : Packet]
VARIABLES pkts, wrap
Init ==
    /\ pkts = {[zz_tag |-> "p1", f1 |-> 1, f2 |-> 1, f3 |-> 1, p_x |-> 1]}
    /\ wrap = [hdr |-> [kind |-> "h1", h_a |-> 1], pkt |-> [zz_tag |-> "p1", f1 |-> 1, f2 |-> 1, f3 |-> 1, p_x |-> 1]]
Next ==
    \E p \in {
        [zz_tag |-> "p1", f1 |-> 2, f2 |-> 1, f3 |-> 2, p_x |-> 2],
        [zz_tag |-> "p2", f1 |-> 1, f2 |-> 2, f3 |-> 1, p_y |-> 1],
        [zz_tag |-> "p3", f1 |-> 2, p_z |-> 2]
    },
       hd \in {[kind |-> "h1", h_a |-> 2], [kind |-> "h2", h_b |-> 1]} :
        /\ pkts' = pkts \cup {p}
        /\ wrap' = [hdr |-> hd, pkt |-> p]
InvAll == \A p \in pkts : p \in Packet
InvNotIn == ~(\E p \in pkts : p \notin Packet)
InvNested == wrap \in Wrapped
"#,
    );
    let pass_cfg = "INIT Init\nNEXT Next\nINVARIANTS InvAll InvNotIn InvNested\nCHECK_DEADLOCK FALSE\n";
    let h_pass = Harness::new(&pass_src, pass_cfg);
    assert_zero_boxed_and_zero_regions(&h_pass, &["InvAll", "InvNotIn", "InvNested"]);
    assert_all_tiers_agree(&h_pass, "syntactic perturbations nested record unions", 64, false);
    assert_explore_all_backends_and_paranoid(&pass_src, pass_cfg, &h_pass.layout, "syntactic perturbations pass", Some(&Outcome::Ok));

    // Deliberate violation: `bad` record has matching prefix `zz_tag = "p1"`
    // and equal arity 5, but wrong trailing field name (`p_bad`) -> must fail
    // `InvAll` identically across interpreter, IR, C, JIT, and `TLX_PARANOID=1`.
    let fail_src = module(
        "RecordSetPerturbationsFail",
        r#"EXTENDS Naturals
Q1 == [v_tag : {"q1"}, v_f1 : 1..2, v_x : 1..2]
Q2 == [v_tag : {"q2"}, v_f1 : 1..2, v_y : 1..2]
QSet == Q1 \cup Q2
VARIABLE cur
Init == cur = [v_tag |-> "q1", v_f1 |-> 1, v_x |-> 1]
Next ==
    cur' \in {
        [v_tag |-> "q2", v_f1 |-> 2, v_y |-> 2],
        [v_tag |-> "q1", v_f1 |-> 1, v_bad |-> 1]
    }
Inv == cur \in QSet
"#,
    );
    let fail_cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";
    let h_fail = Harness::new(&fail_src, fail_cfg);
    assert_zero_boxed_and_zero_regions(&h_fail, &["Inv"]);
    assert_all_tiers_agree(&h_fail, "record-set mismatch violation", 16, false);
    assert_explore_all_backends_and_paranoid(
        &fail_src,
        fail_cfg,
        &h_fail.layout,
        "record-set mismatch violation",
        Some(&Outcome::InvariantViolated("Inv".into())),
    );
}

#[test]
fn non_set_space_operands_match_interp_across_all_backends_and_paranoid() {
    use tlx_compile::ir::ExprKind;
    use tlx_compile::lower::Lowerer;
    use tlx_compile::types::Typing;
    use tlx_testkit::spec;

    // 1. Non-set constant and dynamic/operator-wrapped operands in HIR set spaces
    //    must be rejected by `set_space_construct_infallible`, `prepare_space_operand`,
    //    `member_fn_set_hir`, and `map_domain_eq_hir` (falling back to runtime `In`
    //    instead of lowering structurally), while matching `-interp` across IR, JIT,
    //    C, and `TLX_PARANOID=1`.
    let error_cases: &[(&str, &str)] = &[
        ("seq non-set elem match", "s \\in Seq(42)"),
        ("seq non-set op-wrapped", "s \\in Seq(BadConst)"),
        ("seq non-set dynamic", "s \\in Seq(n)"),
        ("record set non-set field match", "r \\in [a : 42, b : {n}]"),
        ("record set non-set dynamic field", "r \\in [a : n, b : {n}]"),
        ("times non-set component match", "t \\in ({1} \\X 42)"),
        ("times non-set dynamic component", "t \\in ({1, n} \\X 42)"),
        ("subset record set non-set member", "sr \\in SUBSET [a : 42, b : {n}]"),
        ("fn set non-set const domain on record", "r \\in [42 -> {n}]"),
        ("fn set non-set const domain on map", "m \\in [42 -> {n}]"),
        ("fn set non-set const domain on seq", "s \\in [42 -> {n}]"),
        ("fn set non-set const domain on tuple", "t \\in [42 -> {n}]"),
        ("fn set non-set const range on map", "m \\in [{1} -> 42]"),
        ("fn set non-set op-wrapped domain on map", "m \\in [BadConst -> {n}]"),
        ("fn set non-set dynamic domain on map", "m \\in [n -> {n}]"),
    ];

    for &(label, inv_expr) in error_cases {
        let src = module(
            "NonSetSpaceErrors",
            &format!(
                r#"EXTENDS Integers, Sequences, TLC
BadConst == 42
VARIABLES n, s, r, t, sr, m
Init ==
    /\ n = 42
    /\ s = <<1>>
    /\ r = [a |-> 1, b |-> 42]
    /\ t = <<1, 2>>
    /\ sr = {{[a |-> 1, b |-> 42]}}
    /\ m = (1 :> 42)
Next == UNCHANGED <<n, s, r, t, sr, m>>
Inv == {inv_expr}
"#
            ),
        );
        let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";
        let h = Harness::new(&src, cfg);
        let rep = explore_all_backends_and_paranoid(&src, cfg, &h.layout, label);
        assert!(matches!(rep.outcome, Outcome::Error(_)), "{label}: expected runtime error, got {:?}", rep.outcome);
    }

    // 2. Non-set operands in short-circuiting positions (`<<>> \in Seq(42)`,
    //    `[a |-> 1] \in [z : 42]`, `<<1>> \in ({1} \X 42)`, `{} \in SUBSET [z : 42]`,
    //    and HIR dynamic-sibling variants) must also agree identically with `-interp`
    //    across IR, JIT, C, and `TLX_PARANOID=1`, AND HIR `member_space_hir` must
    //    decline structural decomposition whenever any operand is a non-set constant.
    let hir_decline_src = module(
        "NonSetSpaceHirDecline",
        r#"EXTENDS Integers, Sequences, TLC
BadConst == 42
VARIABLES n, s, r, t, sr, m
Init ==
    /\ n = 1
    /\ s = <<>>
    /\ r = [a |-> 1]
    /\ t = <<1>>
    /\ sr = {}
    /\ m = (1 :> 1)
Next == UNCHANGED <<n, s, r, t, sr, m>>
InvSeqEmpty == s \in Seq(42)
InvRecMismatch == ~(r \in [z : 42])
InvRecHirMismatch == ~(r \in [z : 42, k : {n}])
InvTimesLenMismatch == ~(t \in ({1} \X 42))
InvTimesHirLenMismatch == ~(t \in ({n} \X 42))
InvSubsetEmpty == sr \in SUBSET [z : 42]
InvSubsetHirEmpty == sr \in SUBSET [z : 42, k : {n}]
InvRecHirRaw == r \in [z : 42, k : {n}]
InvTimesHirRaw == t \in ({n} \X 42)
InvFnSetHirMap == m \in [42 -> {n}]
InvFnSetHirMapRange == m \in [{n} -> BadConst]
"#,
    );
    let hir_decline_cfg = "INIT Init\nNEXT Next\n\
INVARIANTS InvSeqEmpty InvRecMismatch InvRecHirMismatch InvTimesLenMismatch \
InvTimesHirLenMismatch InvSubsetEmpty InvSubsetHirEmpty\n\
CHECK_DEADLOCK FALSE\n";
    let h = Harness::new(&hir_decline_src, hir_decline_cfg);
    let rep = explore_all_backends_and_paranoid(&hir_decline_src, hir_decline_cfg, &h.layout, "non-set space short-circuit parity");
    assert_eq!(rep.outcome, Outcome::Ok);

    // Verify `member_space_hir` declines HIR spaces with non-set constant operands
    // (does not emit `Const(Bool(_))` via structural short-circuit).
    let base = Arc::new(spec::load(
        &hir_decline_src,
        "INIT Init\nNEXT Next\nINVARIANTS InvRecHirRaw InvTimesHirRaw InvSubsetHirEmpty InvFnSetHirMap InvFnSetHirMapRange\nCHECK_DEADLOCK FALSE\n",
    ));
    let mut lw = Lowerer::with_typing(&base.ip, Typing::new(h.layout.clone()));
    for (e, n) in base.invariant_exprs().iter().zip(base.invariant_names()) {
        let p = lw.lower_pred(n, e);
        assert!(
            !matches!(&*p.body.kind, ExprKind::Const(Value::Bool(_))),
            "{n}: HIR set space with non-set constant operand must fall back instead of constant-folding to {:?}",
            p.body
        );
    }
}
