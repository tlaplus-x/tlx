//! Applicability is proved from transfers, never assumed from TypeOK.
use super::{load_single, std_roots};
use tlx_front::cfg::parse_cfg;
use tlx_sema::optimize::{age_projection_with_spec, CheckSpec};

const BODY: &str = r#"
VARIABLE clock, records, h
Empty == [status |-> "empty", payload |-> ""]
Init == /\ clock = 0 /\ records = [k \in {1, 2} |-> Empty] /\ h = <<>>
Tick == /\ clock' = clock + 1 /\ UNCHANGED <<records, h>>
Put == \E k \in {1, 2}:
         /\ records' = [records EXCEPT ![k] = [created |-> clock, payload |-> "x"]]
         /\ h' = Append(h, "put") /\ UNCHANGED clock
Drop == \E k \in {1, 2}:
          /\ records[k] # Empty /\ records[k].created + 2 <= clock
          /\ records' = [records EXCEPT ![k] = Empty]
          /\ h' = Append(h, "drop") /\ UNCHANGED clock
Next == Tick \/ Put \/ Drop
Inv == /\ clock \in Nat
       /\ records \in [{1, 2} -> [created: Nat, payload: {"x"}] \cup {Empty}]
       /\ h \in Seq({"put", "drop"})
"#;

fn projection(body: &str) -> Vec<String> {
    let p = load_single("Age", &format!("---- MODULE Age ----\nEXTENDS Integers, Sequences\n{body}\n====\n"));
    let roots = std_roots(&p);
    age_projection_with_spec(
        &p,
        &parse_cfg("INIT Init\nNEXT Next\nINVARIANT Inv\n").unwrap(),
        &roots[0],
        &roots[1],
        CheckSpec::invariants_only(&roots[2..]),
    )
    .map(|p| {
        assert!(p.certificate.contains("GeneratedAge"));
        p.fields
    })
    .unwrap_or_default()
}

#[test]
fn infers_certified_age_and_history_composition() {
    assert_eq!(projection(BODY), ["records.created.age<=2", "clock.logical-clock", "h.history"]);
    let renamed = BODY.replace("clock", "epoch").replace("created", "born").replace("records", "slots");
    assert_eq!(projection(&renamed), ["slots.born.age<=2", "epoch.logical-clock", "h.history"]);
}

#[test]
fn preserves_strict_and_exact_thresholds_in_both_directions() {
    for (comparison, cap) in [("<= clock", 2), ("< clock", 3), (">= clock", 3), ("> clock", 2), ("= clock", 3), ("# clock", 3)] {
        let body = BODY.replace("<= clock", comparison);
        assert!(projection(&body).contains(&format!("records.created.age<={cap}")), "{comparison}");
    }
    for (comparison, cap) in [
        ("clock >= records[k].created + 2", 2),
        ("clock > records[k].created + 2", 3),
        ("clock <= records[k].created + 2", 3),
        ("clock < records[k].created + 2", 2),
    ] {
        let body = BODY.replace("records[k].created + 2 <= clock", comparison);
        assert!(projection(&body).contains(&format!("records.created.age<={cap}")), "{comparison}");
    }
}

#[test]
fn refuses_observed_magnitudes_future_stamps_and_unknown_transfers() {
    for body in [
        BODY.replace("clock' = clock + 1", "clock' = clock - 1"),
        BODY.replace("created |-> clock", "created |-> clock + 1"),
        BODY.replace("created |-> clock", "created |-> 0"),
        BODY.replace("clock = 0", "clock = 1"),
        BODY.replace("<= clock", "<= 3"),
        BODY.replace("<= clock", "<= clock + 1"),
        BODY.replace("<= clock", "<= records[1].created"),
        BODY.replace("Inv ==", "Inv == clock < 10 /\\"),
        BODY.replace("Inv ==", "Inv == records[1] = records[2] /\\"),
        BODY.replace("Inv ==", "Inv == records[1].created = 0 /\\"),
        BODY.replace("clock' = clock + 1", "clock' = clock + 1 /\\ UNCHANGED clock"),
        BODY.replace("payload |-> \"x\"", "payload |-> clock"),
    ] {
        assert!(projection(&body).is_empty(), "{body}");
    }
}

#[test]
fn certificate_connects_age_dependent_payloads_and_map_conditions() {
    // Values are selected by proved age tests before reaching retained leaves.
    for body in [
        BODY.replace("payload |-> \"x\"", "payload |-> IF records[1].created + 2 <= clock THEN \"x\" ELSE \"y\""),
        BODY.replace(
            "records' = [records EXCEPT ![k] = Empty]",
            "records' = IF records[k].created + 2 <= clock THEN [records EXCEPT ![k] = Empty] ELSE records",
        ),
    ] {
        assert!(!projection(&body.replace("payload: {\"x\"}", "payload: {\"x\", \"y\"}")).is_empty(), "{body}");
    }
}

#[test]
fn finite_filters_and_quantifiers_include_dynamic_domain_membership() {
    let spec = include_str!("../../../proofs/age/FilteredAge.tla");
    let body = spec.split("VARIABLE").nth(1).unwrap().split("====").next().unwrap();
    let body = format!("VARIABLE{body}");
    assert!(!projection(&body).is_empty());
    let dynamic = body.replace("k \\in {1}: records[k] # Empty", "k \\in selected: records[k] # Empty");
    assert!(!projection(&dynamic).is_empty());
    let filter = r#"{k \in {1}: records[k] # Empty /\ records[k].created + 2 <= clock}"#;
    assert!(projection(&body.replace(filter, &format!("({filter})'"))).is_empty());
    let observed = body.replace("Inv ==", "Inv == (\\A k \\in {1}: records[k] = Empty \\/ records[k].created <= clock) /\\");
    assert!(!projection(&observed).is_empty());
}

#[test]
fn composition_refuses_absolute_time_and_primed_events() {
    for body in [
        BODY.replace("Append(h, \"put\")", "Append(h, clock)"),
        BODY.replace("Append(h, \"put\")", "Append(h, IF (\"created\" \\in DOMAIN records[k])' THEN \"put\" ELSE \"drop\")"),
    ] {
        assert!(!projection(&body).contains(&"h.history".to_owned()), "{body}");
    }
}

#[test]
fn composition_certifies_history_feedback() {
    for body in [
        BODY.replace("Tick ==", "Tick == h = <<>> /\\"),
        BODY.replace("Append(h, \"put\")", "(IF h = <<>> THEN Append(h, \"put\") ELSE h)"),
    ] {
        assert!(projection(&body.replace("payload: {\"x\"}", "payload: {\"x\", \"y\"}")).contains(&"h.history".to_owned()), "{body}");
    }
}

#[test]
fn composition_refuses_primed_history() {
    assert!(!projection(&BODY.replace("Tick ==", "Tick == (h = <<>>)' /\\")).contains(&"h.history".to_owned()));
}

#[test]
fn composition_certifies_dependent_events_updates_and_bounds() {
    for body in [
        BODY.replace("Append(h, \"drop\")", "Append(h, IF records[k].created + 2 <= clock THEN \"drop\" ELSE \"put\")"),
        BODY.replace("k \\in {1, 2}:", "k \\in (IF h = <<>> THEN {1} ELSE {2}):"),
        BODY.replace(
            "records' = [records EXCEPT ![k] = Empty]",
            "records' = (IF h = <<>> THEN [records EXCEPT ![k] = Empty] ELSE records)",
        ),
        BODY.replace("payload |-> \"x\"", "payload |-> IF h = <<>> THEN \"x\" ELSE \"y\""),
    ] {
        assert!(projection(&body.replace("payload: {\"x\"}", "payload: {\"x\", \"y\"}")).contains(&"h.history".to_owned()), "{body}");
    }
}

#[test]
fn composition_certifies_mixed_history_and_age_consumers() {
    let source = include_str!("../../../proofs/age/AgeHistory.tla");
    let body = source.split("VARIABLE").nth(1).unwrap().split("====").next().unwrap();
    let body = format!("VARIABLE{body}")
        .replace("selected' = {k", "selected' = (IF history = <<>> THEN {} ELSE {k")
        .replace("created + 2 <= clock}", "created + 2 <= clock})");
    assert!(projection(&body).contains(&"history.history".to_owned()));
}

#[test]
fn mixed_consumers_refuse_dynamic_domains_and_primed_inputs() {
    let source = include_str!("../../../proofs/age/MixedHistory.tla");
    let body = source.split("VARIABLE").nth(1).unwrap().split("====").next().unwrap();
    let body = format!("VARIABLE{body}");
    for body in [body.replace("IF Ready /\\", "IF Ready' /\\"), body.replace("THEN Expired ELSE", "THEN Expired' ELSE")] {
        assert!(!projection(&body).contains(&"history.history".to_owned()), "{body}");
    }
}

#[test]
fn mixed_filters_certify_dynamic_domains() {
    let source = include_str!("../../../proofs/age/MixedHistory.tla");
    let body = source.split("VARIABLE").nth(1).unwrap().split("====").next().unwrap();
    let body = format!("VARIABLE{body}").replace("{k \\in Keys:", "{k \\in (IF history = <<>> THEN {1} ELSE Keys):");
    assert!(projection(&body).contains(&"history.history".to_owned()));
}

#[test]
fn finite_quantifiers_preserve_dependent_membership_and_multiple_binders() {
    for predicate in [
        "\\A i, j \\in {1, 2}: records[i] = Empty \\/ records[i].created <= clock",
        "\\A i \\in {1, 2}: \\A j \\in {i}: records[j] = Empty \\/ records[j].created <= clock",
        "\\A i \\in (IF h = <<>> THEN {} ELSE {1}): records[i] = Empty \\/ records[i].created <= clock",
        "\\E i \\in (IF h = <<>> THEN {} ELSE {1}): records[i] = Empty \\/ records[i].created <= clock",
    ] {
        let body = BODY.replace("Inv ==", &format!("Inv == ({predicate}) /\\"));
        assert!(projection(&body).contains(&"h.history".to_owned()), "{predicate}");
    }
}

#[test]
fn age_and_history_do_not_hoist_partial_expressions_out_of_guards() {
    use tlx_sema::optimize::history_projection_with_spec;

    // 1. Age projection:
    //    (a) `IF cond_indep THEN partial_age_expr ELSE ...` in payload value position
    //        splits on `cond_indep` BEFORE evaluating `partial_age_expr`.
    let guarded_if = BODY
        .replace(
            "payload |-> \"x\"",
            "payload |-> IF records[1] # Empty THEN (IF records[1].created + 2 <= clock THEN \"x\" ELSE \"y\") ELSE \"x\"",
        )
        .replace("payload: {\"x\"}", "payload: {\"x\", \"y\"}");
    let p_if = load_single("AgeGuardIf", &format!("---- MODULE AgeGuardIf ----\nEXTENDS Integers, Sequences\n{guarded_if}\n====\n"));
    let r_if = std_roots(&p_if);
    let cfg = parse_cfg("INIT Init\nNEXT Next\nINVARIANT Inv\n").unwrap();
    let proj_if = age_projection_with_spec(&p_if, &cfg, &r_if[0], &r_if[1], CheckSpec::invariants_only(&r_if[2..]))
        .expect("guarded IF in age payload should split on guard first");
    let guard_def = proj_if.certificate.lean.split("def guard").nth(1).expect("def guard");
    let pure_pos = guard_def.find("(Test.disj (Test.conj (Test.pure (sem.test").expect("outer guard split on cond_indep");
    let age_pos = guard_def[pure_pos..].find("Test.atLeast").expect("inner age test inside guarded branch");
    assert!(age_pos > 0, "age test must remain nested inside outer cond_indep branch");

    //    (b) `cond_indep /\ partial_age_expr`, `IF cond_indep THEN (partial \/ age) ELSE ...`,
    //        and multi-step `EXCEPT ![k].payload = ...` in value position must refuse hoisting.
    for refused_age in [
        BODY.replace("payload |-> \"x\"", "payload |-> (records[1] # Empty /\\ records[1].created + 2 <= clock)")
            .replace("payload: {\"x\"}", "payload: BOOLEAN"),
        BODY.replace(
            "payload |-> \"x\"",
            "payload |-> IF records[1] # Empty THEN (1 \\div 0 = 0 \\/ records[1].created + 2 <= clock) ELSE TRUE",
        )
        .replace("payload: {\"x\"}", "payload: BOOLEAN"),
        BODY.replace(
            "records' = [records EXCEPT ![k] = Empty]",
            "records' = [records EXCEPT ![k].payload = IF records[k].created + 2 <= clock THEN \"x\" ELSE \"y\"]",
        )
        .replace("payload: {\"x\"}", "payload: {\"x\", \"y\"}"),
    ] {
        let src = format!("---- MODULE AgeRefuse ----\nEXTENDS Integers, Sequences\n{refused_age}\n====\n");
        let p = load_single("AgeRefuse", &src);
        let roots = std_roots(&p);
        assert!(
            age_projection_with_spec(&p, &cfg, &roots[0], &roots[1], CheckSpec::invariants_only(&roots[2..])).is_none(),
            "age projection must refuse unguarded partial hoist in:\n{refused_age}"
        );
    }

    // 2. History projection: partial `h \in Seq({1 \div x})` inside guarded
    //    `IF cond_indep THEN ...`, `cond_indep /\ ...`, or `cond_indep => ...`
    //    value/feedback positions must refuse rather than hoisting `{1 \div x}`.
    let hist_base = r#"---- MODULE HistGuard ----
EXTENDS Integers, Sequences
VARIABLES x, y, h
Init == x = 0 /\ y = FALSE /\ h = <<>>
Next ==
  \/ (x = 0 /\ x' = 1 /\ y' = NEXT_Y /\ h' = Append(h, 1))
  \/ (x = 1 /\ x' = 0 /\ y' = y /\ h' = h)
Inv == x \in {0, 1} /\ y \in BOOLEAN /\ h \in Seq({1})
====
"#;
    for guarded_val in [
        "IF x # 0 THEN (h \\in Seq({1 \\div x})) ELSE FALSE",
        "(x # 0 /\\ (h \\in Seq({1 \\div x})))",
        "(x # 0 => (h \\in Seq({1 \\div x})))",
    ] {
        let src = hist_base.replace("NEXT_Y", guarded_val);
        let p = load_single("HistGuard", &src);
        let roots = std_roots(&p);
        assert!(
            history_projection_with_spec(&p, &cfg, &roots[0], &roots[1], CheckSpec::invariants_only(&roots[2..])).is_none(),
            "history projection must refuse hoisting partial Seq domain under {guarded_val}"
        );
    }
}

#[test]
fn deadline_snapshot_tuple_uses_linear_test_bind_across_eight_slots() {
    let keys = "{1, 2, 3, 4, 5, 6, 7, 8}";
    let checks = (1..=8).map(|k| format!("records[{k}].created + 2 <= clock")).collect::<Vec<_>>().join(", ");
    let init_snap = (1..=8).map(|_| "FALSE").collect::<Vec<_>>().join(", ");
    let body = format!(
        "VARIABLES clock, records, snap\n\
         Init == /\\ clock = 0 /\\ records = [k \\in {keys} |-> [created |-> 0, ok |-> TRUE]] /\\ snap = <<{init_snap}>>\n\
         Tick == /\\ clock' = clock + 1 /\\ UNCHANGED <<records, snap>>\n\
         Reset == \\E k \\in {keys} : /\\ records' = [records EXCEPT ![k] = [created |-> clock, ok |-> TRUE]] /\\ UNCHANGED <<clock, snap>>\n\
         Scan == /\\ snap' = <<{checks}>> /\\ UNCHANGED <<clock, records>>\n\
         Next == Tick \\/ Reset \\/ Scan\n\
         Inv == /\\ clock \\in Nat /\\ records \\in [{keys} -> [created: Nat, ok: BOOLEAN]] /\\ snap \\in Seq(BOOLEAN)\n"
    );
    let p = load_single("DeadlineVec8", &format!("---- MODULE DeadlineVec8 ----\nEXTENDS Integers, Sequences\n{body}\n====\n"));
    let roots = std_roots(&p);
    let cfg = parse_cfg("INIT Init\nNEXT Next\nINVARIANT Inv\n").unwrap();
    let proj = age_projection_with_spec(&p, &cfg, &roots[0], &roots[1], CheckSpec::invariants_only(&roots[2..]))
        .expect("8-slot deadline snapshot must project linearly via Test.bind");
    assert_eq!(proj.fields, ["records.created.age<=2", "clock.logical-clock"]);
    assert!(proj.certificate.contains("Test.bind"), "expected linear Test.bind masking");
}

#[test]
fn guarded_filters_mask_total_arms_and_split_partial_or_unguarded_arms() {
    let cfg = parse_cfg(include_str!("../../../proofs/age/MixedHistory.cfg")).unwrap();
    let mixed = include_str!("../../../proofs/age/MixedHistory.tla");
    let p_mixed = load_single("MixedHistory", mixed);
    let r_mixed = std_roots(&p_mixed);
    let proj_mixed = age_projection_with_spec(&p_mixed, &cfg, &r_mixed[0], &r_mixed[1], CheckSpec::invariants_only(&r_mixed[2..]))
        .expect("MixedHistory must certify via linear Boolean-hole + Test.select masking");
    let gen = proj_mixed.certificate.lean.split("namespace TlxOptimization.GeneratedAgeHistory").nth(1).unwrap();
    assert!(gen.contains("Boolean hole") && gen.contains("Test.select [0, 1]") && gen.contains("fun decision0 =>"));

    // Guarded `IF` whose filter contains a partial op (`1 \div x`) or an
    // unguarded timestamp read (`records[k].created` without `records[k] # Empty`)
    // must split on the outer `IF` condition before emitting `Test.select`.
    let partial_filter = mixed
        .replace("VARIABLE clock, records, selected, history", "VARIABLE clock, records, selected, history, x")
        .replace("Init == ", "Init == x = 0 /\\ ")
        .replace("UNCHANGED <<records, selected, history>>", "UNCHANGED <<records, selected, history, x>>")
        .replace("UNCHANGED <<clock, selected>>", "UNCHANGED <<clock, selected, x>>")
        .replace("UNCHANGED <<clock, records, history>>", "UNCHANGED <<clock, records, history, x>>")
        .replace("Inv == ", "Inv == x \\in {0, 1} /\\ ")
        .replace(
            "Chosen == IF Ready /\\ history # <<>> THEN Expired ELSE {}",
            "Chosen == IF x # 0 THEN {k \\in Keys: 1 \\div x = 1 /\\ records[k] # Empty /\\ records[k].created + 2 <= clock} ELSE {}",
        );
    let unguarded_stamp_filter = mixed.replace(
        "Chosen == IF Ready /\\ history # <<>> THEN Expired ELSE {}",
        "Chosen == IF (\\A k \\in Keys: records[k] # Empty) THEN {k \\in Keys: records[k].created + 2 <= clock} ELSE {}",
    );
    // Mixed-type sentinel (`last` starts as `"none"`, becomes key `k \in Keys` on Put/Drop)
    // makes `last = k`, `last \in 1..2`, and `{last} \cup {k}` partial when `history = <<>>`,
    // so the guarded filter must fall back to splitting on the outer `IF` condition first.
    let sentinel_base = mixed
        .replace("VARIABLE clock, records, selected, history", "VARIABLE clock, records, selected, history, last")
        .replace("Init == ", "Init == last = \"none\" /\\ ")
        .replace("UNCHANGED <<records, selected, history>>", "UNCHANGED <<records, selected, history, last>>")
        .replace("UNCHANGED <<clock, selected>>", "last' = k /\\ UNCHANGED <<clock, selected>>")
        .replace("UNCHANGED <<clock, records, history>>", "UNCHANGED <<clock, records, history, last>>")
        .replace("Inv == ", "Inv == last \\in ({\"none\"} \\cup Keys) /\\ ");
    let sentinel_eq = sentinel_base.replace("records[k] # Empty /\\", "last = k /\\ records[k] # Empty /\\");
    let sentinel_mem = sentinel_base.replace("records[k] # Empty /\\", "last \\in 1..2 /\\ records[k] # Empty /\\");
    let sentinel_set = sentinel_base.replace("{k \\in Keys:", "{k \\in ({last} \\cup Keys):");
    let sentinel_set_op = sentinel_base.replace("records[k] # Empty /\\", "k \\in ({last} \\cup Keys) /\\ records[k] # Empty /\\");
    // Branch-bound functions over sparse integer (`{1, 3}`) or singleton Boolean (`{TRUE}`)
    // domains must not be marked `exact_dom: true`; lookups guarded by `i \in DOMAIN f`
    // must split on the outer `IF` guard before `Test.select`.
    let sparse_int_fn = mixed.replace(
        "Scan == /\\ selected' = Chosen /\\ UNCHANGED <<clock, records, history>>",
        "Scan == \\E f \\in [{1, 3} -> BOOLEAN], i \\in {1, 2}: /\\ selected' = (IF i \\in DOMAIN f THEN {k \\in Keys: f[i] /\\ records[k] # Empty /\\ records[k].created + 2 <= clock} ELSE {}) /\\ UNCHANGED <<clock, records, history>>",
    );
    let singleton_bool_fn = mixed.replace(
        "Scan == /\\ selected' = Chosen /\\ UNCHANGED <<clock, records, history>>",
        "Scan == \\E f \\in [{TRUE} -> BOOLEAN], b \\in BOOLEAN: /\\ selected' = (IF b \\in DOMAIN f THEN {k \\in Keys: f[b] /\\ records[k] # Empty /\\ records[k].created + 2 <= clock} ELSE {}) /\\ UNCHANGED <<clock, records, history>>",
    );
    for (label, src) in [
        ("partial", partial_filter),
        ("unguarded", unguarded_stamp_filter),
        ("sentinel_eq", sentinel_eq),
        ("sentinel_mem", sentinel_mem),
        ("sentinel_set", sentinel_set),
        ("sentinel_set_op", sentinel_set_op),
        ("sparse_int_fn", sparse_int_fn),
        ("singleton_bool_fn", singleton_bool_fn),
    ] {
        let p = load_single("MixedHistory", &src);
        let r = std_roots(&p);
        let proj = age_projection_with_spec(&p, &cfg, &r[0], &r[1], CheckSpec::invariants_only(&r[2..]))
            .unwrap_or_else(|| panic!("{label} guarded filter should still project via outer IF split"));
        let guard = proj.certificate.lean.split("def guard").nth(1).expect("def guard");
        let scan = guard.split("| 3 =>").nth(1).expect("Scan branch");
        let split_pos = scan.find("(Test.disj (Test.conj ").expect("outer IF guard split in Scan");
        let select_pos = scan.find("Test.select [0, 1").expect("Test.select inside guarded branch");
        assert!(split_pos < select_pos, "{label}: Test.select must stay nested under outer IF split in Scan:\n{scan}");
    }
}
