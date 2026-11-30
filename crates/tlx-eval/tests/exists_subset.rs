//! Action existential binders over a powerset are pruned by the body's
//! leading pure subset constraints (`exists_subset::ExistsSubsetPlan`): the
//! surviving transitions, their order, and every error must be exactly those
//! of the unpruned enumeration.

use tlx_eval::{Interp, InterpModel};
use tlx_value::Value;

fn load_model(body: &str, cfg: &str) -> InterpModel {
    let dir = tlx_testkit::TempDir::new("exists-subset");
    let path = dir.write("M.tla", &tlx_testkit::module("M", body));
    let prog = tlx_sema::Program::load(&path, &[]).unwrap_or_else(|e| panic!("{e:?}"));
    let cfg = tlx_front::cfg::parse_cfg(cfg).unwrap();
    let ip = Interp::new(prog, cfg).unwrap_or_else(|e| panic!("{e}"));
    InterpModel::new(ip).unwrap_or_else(|e| panic!("{e}"))
}

/// The emitted successor assignments of every action, in enumeration order.
fn successors(body: &str, cfg: &str, s0: Vec<Value>) -> Result<Vec<Vec<Value>>, String> {
    successors_with(body, cfg, s0, |_| {})
}

fn successors_with(body: &str, cfg: &str, s0: Vec<Value>, prepare: impl FnOnce(&Interp)) -> Result<Vec<Vec<Value>>, String> {
    let model = load_model(body, cfg);
    prepare(&model.ip);
    let mut out = Vec::new();
    for action in model.actions() {
        model
            .ip
            .successors(&s0, 0, action, &mut |s1| {
                let vals: Vec<Value> =
                    s1.iter().enumerate().map(|(i, v)| v.clone().unwrap_or_else(|| panic!("unassigned var {i}: {s1:?}"))).collect();
                out.push(vals);
                Ok(true)
            })
            .map_err(|e| e.to_string())?;
    }
    Ok(out)
}

const CFG: &str = "INIT Init\nNEXT Next\n";

fn ints(xs: &[i64]) -> Value {
    Value::Set(xs.iter().map(|x| Value::Int(*x)).collect())
}

#[test]
fn element_guards_prune_the_powerset_in_order() {
    // `|base| = 18` gives 2^18 subsets; the leading `\A` keeps only the
    // subsets of `{b \in base : b % 3 = 0}` (6 elements, 64 subsets). The
    // reference action disables pruning with an unrecognized leading conjunct.
    let body = r#"
EXTENDS Integers
VARIABLE x, base, seen
Init == x = 0 /\ base = 1..18 /\ seen = 0
Pruned ==
  \E E \in SUBSET base :
    /\ \A b \in E : b % 3 = 0
    /\ x' = E
    /\ base' = base
    /\ seen' = seen + 1
Reference ==
  \E E \in SUBSET base :
    /\ seen = seen
    /\ \A b \in E : b % 3 = 0
    /\ x' = E
    /\ base' = base
    /\ seen' = seen + 1
Next == Pruned \/ Reference
"#;
    let got = successors(body, CFG, vec![Value::Int(0), ints(&(1..=18).collect::<Vec<_>>()), Value::Int(0)]).unwrap();
    assert_eq!(got.len(), 2 * 64, "each action emits one transition per surviving subset");
    let (first, second) = got.split_at(64);
    assert_eq!(first, second, "the pruned enumeration preserves SUBSET order and transitions");
    let Value::Set(last) = first[63][0].clone() else { panic!("expected x' to be a set") };
    assert_eq!(last.len(), 6, "the last subset is the whole 6-element filtered base");
}

#[test]
fn image_cardinality_lower_bound_prunes_through_helpers() {
    // `|{2*b : b \in E}| = |E|`, so `>= 3` keeps the subsets of size 3..=10:
    // 1024 - (1 + 10 + 45) = 968 of 1024.
    let body = r#"
EXTENDS Integers, FiniteSets
VARIABLE x, base, seen
Init == x = 0 /\ base = 1..10 /\ seen = 0
IsQuorum(Q) == Cardinality(Q) >= 3
Pruned ==
  \E E \in SUBSET base :
    /\ IsQuorum({2 * b : b \in E})
    /\ x' = E
    /\ base' = base
    /\ seen' = seen + 1
Reference ==
  \E E \in SUBSET base :
    /\ seen = seen
    /\ IsQuorum({2 * b : b \in E})
    /\ x' = E
    /\ base' = base
    /\ seen' = seen + 1
Next == Pruned \/ Reference
"#;
    let got = successors(body, CFG, vec![Value::Int(0), ints(&(1..=10).collect::<Vec<_>>()), Value::Int(0)]).unwrap();
    assert_eq!(got.len(), 2 * 968);
    let (first, second) = got.split_at(968);
    assert_eq!(first, second);
}

#[test]
fn probes_never_swallow_element_errors() {
    // The `\A` body divides by `b - 1`: the subset `{1, ...}` must still raise
    // the error, so the constraint cannot be applied (its probe fails).
    let body = r#"
EXTENDS Integers
VARIABLE x, base
Init == x = 0 /\ base = 1..4
Next ==
  \E E \in SUBSET base :
    /\ \A b \in E : 1 \div (b - 1) = 0
    /\ x' = E
    /\ base' = base
"#;
    let err = successors(body, CFG, vec![Value::Int(0), ints(&[1, 2, 3, 4])]).unwrap_err();
    assert!(err.contains("\\div is 0"), "{err}");
}

#[test]
fn cardinality_bound_keeps_the_comparison_as_residual() {
    // The image lower bound is necessary, not sufficient: the comparison
    // itself still filters, so a non-injective map is handled exactly.
    let body = r#"
EXTENDS Integers, FiniteSets
VARIABLE x, base, seen
Init == x = 0 /\ base = 1..6 /\ seen = 0
Pruned ==
  \E E \in SUBSET base :
    /\ Cardinality({b \div 2 : b \in E}) >= 2
    /\ x' = E
    /\ base' = base
    /\ seen' = seen + 1
Reference ==
  \E E \in SUBSET base :
    /\ seen = seen
    /\ Cardinality({b \div 2 : b \in E}) >= 2
    /\ x' = E
    /\ base' = base
    /\ seen' = seen + 1
Next == Pruned \/ Reference
"#;
    let got = successors(body, CFG, vec![Value::Int(0), ints(&(1..=6).collect::<Vec<_>>()), Value::Int(0)]).unwrap();
    let n = got.len() / 2;
    let (first, second) = got.split_at(n);
    assert_eq!(first, second);
    // `|E| >= 2` alone would keep 57 subsets; collapsing `b \div 2` rejects
    // some of them, and the reference agrees.
    assert!(n < 57, "expected the residual image comparison to filter, got {n}");
}

#[test]
fn boxed_domain_matches_the_unpruned_enumeration() {
    let body = r#"
EXTENDS Integers, FiniteSets
VARIABLE x, base, seen
Init == x = 0 /\ base = {2, 4, 6, 8} /\ seen = 0
Pruned ==
  \E E \in SUBSET base :
    /\ \A b \in E : b % 2 = 0
    /\ x' = E
    /\ base' = base
    /\ seen' = seen + 1
Reference ==
  \E E \in SUBSET base :
    /\ seen = seen
    /\ \A b \in E : b % 2 = 0
    /\ x' = E
    /\ base' = base
    /\ seen' = seen + 1
Next == Pruned \/ Reference
"#;
    let got = successors(body, CFG, vec![Value::Int(0), ints(&[2, 4, 6, 8]), Value::Int(0)]).unwrap();
    assert_eq!(got.len(), 2 * 16);
    let (first, second) = got.split_at(16);
    assert_eq!(first, second);
}

#[test]
fn constant_domain_still_uses_the_plain_enumerator() {
    // The action splitter expands an existential over a constant set into one
    // leaf action per binding; those leaves still enumerate and assign
    // normally (the plan must not change them).
    let body = r#"
EXTENDS Integers
VARIABLE x
Init == x = 0
Next ==
  \E E \in SUBSET {1, 2, 3} :
    /\ \A b \in E : b > 1
    /\ x' = E
"#;
    let got = successors(body, CFG, vec![Value::Int(0)]).unwrap();
    assert_eq!(got.len(), 4, "{{}}, {{2}}, {{3}}, {{2, 3}}");
    assert_eq!(got[0][0], Value::Set(Vec::new().into()));
}

#[test]
fn unused_constant_binder_is_elided_in_default_mode_only() {
    // `sndr \in Proc` is unused: the default mode expands only the used
    // binders (3 actions instead of 12), while `-tlc` keeps TLC's exact
    // action expansion and duplicate generated transitions.
    let body = r#"
EXTENDS Integers, FiniteSets
CONSTANT Proc, Msg
VARIABLE x
Init == x = 0
Next ==
  \E sndr \in Proc, msg \in Msg :
    /\ msg \in {1, 3}
    /\ x' = msg
"#;
    let cfg = "CONSTANT Proc = {1, 2, 3, 4}\nCONSTANT Msg = {1, 2, 3}\nINIT Init\nNEXT Next\n";
    let model = load_model(body, cfg);
    assert_eq!(model.actions().len(), 3, "only the used `msg` binder is expanded");
    let got = successors(body, cfg, vec![Value::Int(0)]).unwrap();
    assert_eq!(got.len(), 2, "distinct successors are unchanged");

    // `-tlc` splits before the model exists, so set the mode on the
    // interpreter first.
    let tlc = {
        let dir = tlx_testkit::TempDir::new("exists-subset-tlc");
        let path = dir.write("M.tla", &tlx_testkit::module("M", body));
        let prog = tlx_sema::Program::load(&path, &[]).unwrap_or_else(|e| panic!("{e:?}"));
        let parsed = tlx_front::cfg::parse_cfg(cfg).unwrap();
        let ip = Interp::new(prog, parsed).unwrap_or_else(|e| panic!("{e}"));
        ip.set_compatibility(true);
        InterpModel::new(ip).unwrap_or_else(|e| panic!("{e}"))
    };
    assert_eq!(tlc.actions().len(), 12, "-tlc keeps TLC's per-element action expansion");
}

#[test]
fn guarded_unused_binder_is_elided_with_domain_and_leading_test() {
    // The benchmark shape: a guard precedes the existential, so action
    // splitting never sees it. The unused `sndr` must still be elided in the
    // default mode (body evaluated once per message), and the leading
    // `msg \in bcastMsg` test filters the 6-message domain to 3.
    let body = r#"
EXTENDS Integers, FiniteSets, TLC
CONSTANT Proc, Msg
VARIABLES pc, bcastMsg, rcvdMsg
Init == pc = "RUN" /\ bcastMsg = {1, 3, 5} /\ rcvdMsg = {}
Receive ==
  pc # "STOP"
  /\ \E sndr \in Proc, msg \in Msg :
    /\ msg \in bcastMsg
    /\ msg \notin rcvdMsg
    /\ rcvdMsg' = rcvdMsg \cup {msg}
    /\ bcastMsg' = bcastMsg
    /\ pc' = pc
Next == Receive
"#;
    let cfg = "CONSTANT Proc = {1, 2, 3, 4}\nCONSTANT Msg = {1, 2, 3, 4, 5, 6}\nINIT Init\nNEXT Next\n";
    let s0 = vec![Value::str("RUN"), ints(&[1, 3, 5]), ints(&[])];
    let default = successors(body, cfg, s0.clone()).unwrap();
    assert_eq!(default.len(), 3, "one transition per deliverable message, sender elided");
    let tlc = successors_with(body, cfg, s0, |ip| ip.set_compatibility(true)).unwrap();
    assert_eq!(tlc.len(), 12, "-tlc keeps TLC's duplicate sender iterations");
    // The default order is the first-occurrence order of `-tlc` (TLC order),
    // and both agree on the reached states.
    let mut first = Vec::new();
    for t in &tlc {
        if !first.contains(t) {
            first.push(t.clone());
        }
    }
    assert_eq!(default, first);
}

#[test]
fn image_probe_rejects_an_incomparable_image() {
    // `{IF b = 1 THEN 1 ELSE "x" : b \in E}` cannot be normalized (mixed
    // kinds), so the image cardinality must not narrow `|E|` and hide the
    // comparison error on a skipped subset.
    let body = r#"
EXTENDS Integers, FiniteSets
VARIABLE x, base
Init == x = 0 /\ base = 1..18
Next ==
  \E E \in SUBSET base :
    /\ Cardinality({IF b = 1 THEN 1 ELSE "x" : b \in E}) >= 3
    /\ x' = E
    /\ base' = base
"#;
    let err = successors(body, CFG, vec![Value::Int(0), ints(&(1..=18).collect::<Vec<_>>())]).unwrap_err();
    assert!(err.contains("compare") || err.contains("incomparable"), "{err}");
}

#[test]
fn helper_expansion_cutoff_ends_the_prefix_scan() {
    // Ten pure unary wrappers around a partial guard exceed the expansion
    // limit; the scan must stop there instead of resuming at the following
    // cardinality guard (which would skip the empty subset and its division
    // by zero).
    let body = r#"
EXTENDS Integers, FiniteSets
VARIABLE x, base
Init == x = 0 /\ base = 1..18
W10(E) == 1 \div Cardinality(E) = 0
W9(E) == W10(E)
W8(E) == W9(E)
W7(E) == W8(E)
W6(E) == W7(E)
W5(E) == W6(E)
W4(E) == W5(E)
W3(E) == W4(E)
W2(E) == W3(E)
W1(E) == W2(E)
Next ==
  \E E \in SUBSET base :
    /\ W1(E)
    /\ Cardinality(E) >= 1
    /\ x' = E
    /\ base' = base
"#;
    let err = successors(body, CFG, vec![Value::Int(0), ints(&(1..=18).collect::<Vec<_>>())]).unwrap_err();
    assert!(err.contains("\\div is 0"), "{err}");
}

#[test]
fn elided_lazy_domain_keeps_a_later_element_error() {
    // An unused binder over a lazy filtered domain: the predicate raises only
    // when the second element is demanded. Elision must exhaust the domain
    // (as normal enumeration does) and keep the error.
    let direct = r#"
EXTENDS Integers, FiniteSets
VARIABLE x
Init == x = 0
Next == \E unused \in {e \in {1, 2} : IF e = 1 THEN TRUE ELSE 1 \div 0 = 0} : FALSE
"#;
    let err = successors(direct, CFG, vec![Value::Int(0)]).unwrap_err();
    assert!(err.contains("\\div is 0"), "{err}");

    // Streamed powerset over the same lazy base: the base is enumerated for
    // the first subset, so the later-element error must surface too.
    let streamed = r#"
EXTENDS Integers, FiniteSets
VARIABLE x, base
Init == x = 0 /\ base = {1, 2}
Next == \E unused \in SUBSET {e \in base : IF e = 1 THEN TRUE ELSE 1 \div 0 = 0} : FALSE
"#;
    let err = successors(streamed, CFG, vec![Value::Int(0), ints(&[1, 2])]).unwrap_err();
    assert!(err.contains("\\div is 0"), "{err}");
}

#[test]
fn without_effects_marks_the_observational_reference() {
    // The paranoid cross-check runs the interpreter under `without_effects`;
    // that scope also disables the executable existential-guard
    // optimizations, so the comparison sees plain element/subset
    // enumeration.
    let body = r#"
EXTENDS Integers
VARIABLE x
Init == x = 0
Next == x' = x
"#;
    let model = load_model(body, CFG);
    assert!(!model.ip.is_reference_eval());
    model.ip.without_effects(|| assert!(model.ip.is_reference_eval()));
    assert!(!model.ip.is_reference_eval());
}
