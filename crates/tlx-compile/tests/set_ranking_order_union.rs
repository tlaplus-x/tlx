//! End-to-end tests for:
//! 1. Composite subtype `bit_rank` (widening into `RankFlat` + `BitMember`,
//!    reverse narrowing returning `false` natively without layout miss, and
//!    preserving TLC incomparable-value errors).
//! 2. Extended `encoded_order` plans for nested `Set` and multi-arm `Union`
//!    iteration (exact `-tlc` order, 0 `ValField`, and preserving cross-arm
//!    `Set` vs `Map` incomparability errors).
//! 3. Subtype `sorted_union_into` / `typed_union` across both operand orders
//!    (`messages \cup newMsgs` and `newMsgs \cup messages`), `LET`-bound
//!    `SetMap`/`SetEnum` temps, and `max_card` overflow layout widening.

use std::sync::Arc;

use tlx_compile::enc;
use tlx_eval::InterpModel;
use tlx_layout::Shape;
use tlx_runtime::{explore, Options, Outcome};
use tlx_testkit::diff::{Backend, Consumer, Harness};
use tlx_testkit::{module, seed, spec, Rng};
use tlx_value::{Sym, Value};

fn model(name: &str, src: &str, cfg: &str) -> Arc<InterpModel> {
    Arc::new(spec::load(&module(name, src), cfg))
}

fn atom_shape(names: &[&str]) -> Shape {
    let mut vs: Vec<Value> = names.iter().map(|s| Value::Str(Sym::new(s))).collect();
    vs.sort();
    Shape::Atom(Arc::from(vs))
}

fn rec_shape(mut fields: Vec<(&str, Shape)>) -> Shape {
    let mut fs: Vec<(Sym, Shape)> = fields.drain(..).map(|(k, v)| (Sym::new(k), v)).collect();
    fs.sort_by_key(|f| f.0);
    Shape::Record(Arc::from(fs))
}

fn union_shape(mut arms: Vec<Shape>) -> Shape {
    arms.sort_by_key(Shape::kind_key);
    Shape::Union(Arc::from(arms))
}

// ---------------------------------------------------------------------------
// 1. Composite Subtype `bit_rank`
// ---------------------------------------------------------------------------

#[test]
fn composite_subtype_bit_rank_widening_uses_rank_flat_and_bit_member() {
    let src = r#"EXTENDS Integers
VARIABLES bcast, seen
Types == {"A", "B"}
Vals == {"X", "Y"}
Msg == [type : Types, value : Vals, sndr : 1..4]
Init ==
  /\ bcast = {[type |-> "A", value |-> "X", sndr |-> 0]}
  /\ seen = FALSE
Receive ==
  \E m \in Msg :
    /\ m \in bcast
    /\ seen' = TRUE
    /\ UNCHANGED bcast
Send ==
  \E m \in Msg :
    /\ m \notin bcast
    /\ bcast' = bcast \cup {m}
    /\ UNCHANGED seen
Next == Send \/ Receive
Check == \A m \in Msg : (m \in bcast) => m.sndr \in 1..4
CheckWiden == \A m \in Msg : (m \in bcast) \/ (m \notin bcast)
"#;
    let cfg = "INIT Init\nNEXT Next\nINVARIANT Check CheckWiden\n";
    let wide_rec =
        rec_shape(vec![("sndr", Shape::Int { lo: 0, hi: 6 }), ("type", atom_shape(&["A", "B"])), ("value", atom_shape(&["X", "Y"]))]);
    let bcast_shape = Shape::Set { elem: Box::new(wide_rec), max_card: 28, witness: tlx_layout::SetWitness::Enumerated };
    let h = Harness::with_shapes(&module("SubtypeBitRankWiden", src), cfg, vec![bcast_shape, Shape::Bool]);
    assert!(h.notes.is_empty(), "not lowered: {:?}", h.notes);

    let kinds = h.node_kinds();
    assert!(kinds.contains("RankFlat"), "expected RankFlat in lowered IR: {kinds:?}");
    assert!(kinds.contains("BitMember"), "expected BitMember in lowered IR: {kinds:?}");
    for name in ["Receive", "Send", "Check"] {
        let ir = h.dump(name);
        assert!(!ir.contains("ValOp"), "unexpected boxed ValOp in {name}:\n{ir}");
    }
    assert!(h.not_native().is_empty(), "unexpected host regions: {:?}", h.not_native());

    let mut report = h.run_reachable(80);
    h.run_random(&mut Rng::new(seed(0x2051)), 80, &mut report);
    report.assert_ok("composite subtype bit_rank widening");
    let (exec, native) = report.totals();
    assert!(exec.agree > 0 && native.agree > 0, "nothing compared\n{}", report.render());
    assert_eq!(exec.wrong + native.wrong, 0, "{}", report.render());
    assert_eq!(native.unsupported, 0, "{}", report.render());

    let target = match h.backend {
        Backend::C => Consumer::C,
        Backend::Jit => Consumer::Jit,
    };
    h.consumers("subtype bit_rank widening", &["RankFlat", "BitMember"], &[])
        .assert_ok()
        .assert_lowered()
        .assert_executed(target)
        .assert_gap(Consumer::Host);
}

#[test]
fn composite_subtype_bit_rank_reverse_narrowing_returns_false_natively() {
    // Query `r` has wider `sndr : 0..6` and wider `type : {"A", "B", "C"}`
    // than `S`'s bitset element (`sndr : 1..4`, `type : {"A", "B"}`).
    // Out-of-range queries (`sndr = 0, 5, 6` or `type = "C"`) must return
    // `FALSE` natively without a layout miss or interpreter fallback.
    let src = r#"EXTENDS Integers
VARIABLES s, r, hit
Init ==
  /\ s = {[type |-> "A", value |-> "X", sndr |-> 2]}
  /\ r = [type |-> "A", value |-> "X", sndr |-> 0]
  /\ hit = FALSE
Probe ==
  \E k \in 0..6, t \in {"A", "B", "C"} :
    /\ r' = [type |-> t, value |-> "X", sndr |-> k]
    /\ hit' = (r \in s)
    /\ UNCHANGED s
Next == Probe
Check == (r.sndr = 0 \/ r.sndr = 5 \/ r.type = "C") => ~(r \in s)
"#;
    let cfg = "INIT Init\nNEXT Next\nINVARIANT Check\n";
    let narrow_rec =
        rec_shape(vec![("sndr", Shape::Int { lo: 1, hi: 4 }), ("type", atom_shape(&["A", "B"])), ("value", atom_shape(&["X", "Y"]))]);
    let wide_rec =
        rec_shape(vec![("sndr", Shape::Int { lo: 0, hi: 6 }), ("type", atom_shape(&["A", "B", "C"])), ("value", atom_shape(&["X", "Y"]))]);
    let s_shape = Shape::Set { elem: Box::new(narrow_rec), max_card: 16, witness: tlx_layout::SetWitness::Enumerated };
    let h = Harness::with_shapes(&module("SubtypeBitRankNarrow", src), cfg, vec![s_shape, wide_rec, Shape::Bool]);
    assert!(h.notes.is_empty(), "not lowered: {:?}", h.notes);

    for name in ["Probe", "Check"] {
        let ir = h.dump(name);
        assert!(!ir.contains("ValOp"), "unexpected boxed ValOp in {name}:\n{ir}");
    }
    assert!(h.not_native().is_empty(), "unexpected host regions: {:?}", h.not_native());

    let mut report = h.run_reachable(100);
    h.run_random(&mut Rng::new(seed(0x2052)), 100, &mut report);
    report.assert_ok("composite subtype bit_rank reverse narrowing");
    let (exec, native) = report.totals();
    assert!(exec.agree > 0 && native.agree > 0, "nothing compared\n{}", report.render());
    assert_eq!(exec.wrong + native.wrong, 0, "{}", report.render());
    assert_eq!(native.unsupported, 0, "reverse narrowing fell back to interpreter\n{}", report.render());
}

#[test]
fn composite_bit_rank_preserves_incomparable_field_error() {
    // Same record field names (`a`, `b`), but field `b` has `Int` in `r` vs
    // `Str` in `s`: TLC raises an incomparable-value error on `r \in s`.
    let src = r#"EXTENDS Integers
VARIABLES s, r
Init ==
  /\ s = {[a |-> 1, b |-> "x"]}
  /\ r = [a |-> 1, b |-> 2]
Next == UNCHANGED <<s, r>>
BadInv == ~(r \in s)
"#;
    let cfg = "INIT Init\nNEXT Next\nINVARIANT BadInv\n";
    let base = model("IncomparableFieldRank", src, cfg);
    let opts = Options { check_deadlock: false, ..Options::default() };
    let interp_rep = explore(&*base, &opts);
    assert!(matches!(interp_rep.outcome, Outcome::Error(_)), "expected TLC error in interpreter: {:?}", interp_rep.outcome);
    let (_enc, comp_rep) = enc::check(base, &opts, 4).expect("driver");
    assert!(matches!(comp_rep.outcome, Outcome::Error(_)), "compiled tier must preserve TLC error: {:?}", comp_rep.outcome);
}

// ---------------------------------------------------------------------------
// 2. Extended `encoded_order` Nested `Set` / `Union` Iteration
// ---------------------------------------------------------------------------

#[test]
fn encoded_order_union_of_records_with_nested_sets_matches_tlc_order() {
    // 3-arm union of records where Arm A holds a nested sorted-array `Set` and
    // a composite bitset `Set`, Arm B holds a scalar set, and Arm C is a
    // distinct-field record. Action `\E m \in msgs` must keep `m` encoded
    // (`0 ValField`, `0` host regions) and match TLC BFS order.
    let src = r#"EXTENDS Integers, FiniteSets
VARIABLES msgs, picked
Init ==
  /\ msgs = {
       [kind |-> "A", big |-> {100, 200}, pairs |-> {[x |-> 1, y |-> 2]}],
       [kind |-> "B", tag |-> 1, flags |-> {1, 3}],
       [kind |-> "C", score |-> 2, note |-> "ok"]
     }
  /\ picked = 0
AddMore ==
  /\ Cardinality(msgs) < 5
  /\ \E k \in 2..3 :
       /\ msgs' = msgs \cup {[kind |-> "B", tag |-> k, flags |-> {k}]}
       /\ UNCHANGED picked
Step ==
  \E m \in msgs :
    /\ picked' = IF m.kind = "A" THEN Cardinality(m.big) + Cardinality(m.pairs)
                 ELSE IF m.kind = "B" THEN m.tag + Cardinality(m.flags)
                 ELSE m.score
    /\ UNCHANGED msgs
PickFirst ==
  LET m == CHOOSE x \in msgs : TRUE
  IN /\ picked' = IF m.kind = "A" THEN 10 ELSE IF m.kind = "B" THEN m.tag ELSE m.score
     /\ UNCHANGED msgs
Next == AddMore \/ Step \/ PickFirst
"#;
    let cfg = "INIT Init\nNEXT Next\n";
    let pair_rec = rec_shape(vec![("x", Shape::Int { lo: 1, hi: 2 }), ("y", Shape::Int { lo: 1, hi: 2 })]);
    let arm_a = rec_shape(vec![
        ("big", Shape::Set { elem: Box::new(Shape::Int { lo: 0, hi: 10000 }), max_card: 3, witness: tlx_layout::SetWitness::Enumerated }),
        ("kind", atom_shape(&["A"])),
        ("pairs", Shape::Set { elem: Box::new(pair_rec), max_card: 4, witness: tlx_layout::SetWitness::Enumerated }),
    ]);
    let arm_b = rec_shape(vec![
        ("flags", Shape::Set { elem: Box::new(Shape::Int { lo: 1, hi: 3 }), max_card: 3, witness: tlx_layout::SetWitness::Enumerated }),
        ("kind", atom_shape(&["B"])),
        ("tag", Shape::Int { lo: 1, hi: 3 }),
    ]);
    let arm_c = rec_shape(vec![("kind", atom_shape(&["C"])), ("note", atom_shape(&["ok"])), ("score", Shape::Int { lo: 1, hi: 5 })]);
    let union = union_shape(vec![arm_a, arm_b, arm_c]);
    let msgs_shape = Shape::Set { elem: Box::new(union), max_card: 5, witness: tlx_layout::SetWitness::Enumerated };
    let h = Harness::with_shapes(&module("OrderedUnionNestedSets", src), cfg, vec![msgs_shape, Shape::Int { lo: 0, hi: 20 }]);
    assert!(h.notes.is_empty(), "not lowered: {:?}", h.notes);
    assert!(h.node_kinds().contains("OrderedSet"), "expected OrderedSet: {:?}", h.node_kinds());
    for name in ["Step", "PickFirst"] {
        let ir = h.dump(name);
        assert!(!ir.contains("ValField"), "unexpected boxed ValField in {name}:\n{ir}");
    }
    assert!(h.not_native().is_empty(), "unexpected host regions: {:?}", h.not_native());

    let mut report = h.run_reachable(100);
    h.run_random(&mut Rng::new(seed(0x2053)), 100, &mut report);
    report.assert_ok("ordered union with nested sets");
    let (exec, native) = report.totals();
    assert!(exec.agree > 0 && native.agree > 0, "nothing compared\n{}", report.render());
    assert_eq!(exec.wrong + native.wrong, 0, "{}", report.render());
    assert_eq!(native.unsupported, 0, "{}", report.render());

    // Verify exact `-tlc` BFS counts & depth against interpreter.
    let base = model("OrderedUnionNestedSetsBfs", src, cfg);
    let opts = Options { check_deadlock: false, ..Options::default() };
    let irep = explore(&*base, &opts);
    let (_enc, crep) = enc::check(base, &opts, 4).expect("driver");
    assert_eq!(crep.outcome, irep.outcome);
    assert_eq!(crep.stats.distinct, irep.stats.distinct);
    assert_eq!(crep.stats.generated, irep.stats.generated);
    assert_eq!(crep.stats.depth, irep.stats.depth);
}

#[test]
fn encoded_order_incomparable_set_vs_map_union_preserves_tlc_error() {
    // A set whose element shape is `Union([Set, Map])` must NOT silence TLC's
    // incomparable-value error when comparing a `Set` arm with a `Map` arm.
    let src = r#"EXTENDS Integers
VARIABLES bag, out
Init ==
  /\ bag = {{1}, [x \in {1} |-> 2]}
  /\ out = 0
Next ==
  \E x \in bag : out' = 1 /\ UNCHANGED bag
"#;
    let cfg = "INIT Init\nNEXT Next\n";
    let base = model("IncomparableSetMapUnion", src, cfg);
    let opts = Options { check_deadlock: false, ..Options::default() };
    let irep = explore(&*base, &opts);
    assert!(matches!(irep.outcome, Outcome::Error(_)), "expected TLC error in interpreter: {:?}", irep.outcome);
    let (_enc, crep) = enc::check(base, &opts, 4).expect("driver");
    assert!(matches!(crep.outcome, Outcome::Error(_)), "compiled tier silenced Set vs Map error: {:?}", crep.outcome);
}

// ---------------------------------------------------------------------------
// 3. Subtype `sorted_union_into` & Syntactic Perturbations
// ---------------------------------------------------------------------------

#[test]
fn subtype_sorted_union_both_orders_and_let_bindings_zero_val_op() {
    // Exercise:
    // - `messages \cup newMsgs` AND `newMsgs \cup messages` (swapped order)
    // - `LET`-bound `SetMap` (cached via 2 uses) AND `LET`-bound `SetEnum`
    // - Both direct assignment (`sorted_union_into`) AND expression union
    //   (`typed_union`)
    // - 3-arm `Union` of `Record`s in `Set sorted`
    let src = r#"EXTENDS Integers, FiniteSets
VARIABLES messages, total
Dests == 1..2
Init ==
  /\ messages = {
       [kind |-> "Init", slot |-> 0],
       [kind |-> "Ack", dest |-> 1, ok |-> TRUE]
     }
  /\ total = 0
SendRightMap ==
  LET newMsgs == {[kind |-> "Req", dest |-> d, term |-> 1, val |-> d + 10] : d \in Dests}
  IN /\ newMsgs /= {}
     /\ messages' = messages \cup newMsgs
     /\ total' = Cardinality(messages \cup newMsgs)
SendLeftMap ==
  LET newMsgs == {[kind |-> "Req", dest |-> d, term |-> 2, val |-> d + 20] : d \in Dests}
  IN /\ newMsgs /= {}
     /\ messages' = newMsgs \cup messages
     /\ total' = Cardinality(newMsgs \cup messages)
SendRightEnum ==
  LET one == {[kind |-> "Ack", dest |-> 2, ok |-> FALSE]}
  IN /\ one /= {}
     /\ messages' = messages \cup one
     /\ total' = Cardinality(messages \cup one)
SendLeftEnum ==
  LET one == {[kind |-> "Init", slot |-> 1]}
  IN /\ one /= {}
     /\ messages' = one \cup messages
     /\ total' = Cardinality(one \cup messages)
Next == SendRightMap \/ SendLeftMap \/ SendRightEnum \/ SendLeftEnum
"#;
    let cfg = "INIT Init\nNEXT Next\n";
    let arm_init = rec_shape(vec![("kind", atom_shape(&["Init"])), ("slot", Shape::Int { lo: 0, hi: 10000 })]);
    let arm_ack = rec_shape(vec![("dest", Shape::Int { lo: 1, hi: 2 }), ("kind", atom_shape(&["Ack"])), ("ok", Shape::Bool)]);
    let arm_req = rec_shape(vec![
        ("dest", Shape::Int { lo: 1, hi: 2 }),
        ("kind", atom_shape(&["Req"])),
        ("term", Shape::Int { lo: 1, hi: 2 }),
        ("val", Shape::Int { lo: 0, hi: 10000 }),
    ]);
    let union = union_shape(vec![arm_init, arm_ack, arm_req]);
    let msgs_shape = Shape::Set { elem: Box::new(union), max_card: 10, witness: tlx_layout::SetWitness::Enumerated };
    let h = Harness::with_shapes(&module("SubtypeSortedUnion", src), cfg, vec![msgs_shape, Shape::Int { lo: 0, hi: 10 }]);
    assert!(h.notes.is_empty(), "not lowered: {:?}", h.notes);

    let kinds = h.node_kinds();
    assert!(kinds.contains("SortedOp"), "expected SortedOp in lowered IR: {kinds:?}");
    for name in ["SendRightMap", "SendLeftMap", "SendRightEnum", "SendLeftEnum"] {
        let ir = h.dump(name);
        assert!(!ir.contains("ValOp"), "unexpected boxed ValOp in {name}:\n{ir}");
    }
    assert!(h.not_native().is_empty(), "unexpected host regions: {:?}", h.not_native());

    let mut report = h.run_reachable(100);
    h.run_random(&mut Rng::new(seed(0x2054)), 100, &mut report);
    report.assert_ok("subtype sorted_union_into both orders");
    let (exec, native) = report.totals();
    assert!(exec.agree > 0 && native.agree > 0, "nothing compared\n{}", report.render());
    assert_eq!(exec.wrong + native.wrong, 0, "{}", report.render());
    assert_eq!(native.unsupported, 0, "{}", report.render());

    // Full driver check: starts from speculative small `max_card` (pre-run)
    // and widens cleanly on `max_card` overflow, matching interpreter counts.
    let base = model("SubtypeSortedUnionWiden", src, cfg);
    let opts = Options { check_deadlock: false, ..Options::default() };
    let irep = explore(&*base, &opts);
    let (_enc, crep) = enc::check(base, &opts, 8).expect("driver");
    assert_eq!(crep.outcome, irep.outcome);
    assert_eq!(crep.stats.distinct, irep.stats.distinct);
    assert_eq!(crep.stats.generated, irep.stats.generated);
    assert_eq!(crep.stats.depth, irep.stats.depth);
}

#[test]
fn subtype_sorted_union_overflow_triggers_clean_layout_widening() {
    // Pre-run sees small `messages`; full exploration grows `messages` well
    // past initial `max_card` via both `messages \cup newMsgs` and
    // `newMsgs \cup messages` (testing clean layout widening + restart).
    let src = r#"EXTENDS Integers, FiniteSets
VARIABLES messages, step
Init ==
  /\ messages = {[kind |-> "A", id |-> 0]}
  /\ step = 0
GrowRight ==
  /\ step < 5
  /\ LET batch == {[kind |-> "B", id |-> step * 2 + k, payload |-> step + 1000] : k \in 1..2}
     IN /\ batch /= {}
        /\ messages' = messages \cup batch
        /\ step' = step + 1
GrowLeft ==
  /\ step < 5
  /\ LET single == {[kind |-> "C", tag |-> step + 10000, flag |-> TRUE]}
     IN /\ single /= {}
        /\ messages' = single \cup messages
        /\ step' = step + 1
Next == GrowRight \/ GrowLeft
Check == Cardinality(messages) <= 16
"#;
    let cfg = "INIT Init\nNEXT Next\nINVARIANT Check\n";
    let base = model("SubtypeSortedUnionOverflow", src, cfg);
    let opts = Options { check_deadlock: false, ..Options::default() };
    let irep = explore(&*base, &opts);
    let (_enc, crep) = enc::check(base, &opts, 8).expect("driver");
    assert_eq!(crep.outcome, Outcome::Ok);
    assert_eq!(crep.stats.distinct, irep.stats.distinct);
    assert_eq!(crep.stats.generated, irep.stats.generated);
    assert_eq!(crep.stats.depth, irep.stats.depth);
}

#[test]
fn bit_rank_union_to_arm_and_arm_to_union_are_native() {
    // Querying a `Union([RecA, RecB])` value against `Set bitset of RecA`
    // returns `FALSE` natively on `RecB` arms without layout miss; querying
    // a `RecA` value against `Set bitset of Union([RecA, RecB])` ranks natively.
    let src = r#"EXTENDS Integers
VARIABLES sA, sU, cur, foundA, foundU
Init ==
  /\ sA = {[a |-> 1]}
  /\ sU = {[a |-> 1], [b |-> 2]}
  /\ cur = [a |-> 1]
  /\ foundA = FALSE
  /\ foundU = FALSE
SwitchToB ==
  \E k \in 1..2 :
    /\ cur' = [b |-> k]
    /\ foundA' = (cur \in sA)
    /\ foundU' = ([a |-> k] \in sU)
    /\ UNCHANGED <<sA, sU>>
SwitchToA ==
  \E k \in 1..2 :
    /\ cur' = [a |-> k]
    /\ foundA' = (cur \in sA)
    /\ foundU' = ([b |-> k] \in sU)
    /\ UNCHANGED <<sA, sU>>
Next == SwitchToB \/ SwitchToA
"#;
    let cfg = "INIT Init\nNEXT Next\n";
    let rec_a = rec_shape(vec![("a", Shape::Int { lo: 1, hi: 2 })]);
    let rec_b = rec_shape(vec![("b", Shape::Int { lo: 1, hi: 2 })]);
    let u = union_shape(vec![rec_a.clone(), rec_b]);
    let h = Harness::with_shapes(
        &module("UnionBitRank", src),
        cfg,
        vec![
            Shape::Set { elem: Box::new(rec_a), max_card: 2, witness: tlx_layout::SetWitness::Enumerated },
            Shape::Set { elem: Box::new(u.clone()), max_card: 4, witness: tlx_layout::SetWitness::Enumerated },
            u,
            Shape::Bool,
            Shape::Bool,
        ],
    );
    assert!(h.notes.is_empty(), "not lowered: {:?}", h.notes);
    for name in ["SwitchToB", "SwitchToA"] {
        let ir = h.dump(name);
        assert!(!ir.contains("ValOp"), "unexpected boxed ValOp in {name}:\n{ir}");
    }
    assert!(h.not_native().is_empty(), "unexpected host regions: {:?}", h.not_native());

    let mut report = h.run_reachable(80);
    h.run_random(&mut Rng::new(seed(0x2055)), 80, &mut report);
    report.assert_ok("union bit_rank");
    let (exec, native) = report.totals();
    assert!(exec.agree > 0 && native.agree > 0, "{}", report.render());
    assert_eq!(exec.wrong + native.wrong, 0, "{}", report.render());
    assert_eq!(native.unsupported, 0, "{}", report.render());
}

#[test]
fn encoded_order_ranked_union_record_and_tuple_matches_tlc_order() {
    // Non-identity TLC arm order (distinct-length `Record([a, b])` vs `Tuple([Int])`)
    // in `Set sorted` uses `UNION_RANKED` and picks the exact `-tlc` first witness.
    let src = r#"EXTENDS Integers
VARIABLES items, chosen
Init ==
  /\ items = {[a |-> 1, b |-> 1], <<2>>, [a |-> 2, b |-> 1], <<1>>}
  /\ chosen = 0
Pick ==
  LET x == CHOOSE y \in items : TRUE
  IN /\ chosen' = IF x = <<1>> THEN 1 ELSE 2
     /\ UNCHANGED items
Step ==
  \E x \in items :
    /\ chosen' = IF x = <<1>> THEN 1 ELSE 2
    /\ UNCHANGED items
Next == Pick \/ Step
"#;
    let cfg = "INIT Init\nNEXT Next\n";
    let rec = rec_shape(vec![("a", Shape::Int { lo: 1, hi: 10000 }), ("b", Shape::Int { lo: 1, hi: 1 })]);
    let tup = Shape::Tuple(Arc::from(vec![Shape::Int { lo: 1, hi: 10000 }]));
    let u = union_shape(vec![rec, tup]);
    let h = Harness::with_shapes(
        &module("RankedUnionIter", src),
        cfg,
        vec![Shape::Set { elem: Box::new(u), max_card: 4, witness: tlx_layout::SetWitness::Enumerated }, Shape::Int { lo: 0, hi: 2 }],
    );
    assert!(h.notes.is_empty(), "not lowered: {:?}", h.notes);
    assert!(h.node_kinds().contains("OrderedSet"), "expected OrderedSet: {:?}", h.node_kinds());
    assert!(h.not_native().is_empty(), "unexpected host regions: {:?}", h.not_native());

    let mut report = h.run_reachable(50);
    h.run_random(&mut Rng::new(seed(0x2056)), 50, &mut report);
    report.assert_ok("ranked union iteration");
    let (exec, native) = report.totals();
    assert!(exec.agree > 0 && native.agree > 0, "{}", report.render());
    assert_eq!(exec.wrong + native.wrong, 0, "{}", report.render());
    assert_eq!(native.unsupported, 0, "{}", report.render());
}

// ---------------------------------------------------------------------------
// 4. OrderPolicy Enforcement on Non-order_safe Rankable Sets
// ---------------------------------------------------------------------------

fn assert_error_matches_all_backends(name: &str, src: &str, cfg: &str, expected_substr: &str, shapes: Vec<Shape>) {
    let mod_src = module(name, src);
    let opts = Options { workers: 1, check_deadlock: false, ..Options::default() };
    let layout = Arc::new(tlx_layout::Layout::new(shapes));
    for compat in [false, true] {
        let base = Arc::new(spec::load(&mod_src, cfg));
        base.ip.set_compatibility(compat);
        let irep = explore(base.as_ref(), &opts);
        let Outcome::Error(ref want_err) = irep.outcome else {
            panic!("{name} (compat={compat}): expected interpreter error, got {:?}", irep.outcome);
        };
        assert!(
            want_err.message.to_lowercase().contains(&expected_substr.to_lowercase()),
            "{name} (compat={compat}): expected {expected_substr:?} in interpreter error, got: {:?}",
            want_err
        );
        for paranoid in [false, true] {
            for (backend, settings) in crate::support::backends(paranoid) {
                let em = tlx_compile::enc::EncModel::new(base.clone(), layout.clone(), vec![], &settings);
                let got = explore(&em, &opts);
                let Outcome::Error(ref got_err) = got.outcome else {
                    panic!("{name} (compat={compat} paranoid={paranoid} {backend}): expected error, got {:?}", got.outcome);
                };
                assert!(
                    got_err.message.to_lowercase().contains(&expected_substr.to_lowercase()),
                    "{name} (compat={compat} paranoid={paranoid} {backend}): expected {expected_substr:?}, got: {:?}",
                    got_err
                );
            }
        }
    }
}

fn bitset_of_bitsets_shape() -> Shape {
    let inner = Shape::Set { elem: Box::new(Shape::Int { lo: 1, hi: 3 }), max_card: 3, witness: tlx_layout::SetWitness::Enumerated };
    Shape::Set { elem: Box::new(inner), max_card: 8, witness: tlx_layout::SetWitness::Enumerated }
}

#[test]
fn order_policy_non_order_safe_quantifiers_preserve_short_circuit_errors() {
    // Bitset-of-bitsets `S = {{1, 2}, {3}, {1, 2, 3}}`: bitmask rank order
    // visits `{1, 2}` (0b011 = 3) before `{3}` (0b100 = 4), whereas TLC order
    // visits `{3}` (cardinality 1) first. Fallible short-circuiting `\E`, `\A`,
    // and `quant_opt` (hoisted guard + peeled multi-bound) must emit
    // `OrderedSet` and report DivisionByZero across all backends + paranoid.
    let cases = [
        ("OrderPolicyExistsShortCircuit", "Inv == \\E x \\in S : IF x = {1, 2} THEN TRUE ELSE (1 \\div 0 = 0)"),
        ("OrderPolicyForallShortCircuit", "Inv == \\A x \\in S : IF x = {1, 2} THEN FALSE ELSE (1 \\div 0 = 0)"),
        ("OrderPolicyQuantOptHoist", "Inv == \\E x \\in S : flag /\\ (IF x = {1, 2} THEN TRUE ELSE (1 \\div 0 = 0))"),
        ("OrderPolicyQuantOptPeel", "Inv == \\E y \\in 1..2, x \\in S : (IF x = {1, 2} THEN TRUE ELSE (1 \\div 0 = 0)) /\\ y = 1"),
    ];
    let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";
    for (name, inv) in cases {
        let src = format!(
            r#"EXTENDS Integers
VARIABLES S, flag
Init == S = {{{{1, 2}}, {{3}}, {{1, 2, 3}}}} /\ flag = TRUE
Next == UNCHANGED <<S, flag>>
{inv}
"#
        );
        let h = Harness::with_shapes(&module(name, &src), cfg, vec![bitset_of_bitsets_shape(), Shape::Bool]);
        assert!(h.notes.is_empty(), "{name}: lowering notes: {:?}", h.notes);
        assert!(h.node_kinds().contains("OrderedSet"), "{name}: expected OrderedSet in {:?}", h.node_kinds());
        assert_error_matches_all_backends(name, &src, cfg, "\\div is 0", vec![bitset_of_bitsets_shape(), Shape::Bool]);
    }
}

#[test]
fn order_policy_set_map_filter_choose_preserve_effects_strings_and_first_error() {
    let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";

    // 1. `TLCSet` mutation order in 1-bound SetMap, 2-bound SetMap, and
    //    SetFilter over `S = {{1, 2}, {3}}`: TLC visits `{3}` first, then
    //    `{1, 2}`, so final `TLCGet(1)` reflects `{1, 2}` (not `{3}`).
    let tlc_set_cases = [
        (
            "OrderPolicySetMap1TlcSet",
            r#"Inv ==
  /\ ({IF TLCSet(1, Cardinality(x)) THEN Cardinality(x) ELSE 0 : x \in S} = {1, 2})
  /\ (TLCGet(1) = 2)"#,
        ),
        (
            "OrderPolicySetMap2TlcSet",
            r#"Inv ==
  /\ ({IF TLCSet(1, Cardinality(x) * 10 + y) THEN Cardinality(x) + y ELSE 0 : y \in {1, 2}, x \in S} = {2, 3, 4})
  /\ (TLCGet(1) = 22)"#,
        ),
        (
            "OrderPolicySetFilterTlcSet",
            r#"Inv ==
  /\ ({x \in S : TLCSet(1, Cardinality(x))} = S)
  /\ (TLCGet(1) = 2)"#,
        ),
    ];
    for (name, inv) in tlc_set_cases {
        let src = format!(
            r#"EXTENDS Integers, FiniteSets, TLC
VARIABLE S
Init == S = {{{{1, 2}}, {{3}}}}
Next == S' = S
{inv}
"#
        );
        let mod_src = module(name, &src);
        let h = Harness::with_shapes(&mod_src, cfg, vec![bitset_of_bitsets_shape()]);
        crate::support::assert_explore_all_backends_and_paranoid(&mod_src, cfg, &h.layout, name);
    }

    // 2. `-tlc` `ToString` string-creation order in 1-bound SetMap, 2-bound
    //    SetMap, and SetFilter over `S = {{1, 2}, {3}}`: compute `{BASE} + 1`
    //    and `{BASE} + 2` dynamically (never writing them as source tokens,
    //    which the parser interns in parse order) with a fresh base per run so
    //    each tier genuinely proves `{3}` is interned before `{1, 2}`.
    let string_cases: &[(&str, &str)] = &[
        (
            "OrderPolicySetMap1ToString",
            r#"Inv ==
  /\ ({IF ToString({BASE} + Cardinality(x)) # "" THEN Cardinality(x) ELSE 0 : x \in S} = {1, 2})
  /\ (CHOOSE s \in {ToString({BASE} + 2), ToString({BASE} + 1)} : TRUE) = ToString({BASE} + 1)"#,
        ),
        (
            "OrderPolicySetMap2ToString",
            r#"Inv ==
  /\ ({IF ToString({BASE} + Cardinality(x)) # "" THEN Cardinality(x) + y ELSE 0 : y \in {1, 2}, x \in S} = {2, 3, 4})
  /\ (CHOOSE s \in {ToString({BASE} + 2), ToString({BASE} + 1)} : TRUE) = ToString({BASE} + 1)"#,
        ),
        (
            "OrderPolicySetFilterToString",
            r#"Inv ==
  /\ ({x \in S : ToString({BASE} + Cardinality(x)) # ""} = S)
  /\ (CHOOSE s \in {ToString({BASE} + 2), ToString({BASE} + 1)} : TRUE) = ToString({BASE} + 1)"#,
        ),
    ];
    let opts = Options { workers: 1, check_deadlock: false, ..Options::default() };
    let layout = Arc::new(tlx_layout::Layout::new(vec![bitset_of_bitsets_shape()]));
    let mut seq_base: u64 = 81_100_000;
    for (name, inv_tmpl) in string_cases {
        let make_spec = |b: u64| {
            let inv = inv_tmpl.replace("{BASE}", &b.to_string());
            module(
                name,
                &format!(
                    r#"EXTENDS Integers, FiniteSets, TLC
VARIABLE S
Init == S = {{{{1, 2}}, {{3}}}}
Next == S' = S
{inv}
"#
                ),
            )
        };
        let interp_src = make_spec(seq_base);
        seq_base += 100;
        let ibase = Arc::new(spec::load(&interp_src, cfg));
        ibase.ip.set_compatibility(true);
        let irep = explore(ibase.as_ref(), &opts);
        assert_eq!(irep.outcome, Outcome::Ok, "{name}: interpreter failed: {:?}", irep.outcome);
        for paranoid in [false, true] {
            for (backend, settings) in crate::support::backends(paranoid) {
                let run_src = make_spec(seq_base);
                seq_base += 100;
                let base = Arc::new(spec::load(&run_src, cfg));
                base.ip.set_compatibility(true);
                let em = tlx_compile::enc::EncModel::new(base, layout.clone(), vec![], &settings);
                let got = explore(&em, &opts);
                assert_eq!(got.outcome, Outcome::Ok, "{name} paranoid={paranoid} {backend}: {:?}", got.outcome);
            }
        }
    }

    // 3. First-error order (`Assert(FALSE, "first_err")` on `{3}` vs `1 \div 0`
    //    on `{1, 2}`) in 1-bound SetMap, 2-bound SetMap, SetFilter, and
    //    `unique_choice` (`P(x) /\ \A y \in S : P(y) => y = x`).
    let first_error_cases = [
        (
            "OrderPolicySetMap1FirstError",
            r#"Inv == {IF x = {3} THEN IF Assert(FALSE, "first_err") THEN 1 ELSE 0 ELSE 1 \div 0 : x \in S} = {1}"#,
        ),
        (
            "OrderPolicySetMap2FirstError",
            r#"Inv == {IF x = {3} THEN IF Assert(FALSE, "first_err") THEN y ELSE 0 ELSE 1 \div 0 : y \in {1, 2}, x \in S} = {1}"#,
        ),
        ("OrderPolicySetFilterFirstError", r#"Inv == {x \in S : IF x = {3} THEN Assert(FALSE, "first_err") ELSE (1 \div 0 = 0)} = S"#),
        (
            "OrderPolicyUniqueChoiceFirstError",
            r#"P(x) == IF x = {3} THEN Assert(FALSE, "first_err") ELSE (1 \div 0 = 0)
Inv == (CHOOSE x \in S : P(x) /\ \A y \in S : P(y) => y = x) = {3}"#,
        ),
    ];
    for (name, inv) in first_error_cases {
        let src = format!(
            r#"EXTENDS Integers, TLC
VARIABLE S
Init == S = {{{{1, 2}}, {{3}}}}
Next == S' = S
{inv}
"#
        );
        assert_error_matches_all_backends(name, &src, cfg, "first_err", vec![bitset_of_bitsets_shape()]);
    }

    // 4. `verified_choose` over a non-orderable set of `Shape::Map` (where
    //    `encoded_order::plan` is `None` so `typed_iter_in(s, false)` is `Ty::Val`
    //    and `typed_iter_in(s, true)` is `Ty::Enc`): fallible & volatile
    //    predicates must NOT enter `verified_choose` (must preserve TLC order
    //    and single evaluation).
    let verified_src = r#"EXTENDS Integers, TLC
VARIABLE S
Init == S = {[k \in {1, 2} |-> k], [k \in {3} |-> k]}
Next == S' = S
Inv ==
  /\ ((CHOOSE f \in S : IF DOMAIN f = {3} THEN TRUE ELSE (1 \div 0 = 0)) = [k \in {3} |-> 3])
  /\ ((CHOOSE f \in S : TLCSet(1, IF DOMAIN f = {3} THEN 1 ELSE 2) /\ DOMAIN f = {1, 2}) = [k \in {1, 2} |-> k])
  /\ (TLCGet(1) = 2)
"#;
    let map_shape = Shape::Map {
        key: Box::new(Shape::Int { lo: 1, hi: 3 }),
        range: Box::new(Shape::Int { lo: 1, hi: 3 }),
        max_card: 3,
        witness: tlx_layout::FcnWitness::Enumerated,
    };
    let set_of_maps = Shape::Set { elem: Box::new(map_shape), max_card: 4, witness: tlx_layout::SetWitness::Enumerated };
    let mod_v = module("OrderPolicyVerifiedChoose", verified_src);
    let h_v = Harness::with_shapes(&mod_v, cfg, vec![set_of_maps]);
    crate::support::assert_explore_all_backends_and_paranoid(&mod_v, cfg, &h_v.layout, "OrderPolicyVerifiedChoose");
}

#[test]
fn order_policy_total_pure_predicates_skip_ordered_set() {
    // Positive control: total, pure, string-free `\E`, `\A`, `SetFilter`,
    // 1-bound & 2-bound `SetMap`, and `unique_choice` over bitset-of-bitsets
    // `S = {{1, 2}, {3}, {1, 2, 3}}` must still iterate WITHOUT `OrderedSet`.
    let src = r#"EXTENDS Integers, FiniteSets
VARIABLES S, flag
Init == S = {{1, 2}, {3}, {1, 2, 3}} /\ flag = TRUE
Next == UNCHANGED <<S, flag>>
InvExists == \E x \in S : 2 \in x
InvForall == \A x \in S : Cardinality(x) >= 1
InvOpt == \E x \in S : flag /\ (3 \in x)
InvFilter == {x \in S : 2 \in x} = {{1, 2}, {1, 2, 3}}
InvMap1 == {Cardinality(x) : x \in S} = {1, 2, 3}
InvMap2 == {Cardinality(x) + y : y \in {1, 2}, x \in S} = {2, 3, 4, 5}
InvUnique == (CHOOSE x \in S : (x = {3}) /\ \A y \in S : (y = {3}) => y = x) = {3}
"#;
    let cfg = "INIT Init\nNEXT Next\nINVARIANT InvExists InvForall InvOpt InvFilter InvMap1 InvMap2 InvUnique\nCHECK_DEADLOCK FALSE\n";
    let mod_src = module("OrderPolicyTotalPureNoOrderedSet", src);
    let h = Harness::with_shapes(&mod_src, cfg, vec![bitset_of_bitsets_shape(), Shape::Bool]);
    assert!(h.notes.is_empty(), "lowering notes: {:?}", h.notes);
    assert!(
        !h.node_kinds().contains("OrderedSet"),
        "total pure predicates over bitset-of-bitsets should skip OrderedSet, got: {:?}",
        h.node_kinds()
    );
    assert!(h.not_native().is_empty(), "unexpected host regions: {:?}", h.not_native());
    crate::support::assert_explore_all_backends_and_paranoid(&mod_src, cfg, &h.layout, "OrderPolicyTotalPureNoOrderedSet");
}

#[test]
fn order_policy_unique_choose_union_field_ordered_retry_verifies_ir() {
    // Regression for CHOOSE ordered retry when the domain is a union-valued
    // record field narrowed via `set_operand -> narrow_union -> share` whose
    // element type changes to boxed `Ty::Val` under `TlcOrder`: rebuilding the
    // ordered source AFTER `frame.restore(mark)` must not leave any discarded
    // temporary references in the verified IR.
    let src = r#"EXTENDS Integers
VARIABLE r
Init == r = [active |-> TRUE, s |-> {[k \in {1, 2} |-> k], [k \in {30000} |-> k]}]
Next == r' = [active |-> FALSE, s |-> FALSE]
P(f) == DOMAIN f = {30000}
Inv == r.active => (CHOOSE x \in r.s : P(x) /\ \A y \in r.s : P(y) => y = x) = [k \in {30000} |-> k]
"#;
    let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";
    let mod_src = module("OrderPolicyChooseUnionRetry", src);
    // Inferred layout via `Harness::new` (runs hard IR verification).
    let h = Harness::new(&mod_src, cfg);
    h.run_reachable(10).assert_ok("OrderPolicyChooseUnionRetry");
    crate::support::assert_explore_all_backends_and_paranoid(&mod_src, cfg, &h.layout, "OrderPolicyChooseUnionRetry");
}
