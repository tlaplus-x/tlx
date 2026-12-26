//! Native `Bags` and `BagsExt` lowering tests over dense (`map_dims`) and
//! sorted (`sorted_map_dims`) `Shape::Map` encodings across closure, Cranelift
//! JIT, and generated C backends under `TLX_PARANOID=1`.

use std::sync::Arc;

use tlx_compile::enc::{check, EncModel};
use tlx_compile::settings::Settings;
use tlx_layout::{FcnWitness, Shape};
use tlx_runtime::{explore, Options, Outcome};
use tlx_testkit::diff::{DiffReport, Harness};
use tlx_testkit::{module, seed, Rng};

const CFG: &str = "INIT Init\nNEXT Next\nINVARIANT Inv\n";
const CFG_NO_DEADLOCK: &str = "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";

/// Assert full-BFS agreement between `InterpModel` and `EncModel` across
/// closure (`TLX_NO_NATIVE=1, TLX_JIT=0`), generated C (`TLX_JIT=0, TLX_CC_DELAY_MS=0`),
/// and Cranelift JIT (`TLX_JIT=1`), all with `TLX_PARANOID=1`.
fn assert_all_backends_paranoid_opts(name: &str, body: &str, cfg: &str, shapes: Option<Vec<Shape>>, opts: &Options) {
    let src = module(name, body);
    let h = match shapes {
        Some(s) => Harness::with_shapes(&src, cfg, s),
        None => Harness::new(&src, cfg),
    };
    let want = explore(&h.base, opts);

    let mut configs: Vec<(&str, &[(&str, &str)])> = vec![
        ("closure", &[("TLX_NO_NATIVE", "1"), ("TLX_JIT", "0"), ("TLX_PARANOID", "1")]),
        ("c", &[("TLX_JIT", "0"), ("TLX_CC_DELAY_MS", "0"), ("TLX_PARANOID", "1")]),
    ];
    #[cfg(feature = "jit")]
    configs.push(("jit", &[("TLX_JIT", "1"), ("TLX_PARANOID", "1")]));

    for (label, env) in configs {
        let settings = Settings::from_lookup(|k| env.iter().find(|(n, _)| *n == k).map(|(_, v)| v.to_string())).expect("settings");
        let base = Arc::new(tlx_testkit::spec::load(&src, cfg));
        let model = EncModel::new(base, h.layout.clone(), Vec::new(), &settings);
        let got = explore(&model, opts);
        assert_eq!(
            (got.stats.distinct, got.stats.generated, got.stats.depth),
            (want.stats.distinct, want.stats.generated, want.stats.depth),
            "{name} [{label}]: stats mismatch vs interp (notes: {:?})",
            model.notes
        );
        assert_eq!(
            format!("{:?}", got.outcome),
            format!("{:?}", want.outcome),
            "{name} [{label}]: outcome mismatch vs interp (notes: {:?})",
            model.notes
        );
    }
}

fn assert_all_backends_paranoid(name: &str, body: &str, cfg: &str, shapes: Option<Vec<Shape>>) {
    assert_all_backends_paranoid_opts(name, body, cfg, shapes, &Options::default());
}

/// Assert zero `ValOp` and zero `Interp` nodes across all lowered functions,
/// plus differential agreement on reachable and random states.
fn assert_zero_boxed_and_diff(h: &Harness, name: &str, seed_tag: u64) {
    let kinds = h.node_kinds();
    assert!(!kinds.contains("ValOp"), "{name}: unexpected ValOp in IR: {kinds:?}\n{}", h.dump("Next"));
    assert!(!kinds.contains("Interp"), "{name}: unexpected Interp in IR: {kinds:?}\n{}", h.dump("Next"));
    assert!(h.notes.is_empty(), "{name}: lowering notes: {:?}", h.notes);
    assert!(h.not_native().is_empty(), "{name}: not native: {:?}", h.not_native());
    assert!(!h.native.mixed_init, "{name}: Init has host regions");
    assert!(h.native.mixed_actions.iter().all(|m| !m), "{name}: actions have host regions: {:?}", h.native.mixed_actions);
    assert!(h.native.mixed_invariants.iter().all(|m| !m), "{name}: invariants have host regions: {:?}", h.native.mixed_invariants);

    let mut rep: DiffReport = h.run_reachable(400);
    h.run_random(&mut Rng::new(seed(seed_tag)), 200, &mut rep);
    rep.assert_ok(name);
    let (exec, native) = rep.totals();
    assert!(exec.agree > 0 && native.agree > 0, "{name}: nothing compared\n{}", rep.render());
    assert!(exec.wrong == 0 && native.wrong == 0, "{name}: mismatch\n{}", rep.render());
}

// ---------------------------------------------------------------------------
// 1. Dense `Shape::Map` full bag suite
// ---------------------------------------------------------------------------

const DENSE_BAGS: &str = r#"EXTENDS Naturals, Sequences, Bags, BagsExt
VARIABLES b, b2, s, seq

Init ==
  /\ b = EmptyBag
  /\ b2 = SetToBag({1, 2})
  /\ s = {1, 3}
  /\ seq = <<>>

AddSingle ==
  \E x \in 1..3 :
    /\ BagCardinality(b) < 4
    /\ b' = b (+) SetToBag({x})
    /\ UNCHANGED <<b2, s, seq>>

AddDupLiteral ==
  \E x \in 1..3 :
    /\ BagCardinality(b) < 4
    /\ b' = b (+) SetToBag({x, x})
    /\ UNCHANGED <<b2, s, seq>>

AddMapFilter ==
  /\ BagCardinality(b) < 2
  /\ b' = b (+) SetToBag({x : x \in {y \in s : y > 1}})
  /\ UNCHANGED <<b2, s, seq>>

AddFromSet ==
  /\ BagCardinality(b) = 0
  /\ b' = SetToBag(s)
  /\ UNCHANGED <<b2, s, seq>>

AddGeneral ==
  /\ BagCardinality(b) < 2
  /\ b' = b (+) b2
  /\ UNCHANGED <<b2, s, seq>>

SubPartialAndCancel ==
  \E x \in 1..3 :
    /\ BagIn(x, b)
    /\ b' = b (-) SetToBag({x})
    /\ UNCHANGED <<b2, s, seq>>

SubDupLiteral ==
  \E x \in 1..3 :
    /\ CopiesIn(x, b) >= 2
    /\ b' = b (-) SetToBag({x, x})
    /\ UNCHANGED <<b2, s, seq>>

SubOverAndGeneral ==
  /\ BagCardinality(b) > 0
  /\ b' = b (-) (b2 (+) b2 (+) b2)
  /\ UNCHANGED <<b2, s, seq>>

FoldIntoSeq ==
  /\ BagCardinality(b) <= 4
  /\ seq' = FoldBag(LAMBDA acc, x : Append(acc, x), <<>>, b)
  /\ UNCHANGED <<b, b2, s>>

Next ==
  \/ AddSingle
  \/ AddDupLiteral
  \/ AddMapFilter
  \/ AddFromSet
  \/ AddGeneral
  \/ SubPartialAndCancel
  \/ SubDupLiteral
  \/ SubOverAndGeneral
  \/ FoldIntoSeq

Inv ==
  /\ IsABag(b)
  /\ BagToSet(b) \subseteq 1..3
  /\ \A x \in 1..4 : (BagIn(x, b) <=> CopiesIn(x, b) > 0)
  /\ SetToBag(BagToSet(b)) \sqsubseteq b
  /\ EmptyBag \sqsubseteq b
  /\ (b (-) b) = EmptyBag
  /\ BagCardinality(b) <= 5
  /\ FoldBag(LAMBDA acc, x : acc * 10 + x, 0, b) >= 0
  /\ Len(seq) <= 4
"#;

#[test]
fn dense_bags_suite_is_fully_native_across_all_backends() {
    let h = Harness::new(&module("DenseBags", DENSE_BAGS), CFG);
    let kinds = h.node_kinds();
    assert!(kinds.contains("MapDel"), "dense BagDiff did not lower MapDel: {kinds:?}");
    assert!(kinds.contains("IterFold"), "FoldBag did not lower IterFold: {kinds:?}");
    assert_zero_boxed_and_diff(&h, "DenseBags", 0xb461);
    assert_all_backends_paranoid("DenseBagsParanoid", DENSE_BAGS, CFG, None);
}

// ---------------------------------------------------------------------------
// 2. Sorted `Shape::Map` full bag suite (large record / union keys)
// ---------------------------------------------------------------------------

/// Message keys are records with a wide `payload: 0..2000` field (exceeding
/// dense map capacity) and a `kind` string field (non-order-safe composite),
/// forcing `sorted_map_dims` AND `SortedMapKeys` with an `encoded_order::plan`
/// for `FoldBag`.
const SORTED_BAGS: &str = r#"EXTENDS Naturals, Sequences, Bags, BagsExt
VARIABLES msgs, aux, log

MsgA(t, p) == [kind |-> "Vote", term |-> t, payload |-> p]
MsgB(t, p) == [kind |-> "App", term |-> t, payload |-> p, ok |-> TRUE]

Init ==
  /\ msgs = EmptyBag
  /\ aux = SetToBag({MsgA(1, 100), MsgB(2, 500)})
  /\ log = <<>>

SendA ==
  \E t \in 1..2 :
    /\ BagCardinality(msgs) < 4
    /\ msgs' = msgs (+) SetToBag({MsgA(t, t * 100)})
    /\ UNCHANGED <<aux, log>>

SendDup ==
  /\ BagCardinality(msgs) < 4
  /\ msgs' = msgs (+) SetToBag({MsgB(1, 200), MsgB(1, 200)})
  /\ UNCHANGED <<aux, log>>

SendSetMap ==
  /\ BagCardinality(msgs) < 2
  /\ msgs' = msgs (+) SetToBag({MsgA(t, t * 100) : t \in {k \in 1..2 : k = 1}})
  /\ UNCHANGED <<aux, log>>

MergeGeneral ==
  /\ BagCardinality(msgs) < 2
  /\ msgs' = msgs (+) aux
  /\ UNCHANGED <<aux, log>>

DiscardOne ==
  \E m \in BagToSet(msgs) :
    /\ msgs' = msgs (-) SetToBag({m})
    /\ UNCHANGED <<aux, log>>

DiscardGeneral ==
  /\ BagCardinality(msgs) > 0
  /\ msgs' = msgs (-) (aux (+) aux)
  /\ UNCHANGED <<aux, log>>

DiscardGuarded ==
  /\ BagCardinality(msgs) > 0
  /\ LET a == SetToBag({MsgA(1, 100)})
     IN \E m \in BagToSet(msgs) :
          /\ (a (-) SetToBag({m, m})) \sqsubseteq a
          /\ UNCHANGED <<msgs, aux, log>>

FoldTerms ==
  /\ BagCardinality(msgs) <= 4
  /\ log' = FoldBag(LAMBDA acc, m : Append(acc, m.term), <<>>, msgs)
  /\ UNCHANGED <<msgs, aux>>

Next ==
  \/ SendA
  \/ SendDup
  \/ SendSetMap
  \/ MergeGeneral
  \/ DiscardOne
  \/ DiscardGeneral
  \/ DiscardGuarded
  \/ FoldTerms

Inv ==
  /\ IsABag(msgs)
  /\ \A m \in BagToSet(msgs) : BagIn(m, msgs) /\ CopiesIn(m, msgs) >= 1
  /\ CopiesIn(MsgA(1, 999), msgs) = 0
  /\ ~BagIn(MsgA(1, 999), msgs)
  /\ SetToBag(BagToSet(msgs)) \sqsubseteq msgs
  /\ (msgs (-) msgs) = EmptyBag
  /\ BagCardinality(msgs) <= 5
  /\ FoldBag(LAMBDA acc, m : acc * 7 + m.term, 0, msgs) >= 0
  /\ Len(log) <= 4
"#;

#[test]
fn sorted_bags_suite_is_fully_native_across_all_backends() {
    let h = Harness::new(&module("SortedBags", SORTED_BAGS), CFG);
    let kinds = h.node_kinds();
    assert!(kinds.contains("SortedMapDel"), "sorted BagDiff did not lower SortedMapDel: {kinds:?}");
    assert!(kinds.contains("IterFold"), "sorted FoldBag did not lower IterFold: {kinds:?}");
    assert_zero_boxed_and_diff(&h, "SortedBags", 0xb462);
    assert_all_backends_paranoid("SortedBagsParanoid", SORTED_BAGS, CFG, None);
}

// ---------------------------------------------------------------------------
// 3. Witness preservation (`CODE-09`) on `FcnWitness::Dynamic` maps
// ---------------------------------------------------------------------------

/// `b` alternates between `<<>>` (`Tuple` witness `0`) and bags (`Enumerated`
/// witness `1`). `[res EXCEPT !["a"] = 1]` succeeds on `EmptyBag` (enumerated)
/// and fails with TLC's tuple-index error on `<<>>`, directly observing the
/// dynamic witness word after `(-)`, `(+)`, and `SetToBag({})`.
const DYNAMIC_WITNESS_DENSE: &str = r#"EXTENDS Naturals, Bags
VARIABLES b, flag

Init == b = <<>> /\ flag = 0

MakeBag == flag = 0 /\ b' = SetToBag({1}) /\ flag' = 1
CancelToEmpty == flag = 1 /\ b' = (b (-) SetToBag({1})) /\ flag' = 2
DiffAbsentFromTuple == flag = 0 /\ b' = (b (-) SetToBag({2})) /\ flag' = 2
CupEmptyFromTuple == flag = 0 /\ b' = (b (+) SetToBag({})) /\ flag' = 2
SetToBagEmpty == flag = 0 /\ b' = SetToBag({}) /\ flag' = 2
CheckWitness == flag = 2 /\ b' = [b EXCEPT !["a"] = 1] /\ flag' = 3

Next == MakeBag \/ CancelToEmpty \/ DiffAbsentFromTuple \/ CupEmptyFromTuple \/ SetToBagEmpty \/ CheckWitness
Inv == flag \in 0..3 /\ IsABag(b)
"#;

const DYNAMIC_WITNESS_SORTED: &str = r#"EXTENDS Naturals, Bags
VARIABLES b, flag

Init == b = <<>> /\ flag = 0

MakeBag == flag = 0 /\ b' = SetToBag({1000}) /\ flag' = 1
CancelToEmpty == flag = 1 /\ b' = (b (-) SetToBag({1000})) /\ flag' = 2
DiffAbsentFromTuple == flag = 0 /\ b' = (b (-) SetToBag({2000})) /\ flag' = 2
CupEmptyFromTuple == flag = 0 /\ b' = (b (+) SetToBag({})) /\ flag' = 2
SetToBagEmpty == flag = 0 /\ b' = SetToBag({}) /\ flag' = 2
CheckWitness == flag = 2 /\ b' = [b EXCEPT !["a"] = 1] /\ flag' = 3

Next == MakeBag \/ CancelToEmpty \/ DiffAbsentFromTuple \/ CupEmptyFromTuple \/ SetToBagEmpty \/ CheckWitness
Inv == flag \in 0..3 /\ IsABag(b)
"#;

#[test]
fn dynamic_witness_preserved_for_dense_and_sorted_bags() {
    let dense_shapes = vec![
        Shape::Map {
            key: Box::new(Shape::Int { lo: 1, hi: 3 }),
            range: Box::new(Shape::Int { lo: 1, hi: 2 }),
            max_card: 3,
            witness: FcnWitness::Dynamic,
        },
        Shape::Int { lo: 0, hi: 3 },
    ];
    let sorted_shapes = vec![
        Shape::Map {
            key: Box::new(Shape::Int { lo: 1, hi: 5000 }),
            range: Box::new(Shape::Int { lo: 1, hi: 2 }),
            max_card: 3,
            witness: FcnWitness::Dynamic,
        },
        Shape::Int { lo: 0, hi: 3 },
    ];
    assert_all_backends_paranoid("DynWitnessDense", DYNAMIC_WITNESS_DENSE, CFG, Some(dense_shapes));
    assert_all_backends_paranoid("DynWitnessSorted", DYNAMIC_WITNESS_SORTED, CFG, Some(sorted_shapes));
}

// ---------------------------------------------------------------------------
// 4. Layout widening on count `hi` and `max_card` overflow
// ---------------------------------------------------------------------------

const WIDEN_BAGS: &str = r#"EXTENDS Naturals, Bags
VARIABLES dense, sorted, step

Init == dense = EmptyBag /\ sorted = EmptyBag /\ step = 0

GrowCount ==
  /\ step < 12
  /\ dense' = dense (+) SetToBag({1})
  /\ sorted' = sorted (+) SetToBag({[id |-> 1, payload |-> 1000]})
  /\ step' = step + 1

GrowCard ==
  /\ step < 8
  /\ dense' = dense (+) SetToBag({step + 1})
  /\ sorted' = sorted (+) SetToBag({[id |-> step + 1, payload |-> 1000 + step]})
  /\ step' = step + 1

Next == GrowCount \/ GrowCard
Inv == IsABag(dense) /\ IsABag(sorted) /\ BagCardinality(dense) = step /\ BagCardinality(sorted) = step
"#;

#[test]
fn bag_layout_widening_matches_interp() {
    let src = module("WidenBags", WIDEN_BAGS);
    let base = Arc::new(tlx_testkit::spec::load(&src, CFG_NO_DEADLOCK));
    let opts = Options { check_deadlock: false, ..Options::default() };
    let want = explore(base.as_ref(), &opts);
    assert!(matches!(want.outcome, Outcome::Ok), "interp outcome: {:?}", want.outcome);

    // 1. Tight initial layout (`hi = 2, max_card = 2`) must trigger a clean LayoutMiss
    //    when counts or cardinality grow past speculated bounds.
    let tight_shapes = vec![
        Shape::Map {
            key: Box::new(Shape::Int { lo: 1, hi: 8 }),
            range: Box::new(Shape::Int { lo: 1, hi: 2 }),
            max_card: 2,
            witness: FcnWitness::Enumerated,
        },
        Shape::Map {
            key: Box::new(Shape::Record(
                vec![
                    (tlx_value::Sym::new("id"), Shape::Int { lo: 1, hi: 8 }),
                    (tlx_value::Sym::new("payload"), Shape::Int { lo: 1000, hi: 2000 }),
                ]
                .into(),
            )),
            range: Box::new(Shape::Int { lo: 1, hi: 2 }),
            max_card: 2,
            witness: FcnWitness::Enumerated,
        },
        Shape::Int { lo: 0, hi: 12 },
    ];
    let tight_layout = Arc::new(tlx_layout::Layout::new(tight_shapes));
    let settings = Settings::from_lookup(|k| (k == "TLX_PARANOID").then(|| "1".to_string())).expect("settings");
    let tight_model = EncModel::new(base.clone(), tight_layout, Vec::new(), &settings);
    let tight_res = explore(&tight_model, &opts);
    assert!(
        matches!(&tight_res.outcome, Outcome::Error(e) if e.kind == tlx_runtime::ErrorKind::LayoutMiss),
        "expected LayoutMiss on tight bag layout, got {:?}",
        tight_res.outcome
    );

    // 2. Full driver (`check`) widens cleanly and matches `-no-compile` / InterpModel.
    let (_model, got) = check(base, &opts, 12).expect("compiled check with layout widening");
    assert!(matches!(got.outcome, Outcome::Ok), "compiled outcome: {:?}", got.outcome);
    assert_eq!(
        (got.stats.distinct, got.stats.generated, got.stats.depth),
        (want.stats.distinct, want.stats.generated, want.stats.depth),
        "layout widening stats mismatch vs interp"
    );
}

// ---------------------------------------------------------------------------
// 5. Negative non-bag error tests (0 and -1 entries)
// ---------------------------------------------------------------------------

fn assert_non_bag_matches_interp(name: &str, body: &str, expect_error: bool) {
    let src = module(name, body);
    let opts = Options { check_deadlock: false, ..Options::default() };
    let base = Arc::new(tlx_testkit::spec::load(&src, CFG_NO_DEADLOCK));
    let want = explore(base.as_ref(), &opts);
    if expect_error {
        assert!(matches!(want.outcome, Outcome::Error(_)), "{name}: expected TLC error in interp, got {:?}", want.outcome);
    } else {
        assert!(matches!(want.outcome, Outcome::Ok), "{name}: expected Ok in interp, got {:?}", want.outcome);
    }
    let shapes = vec![
        Shape::Map {
            key: Box::new(Shape::Int { lo: 1, hi: 2 }),
            range: Box::new(Shape::Int { lo: -1, hi: 3 }),
            max_card: 2,
            witness: FcnWitness::Enumerated,
        },
        Shape::Map {
            key: Box::new(Shape::Int { lo: 1, hi: 5000 }),
            range: Box::new(Shape::Int { lo: -1, hi: 3 }),
            max_card: 2,
            witness: FcnWitness::Enumerated,
        },
    ];
    assert_all_backends_paranoid_opts(name, body, CFG_NO_DEADLOCK, Some(shapes), &opts);
}

#[test]
fn non_bag_zero_and_negative_entries_match_tlc_errors() {
    // (+) rejects 0 and -1 entries on both dense and sorted maps.
    for (label, val) in [("Zero", "0"), ("Neg", "-1")] {
        let cup_dense = format!(
            r#"EXTENDS Integers, TLC, Bags
VARIABLES d, s
Init == d = (1 :> {val}) /\ s = (1000 :> 1)
Next == d' = (d (+) SetToBag({{1}})) /\ UNCHANGED s
Inv == TRUE
"#
        );
        assert_non_bag_matches_interp(&format!("NonBagCupDense{label}"), &cup_dense, true);

        let cup_sorted = format!(
            r#"EXTENDS Integers, TLC, Bags
VARIABLES d, s
Init == d = (1 :> 1) /\ s = (1000 :> {val})
Next == s' = (s (+) SetToBag({{1000}})) /\ UNCHANGED d
Inv == TRUE
"#
        );
        assert_non_bag_matches_interp(&format!("NonBagCupSorted{label}"), &cup_sorted, true);

        // BagCardinality rejects 0 and -1 entries.
        let card_dense = format!(
            r#"EXTENDS Integers, TLC, Bags
VARIABLES d, s
Init == d = (1 :> {val}) /\ s = (1000 :> 1)
Next == BagCardinality(d) >= 0 /\ UNCHANGED <<d, s>>
Inv == TRUE
"#
        );
        assert_non_bag_matches_interp(&format!("NonBagCardDense{label}"), &card_dense, true);

        // FoldBag rejects 0 and -1 entries.
        let fold_sorted = format!(
            r#"EXTENDS Integers, TLC, Bags, BagsExt
VARIABLES d, s
Init == d = (1 :> 1) /\ s = (1000 :> {val})
Next == FoldBag(LAMBDA a, x : a + x, 0, s) >= 0 /\ UNCHANGED <<d, s>>
Inv == TRUE
"#
        );
        assert_non_bag_matches_interp(&format!("NonBagFoldSorted{label}"), &fold_sorted, true);

        // (-) and CopiesIn match TLC Bags.java semantics on 0 and -1 entries.
        let diff_copies = format!(
            r#"EXTENDS Integers, TLC, Bags
VARIABLES d, s
Init == d = (1 :> {val}) /\ s = (1000 :> {val})
Next ==
  /\ CopiesIn(1, d) = {val}
  /\ CopiesIn(1000, s) = {val}
  /\ ~BagIn(1, d)
  /\ ~BagIn(1000, s)
  /\ d' = (d (-) SetToBag({{1}}))
  /\ s' = (s (-) SetToBag({{1000}}))
Inv == TRUE
"#
        );
        assert_non_bag_matches_interp(&format!("NonBagDiffCopies{label}"), &diff_copies, false);
    }

    // CopiesIn on a non-integer range raises TLC's exact error via fallback.
    let copies_non_int = r#"EXTENDS TLC, Bags
VARIABLE m
Init == m = ("a" :> "bad")
Next == CopiesIn("a", m) = 0 /\ UNCHANGED m
Inv == TRUE
"#;
    assert_all_backends_paranoid("NonBagCopiesNonInt", copies_non_int, CFG, None);
}

// ---------------------------------------------------------------------------
// 6. Syntactic perturbation invariance & EXCEPT lazy preservation
// ---------------------------------------------------------------------------

const PERTURBATIONS: &str = r#"EXTENDS Naturals, Bags
VARIABLES msgs, perNode

MsgA(t, p) == [kind |-> "Req", term |-> t, payload |-> p]
MsgB(t, p) == [kind |-> "Rep", term |-> t, payload |-> p, ok |-> TRUE]

Init ==
  /\ msgs = EmptyBag
  /\ perNode = [n \in 1..2 |-> EmptyBag]

CommutedLeft ==
  \E t \in 1..2 :
    /\ BagCardinality(msgs) < 3
    /\ msgs' = SetToBag({MsgA(t, t * 500)}) (+) msgs
    /\ UNCHANGED perNode

CommutedRight ==
  \E t \in 1..2 :
    /\ BagCardinality(msgs) < 3
    /\ msgs' = msgs (+) SetToBag({MsgB(t, t * 500)})
    /\ UNCHANGED perNode

LetSingleArm ==
  \E t \in 1..2 :
    /\ BagCardinality(msgs) < 3
    /\ LET b == SetToBag({MsgA(t, t * 500)})
       IN msgs' = msgs (+) b
    /\ UNCHANGED perNode

LetSetBag ==
  /\ BagCardinality(msgs) < 2
  /\ LET S == {MsgA(1, 500), MsgB(2, 1000)}
         b == SetToBag(S)
     IN msgs' = msgs (+) b
  /\ UNCHANGED perNode

ExceptBagUpdate ==
  \E n \in 1..2, k \in 1..2 :
    /\ BagCardinality(perNode[n]) < 3
    /\ perNode' = [perNode EXCEPT ![n] = @ (+) SetToBag({k})]
    /\ UNCHANGED msgs

ExceptBagRemove ==
  \E n \in 1..2, k \in 1..2 :
    /\ BagIn(k, perNode[n])
    /\ perNode' = [perNode EXCEPT ![n] = @ (-) SetToBag({k})]
    /\ UNCHANGED msgs

Next ==
  \/ CommutedLeft
  \/ CommutedRight
  \/ LetSingleArm
  \/ LetSetBag
  \/ ExceptBagUpdate
  \/ ExceptBagRemove

Inv ==
  /\ IsABag(msgs)
  /\ BagCardinality(msgs) <= 4
  /\ \A n \in 1..2 : IsABag(perNode[n]) /\ BagCardinality(perNode[n]) <= 3
"#;

#[test]
fn syntactic_perturbations_and_except_bags_are_fully_native() {
    let h = Harness::new(&module("BagPerturbations", PERTURBATIONS), CFG);
    assert_zero_boxed_and_diff(&h, "BagPerturbations", 0xb463);
    assert_all_backends_paranoid("BagPerturbationsParanoid", PERTURBATIONS, CFG, None);
}

// ---------------------------------------------------------------------------
// 7. Strict LHS-before-RHS evaluation order in bag merges, queries, and folds
// ---------------------------------------------------------------------------

fn assert_bag_order_all_backends(name: &str, body: &str, shapes: Vec<Shape>, required_node: &str, expect_error_substr: Option<&str>) {
    let src = module(name, body);
    let h = Harness::with_shapes(&src, CFG_NO_DEADLOCK, shapes);
    assert!(h.notes.is_empty(), "{name}: lowering notes: {:?}", h.notes);
    let kinds = h.node_kinds();
    assert!(kinds.contains(required_node), "{name}: expected {required_node} in lowered IR, got {kinds:?}\n{}", h.dump("Next"));

    let want = crate::support::assert_explore_all_backends_and_paranoid(&src, CFG_NO_DEADLOCK, &h.layout, name);
    match expect_error_substr {
        Some(sub) => match &want.outcome {
            Outcome::Error(e) => {
                assert!(e.message.contains(sub), "{name}: interp error {:?} did not contain {:?}", e.message, sub);
            }
            other => panic!("{name}: expected interp error containing {sub:?}, got {other:?}"),
        },
        None => assert!(matches!(want.outcome, Outcome::Ok), "{name}: expected interp Ok, got {:?}", want.outcome),
    }
}

#[test]
fn bag_cup_enum_and_set_to_bag_preserve_lhs_before_rhs_order() {
    let cases: Vec<(&str, Shape, u32, u32, &str)> = vec![
        (
            "Dense",
            Shape::Map {
                key: Box::new(Shape::Int { lo: 1, hi: 3 }),
                range: Box::new(Shape::Int { lo: 1, hi: 6 }),
                max_card: 3,
                witness: FcnWitness::Enumerated,
            },
            1,
            2,
            "MapPut",
        ),
        (
            "Sorted",
            Shape::Map {
                key: Box::new(Shape::Int { lo: 1, hi: 5000 }),
                range: Box::new(Shape::Int { lo: 1, hi: 6 }),
                max_card: 4,
                witness: FcnWitness::Enumerated,
            },
            1000,
            2000,
            "SortedMapPut",
        ),
    ];

    for (tag, bag_shape, k1, k2, put_node) in cases {
        let body = format!(
            r#"EXTENDS Naturals, TLC, Bags
VARIABLES b, obs, step
Init == b = EmptyBag /\ obs = 0 /\ step = 0
LhsSetCupBag ==
  /\ step = 0
  /\ b' = SetToBag({{IF TLCSet(1, 10) THEN {k1} ELSE {k1}}}) (+) (IF TLCSet(1, 20) THEN b ELSE b)
  /\ obs' = TLCGet(1)
  /\ step' = 1
RhsBagCupSet ==
  /\ step = 1
  /\ b' = (IF TLCSet(1, 10) THEN b ELSE b) (+) SetToBag({{IF TLCSet(1, 20) THEN {k1} ELSE {k1}}})
  /\ obs' = TLCGet(1)
  /\ step' = 2
LhsMultiElemOrder ==
  /\ step = 2
  /\ b' = SetToBag({{IF TLCSet(1, 10) THEN {k1} ELSE {k1}, IF TLCSet(1, 15) THEN {k2} ELSE {k2}}}) (+) b
  /\ obs' = TLCGet(1)
  /\ step' = 3
LhsMultiBeforeBag ==
  /\ step = 3
  /\ b' = SetToBag({{IF TLCSet(1, 10) THEN {k1} ELSE {k1}, IF TLCSet(1, 15) THEN {k2} ELSE {k2}}})
            (+) (IF TLCSet(1, 20) THEN b ELSE b)
  /\ obs' = TLCGet(1)
  /\ step' = 4
RhsMultiAfterBag ==
  /\ step = 4
  /\ b' = (IF TLCSet(1, 10) THEN b ELSE b)
            (+) SetToBag({{IF TLCSet(1, 15) THEN {k1} ELSE {k1}, IF TLCSet(1, 20) THEN {k2} ELSE {k2}}})
  /\ obs' = TLCGet(1)
  /\ step' = 5
StandaloneSetToBag ==
  /\ step = 5
  /\ b' = SetToBag({{IF TLCSet(1, 10) THEN {k1} ELSE {k1}, IF TLCSet(1, 20) THEN {k2} ELSE {k2}}})
  /\ obs' = TLCGet(1)
  /\ step' = 6
Next == LhsSetCupBag \/ RhsBagCupSet \/ LhsMultiElemOrder \/ LhsMultiBeforeBag \/ RhsMultiAfterBag \/ StandaloneSetToBag
Inv ==
  /\ (step \in {{1, 2, 4, 5, 6}} => obs = 20)
  /\ (step = 3 => obs = 15)
  /\ (step = 6 => CopiesIn({k1}, b) = 1 /\ CopiesIn({k2}, b) = 1)
"#
        );
        let shapes = vec![bag_shape.clone(), Shape::Int { lo: 0, hi: 20 }, Shape::Int { lo: 0, hi: 6 }];
        assert_bag_order_all_backends(&format!("BagCupOrder{tag}"), &body, shapes, put_node, None);

        // LHS Assert error before RHS division-by-zero for commuted `SetToBag({...}) (+) B`,
        // `B (+) SetToBag({...})`, and standalone `SetToBag({e1, e2})`.
        let err_shapes = vec![bag_shape.clone(), Shape::Int { lo: 0, hi: 1 }];
        let err_lhs_set = format!(
            r#"EXTENDS Naturals, TLC, Bags
VARIABLES b, step
Init == b = EmptyBag /\ step = 0
Next ==
  /\ step = 0
  /\ b' = SetToBag({{IF Assert(FALSE, "lhs_set_cup") THEN {k1} ELSE {k1}}})
            (+) (IF (1 \div step = 0) THEN b ELSE b)
  /\ step' = 1
Inv == TRUE
"#
        );
        assert_bag_order_all_backends(&format!("BagCupErrLhsSet{tag}"), &err_lhs_set, err_shapes.clone(), put_node, Some("lhs_set_cup"));

        let err_lhs_bag = format!(
            r#"EXTENDS Naturals, TLC, Bags
VARIABLES b, step
Init == b = EmptyBag /\ step = 0
Next ==
  /\ step = 0
  /\ b' = (IF Assert(FALSE, "lhs_bag_cup") THEN b ELSE b)
            (+) SetToBag({{IF (1 \div step = 0) THEN {k1} ELSE {k1}}})
  /\ step' = 1
Inv == TRUE
"#
        );
        assert_bag_order_all_backends(&format!("BagCupErrLhsBag{tag}"), &err_lhs_bag, err_shapes.clone(), put_node, Some("lhs_bag_cup"));

        let err_set_to_bag = format!(
            r#"EXTENDS Naturals, TLC, Bags
VARIABLES b, step
Init == b = EmptyBag /\ step = 0
Next ==
  /\ step = 0
  /\ b' = SetToBag({{IF Assert(FALSE, "lhs_set_elem") THEN {k1} ELSE {k1}, IF (1 \div step = 0) THEN {k2} ELSE {k2}}})
  /\ step' = 1
Inv == TRUE
"#
        );
        assert_bag_order_all_backends(&format!("SetToBagErrOrder{tag}"), &err_set_to_bag, err_shapes, put_node, Some("lhs_set_elem"));
    }
}

#[test]
fn bag_in_copies_in_and_fold_bag_preserve_lhs_before_rhs_order() {
    let cases: Vec<(&str, Shape, u32, &str)> = vec![
        (
            "Dense",
            Shape::Map {
                key: Box::new(Shape::Int { lo: 1, hi: 3 }),
                range: Box::new(Shape::Int { lo: 1, hi: 3 }),
                max_card: 3,
                witness: FcnWitness::Enumerated,
            },
            1,
            "BitMember",
        ),
        (
            "Sorted",
            Shape::Map {
                key: Box::new(Shape::Int { lo: 1, hi: 5000 }),
                range: Box::new(Shape::Int { lo: 1, hi: 3 }),
                max_card: 3,
                witness: FcnWitness::Enumerated,
            },
            1000,
            "SortedMapMember",
        ),
    ];

    for (tag, bag_shape, k, member_node) in cases {
        let body = format!(
            r#"EXTENDS Naturals, TLC, Bags, BagsExt
VARIABLES b, obs, step
Init == b = SetToBag({{{k}}}) /\ obs = 0 /\ step = 0
TestBagIn ==
  /\ step = 0
  /\ BagIn(IF TLCSet(1, 10) THEN {k} ELSE {k}, IF TLCSet(1, 20) THEN b ELSE b)
  /\ obs' = TLCGet(1)
  /\ step' = 1
  /\ UNCHANGED b
TestCopiesIn ==
  /\ step = 1
  /\ CopiesIn(IF TLCSet(1, 10) THEN {k} ELSE {k}, IF TLCSet(1, 20) THEN b ELSE b) = 1
  /\ obs' = TLCGet(1)
  /\ step' = 2
  /\ UNCHANGED b
TestAbsentProbe ==
  /\ step = 2
  /\ ~BagIn(IF TLCSet(1, 10) THEN 9999 ELSE 9999, IF TLCSet(1, 20) THEN b ELSE b)
  /\ obs' = TLCGet(1)
  /\ step' = 3
  /\ UNCHANGED b
TestFoldBag ==
  /\ step = 3
  /\ FoldBag(LAMBDA a, x : a + x, IF TLCSet(1, 10) THEN 0 ELSE 0, IF TLCSet(1, 20) THEN b ELSE b) = {k}
  /\ obs' = TLCGet(1)
  /\ step' = 4
  /\ UNCHANGED b
Next == TestBagIn \/ TestCopiesIn \/ TestAbsentProbe \/ TestFoldBag
Inv == step > 0 => obs = 20
"#
        );
        let shapes = vec![bag_shape.clone(), Shape::Int { lo: 0, hi: 20 }, Shape::Int { lo: 0, hi: 4 }];
        assert_bag_order_all_backends(&format!("BagQueryOrder{tag}"), &body, shapes, member_node, None);

        // LHS Assert before RHS `1 \div 0` for `BagIn`, `CopiesIn`, and `FoldBag`.
        let err_shapes = vec![bag_shape.clone(), Shape::Int { lo: 0, hi: 1 }];
        let err_bag_in = format!(
            r#"EXTENDS Naturals, TLC, Bags
VARIABLES b, step
Init == b = SetToBag({{{k}}}) /\ step = 0
Next ==
  /\ step = 0
  /\ BagIn(IF Assert(FALSE, "lhs_bag_in") THEN {k} ELSE {k}, IF (1 \div step = 0) THEN b ELSE b)
  /\ step' = 1
  /\ UNCHANGED b
Inv == TRUE
"#
        );
        assert_bag_order_all_backends(&format!("BagInErrOrder{tag}"), &err_bag_in, err_shapes.clone(), member_node, Some("lhs_bag_in"));

        let err_copies_in = format!(
            r#"EXTENDS Naturals, TLC, Bags
VARIABLES b, step
Init == b = SetToBag({{{k}}}) /\ step = 0
Next ==
  /\ step = 0
  /\ CopiesIn(IF Assert(FALSE, "lhs_copies_in") THEN {k} ELSE {k}, IF (1 \div step = 0) THEN b ELSE b) = 1
  /\ step' = 1
  /\ UNCHANGED b
Inv == TRUE
"#
        );
        assert_bag_order_all_backends(
            &format!("CopiesInErrOrder{tag}"),
            &err_copies_in,
            err_shapes.clone(),
            member_node,
            Some("lhs_copies_in"),
        );

        let err_fold_bag = format!(
            r#"EXTENDS Naturals, TLC, Bags, BagsExt
VARIABLES b, step
Init == b = SetToBag({{{k}}}) /\ step = 0
Next ==
  /\ step = 0
  /\ FoldBag(LAMBDA a, x : a + x, IF Assert(FALSE, "lhs_fold_bag") THEN 0 ELSE 0, IF (1 \div step = 0) THEN b ELSE b) = {k}
  /\ step' = 1
  /\ UNCHANGED b
Inv == TRUE
"#
        );
        assert_bag_order_all_backends(&format!("FoldBagErrOrder{tag}"), &err_fold_bag, err_shapes, "IterFold", Some("lhs_fold_bag"));
    }
}
