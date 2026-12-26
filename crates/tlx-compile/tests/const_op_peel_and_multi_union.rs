//! End-to-end native-coverage, syntactic-perturbation, all-backend parity, and
//! negative evaluation-order soundness tests for:
//! 1. Peeling `.cfg`-substituted constant operators (`CONSTANT Ballot(_)` with
//!    `Ballot <- BallotImpl`, 0-ary `CONSTANT BaseSet <- BaseSetImpl`) and
//!    higher-order operator parameters (`ApplyOp(Op(_), x)`) in lowerer
//!    analysis (`peel_in`, `peel_call`, `builds`, `constructs`) and inlining.
//! 2. Multi-bound `UNION {F(...) : ...}` (`big_union_set_map`), multi-bound
//!    bitset `{f(...) : ...}` (`typed_set_map`), and `union_map_quant` sharing
//!    `prepare_independent_map_slots` and `guard_map_nonempty`.

use std::sync::Arc;

use tlx_compile::enc::{self, EncModel};
use tlx_layout::{Layout, SetWitness, Shape};
use tlx_runtime::{explore, Options, Outcome};
use tlx_testkit::diff::Harness;
use tlx_testkit::{module, seed, spec, Rng};

use crate::support::{all_kinds, assert_all_tiers_agree, assert_explore_all_backends_and_paranoid, assert_native_and_agree, backends};

fn assert_zero_host_regions_and_all_backends(name: &str, tla: &str, cfg: &str, h: &Harness, seed_val: u64) {
    assert!(h.notes.is_empty(), "{name}: lowering notes: {:?}", h.notes);
    assert_eq!(h.lib.as_ref().expect("native C library built").n_regions(), 0, "{name}: expected 0 host regions");
    assert_native_and_agree(h, name, seed(seed_val));
    for paranoid in [false, true] {
        for (backend, settings) in backends(paranoid) {
            let base = Arc::new(spec::load(tla, cfg));
            let model = EncModel::new(base.clone(), h.layout.clone(), vec![], &settings);
            let opts = Options { workers: 1, check_deadlock: false, ..Options::default() };
            let interp = explore(base.as_ref(), &opts);
            let compiled = explore(&model, &opts);
            assert_eq!(compiled.outcome, interp.outcome, "{name} [{backend}, paranoid={paranoid}] default outcome");
            assert_eq!(compiled.stats.distinct, interp.stats.distinct, "{name} [{backend}, paranoid={paranoid}] default distinct");
        }
    }
    assert_explore_all_backends_and_paranoid(tla, cfg, &h.layout, name);
}

fn assert_both_error_all_backends(name: &str, tla: &str, cfg: &str, msg_substr: &str) {
    let base = Arc::new(spec::load(tla, cfg));
    let h = Harness::new(tla, cfg);
    let opts = Options { workers: 1, check_deadlock: false, ..Options::default() };
    for compatibility in [false, true] {
        base.ip.set_compatibility(compatibility);
        let interp = explore(base.as_ref(), &opts);
        assert!(
            matches!(&interp.outcome, Outcome::Error(e) if e.message.contains(msg_substr)),
            "{name} (compat={compatibility}): expected interpreter error containing {msg_substr:?}, got {:?}",
            interp.outcome
        );
        for paranoid in [false, true] {
            for (backend, settings) in backends(paranoid) {
                let model = EncModel::new(base.clone(), h.layout.clone(), vec![], &settings);
                let compiled = explore(&model, &opts);
                assert!(
                    matches!(&compiled.outcome, Outcome::Error(e) if e.message.contains(msg_substr)),
                    "{name} (compat={compatibility}, {backend}, paranoid={paranoid}): expected error containing {msg_substr:?}, got {:?}",
                    compiled.outcome
                );
            }
        }
    }
    assert_all_tiers_agree(&h, name, 64, true);
}

// ---------------------------------------------------------------------------
// 1. DiskPaxos-shaped invariant: 0 boxed nodes, 0 Interp, 0 host regions
// ---------------------------------------------------------------------------

#[test]
fn diskpaxos_shaped_const_op_peel_and_multi_bound_union_compiles_100_percent_native() {
    let src = r#"EXTENDS Integers, FiniteSets
CONSTANTS Proc, Disk, Ballot(_)
VARIABLES dblock, disk, rdByVar, step

BallotImpl(p) == LET start == p * 3 IN start .. (start + 2)

InitBlock == [bal |-> 0, val |-> 0]
Init ==
  /\ dblock = [p \in Proc |-> IF p = 1 THEN [bal |-> 3, val |-> 1] ELSE InitBlock]
  /\ disk = [d \in Disk |-> [p \in Proc |-> IF d = 1 /\ p = 1 THEN [bal |-> 3, val |-> 1] ELSE InitBlock]]
  /\ rdByVar = [q \in Proc |-> [d \in Disk |-> IF q = 1 /\ d = 1 THEN {[block |-> [bal |-> 3, val |-> 1], proc |-> 1]} ELSE {}]]
  /\ step = 0

rdBy(q, d) == rdByVar[q][d]

Next ==
  /\ step < 2
  /\ step' = step + 1
  /\ \/ \E p \in Proc : \E b \in (p * 3) .. (p * 3 + 2) :
          /\ dblock' = [dblock EXCEPT ![p] = [bal |-> b, val |-> p]]
          /\ UNCHANGED <<disk, rdByVar>>
     \/ \E p \in Proc, d \in Disk :
          /\ disk' = [disk EXCEPT ![d][p] = dblock[p]]
          /\ UNCHANGED <<dblock, rdByVar>>
     \/ \E q \in Proc, p \in Proc, d \in Disk :
          /\ rdByVar' = [rdByVar EXCEPT ![q][d] = {[block |-> disk[d][p], proc |-> p]}]
          /\ UNCHANGED <<dblock, disk>>

BlocksOf(p) ==
  {dblock[p]} \cup {disk[d][p] : d \in Disk} \cup {br.block : br \in UNION {rdBy(q, d) : q \in Proc, d \in Disk}}

Inv ==
  /\ \A p \in Proc :
       \A bk \in BlocksOf(p) :
         \/ bk.bal = 0
         \/ \E owner \in Proc : bk.bal \in Ballot(owner) \cup {0}
  /\ \A p \in Proc : dblock[p].bal \in Ballot(p) \cup {0}
  /\ \E b \in UNION {Ballot(p) : p \in Proc} : b >= 3
"#;
    let cfg =
        "CONSTANTS Proc = {1, 2} Disk = {1, 2}\nCONSTANT Ballot <- BallotImpl\nINIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";
    let tla = module("DiskPaxosConstOpMultiUnion", src);
    let h = Harness::new(&tla, cfg);
    let kinds = all_kinds(&h);
    assert!(kinds.contains("UnionFold"), "expected native UnionFold in lowered IR, got {kinds:?}");
    assert_zero_host_regions_and_all_backends("diskpaxos_shaped_inv", &tla, cfg, &h, 0x4131);

    // Also verify `enc::check` runs cleanly on multi-worker exploration.
    let base = Arc::new(spec::load(&tla, cfg));
    let opts = Options { workers: 2, check_deadlock: false, ..Options::default() };
    let (_enc_model, crep) = enc::check(base.clone(), &opts, 4).expect("enc::check");
    let irep = explore(base.as_ref(), &opts);
    assert_eq!(crep.outcome, irep.outcome);
    assert_eq!(crep.stats.distinct, irep.stats.distinct);
}

// ---------------------------------------------------------------------------
// 2. Syntactic perturbations: multi-bound spellings & op/const substitutions
// ---------------------------------------------------------------------------

#[test]
fn multi_bound_spellings_big_union_and_typed_set_map_compile_natively() {
    let src = r#"EXTENDS Integers, FiniteSets
CONSTANTS S1, S2, S3
VARIABLES x, pairs, tbl

Init ==
  /\ x = 1
  /\ pairs = {<<1, 1>>, <<2, 1>>}
  /\ tbl = [a \in S1 |-> [b \in S2 |-> {a + b}]]

Next ==
  /\ x < 2
  /\ x' = x + 1
  /\ pairs' = {<<1, 2>>, <<2, 2>>}
  /\ tbl' = [a \in S1 |-> [b \in S2 |-> {a + b + 1}]]

Inv ==
  \* 2 independent bounds: big_union_set_map & typed_set_map
  /\ UNION {tbl[q][d] : q \in S1, d \in S2} \subseteq 1..6
  /\ {q + d : q \in S1, d \in S2} = 2..4
  \* Multi-variable BoundVars::Many (`q, r \in S1`)
  /\ UNION {tbl[q][r] : q, r \in S1} \subseteq 1..6
  /\ {q + r : q, r \in S1} = 2..4
  \* Tuple binder (`<<q, d>> \in pairs`) combined with another bound
  /\ UNION {tbl[q][d] : <<q, d>> \in pairs, z \in S3} \subseteq 1..6
  /\ {q + d + z : <<q, d>> \in pairs, z \in S3} \subseteq 1..8
  \* 3 independent bounds (`a \in S1, b \in S2, c \in S3`)
  /\ UNION {tbl[a][b] : a \in S1, b \in S2, c \in S3} \subseteq 1..6
  /\ {a + b + c : a \in S1, b \in S2, c \in S3} = 3..6
  \* Flattened multi-bound quantifier over UNION {SetMap}
  /\ \E v \in UNION {tbl[a][b] : a \in S1, b \in S2} : v >= 2
"#;
    let cfg = "CONSTANTS S1 = {1, 2} S2 = {1, 2} S3 = {1, 2}\nINIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";
    let tla = module("MultiBoundSpellings", src);
    let h = Harness::new(&tla, cfg);
    let kinds = all_kinds(&h);
    assert!(kinds.contains("UnionFold"), "expected UnionFold in lowered IR, got {kinds:?}");
    assert!(kinds.contains("MapSet"), "expected MapSet in lowered IR, got {kinds:?}");
    assert_zero_host_regions_and_all_backends("multi_bound_spellings", &tla, cfg, &h, 0x4132);
}

#[test]
fn const_zero_arity_and_higher_order_op_param_peeling_compile_natively() {
    let src = r#"EXTENDS Integers
CONSTANTS BaseSet, Ballot(_)
VARIABLES v

BallotImpl(p) == LET start == p * 3 IN start .. (start + 2)
BaseSetImpl == 1..5
ApplyOp(Op(_), x) == x \in Op(1) \cup {0}

Init == v = 0
Next == v < 5 /\ v' = v + 1

Inv ==
  /\ v \in BaseSet \cup {0}
  /\ (v \in 3..5 \/ v = 0) <=> ApplyOp(Ballot, v)
  /\ (v \in 3..5 \/ v = 0) <=> ApplyOp(BallotImpl, v)
  /\ \E b \in UNION {Ballot(p) : p \in {1, 2}} : b >= v
"#;
    let cfg = "CONSTANT BaseSet <- BaseSetImpl\nCONSTANT Ballot <- BallotImpl\nINIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";
    let tla = module("ConstAndHigherOrderPeel", src);
    let h = Harness::new(&tla, cfg);
    assert_zero_host_regions_and_all_backends("const_and_higher_order_peel", &tla, cfg, &h, 0x4133);
}

#[test]
fn zero_arity_const_op_pointing_to_union_set_map_peels_natively() {
    let src = r#"EXTENDS Integers
CONSTANTS AllBallots, Ballot(_)
VARIABLES v

BallotImpl(p) == LET start == p * 2 IN start .. (start + 1)
AllBallotsImpl == UNION {Ballot(p) : p \in 1..3}

Init == v = 2
Next == v < 7 /\ v' = v + 1

Inv == \E b \in AllBallots : b = v
"#;
    let cfg =
        "CONSTANT AllBallots <- AllBallotsImpl\nCONSTANT Ballot <- BallotImpl\nINIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";
    let tla = module("ZeroArityConstUnionPeel", src);
    let h = Harness::new(&tla, cfg);
    assert_zero_host_regions_and_all_backends("zero_arity_const_union_peel", &tla, cfg, &h, 0x4134);
}

// ---------------------------------------------------------------------------
// 3. Negative & evaluation-order soundness tests
// ---------------------------------------------------------------------------

#[test]
fn empty_first_domain_still_evaluates_failing_second_domain() {
    // 1. Failing typed second domain (out-of-domain function application) behind
    //    empty first domain `{}`: `upfront` hoisting must still evaluate it.
    let src_set_map = r#"EXTENDS Integers
VARIABLES f, emptyS
Init == f = [i \in {1} |-> {1, 2}] /\ emptyS = {}
Next == UNCHANGED <<f, emptyS>>
Inv == {x + y : x \in emptyS, y \in f[99]} = {}
"#;
    let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";
    assert_both_error_all_backends(
        "empty_first_failing_second_set_map",
        &module("EmptyFirstBadSecondMap", src_set_map),
        cfg,
        "not in the domain",
    );

    // 2. Same for `UNION { ... : x \in {}, y \in BadDomain }` where `BadDomain` is non-set `42`.
    let src_big_union = r#"EXTENDS Integers
VARIABLES emptyS, bad
Init == emptyS = {} /\ bad = 42
Next == UNCHANGED <<emptyS, bad>>
Inv == UNION {{x + y} : x \in emptyS, y \in bad} = {}
"#;
    assert_both_error_all_backends("empty_first_non_set_second_union", &module("EmptyFirstBadSecondUnion", src_big_union), cfg, "set");
}

#[test]
fn empty_inner_domain_short_circuits_invalid_outer_tuple_binder_like_tlc() {
    // 1. Constant non-tuple element in outer domain + empty inner domain `{}`:
    //    must evaluate to `{}` with zero tuple-destructuring error.
    let src_const = r#"EXTENDS Integers
VARIABLES k
Init == k = 0
Next == UNCHANGED k
Inv ==
  /\ UNION {{a} : <<a, b>> \in {42}, y \in {}} = {}
  /\ {a : <<a, b>> \in {42}, y \in {}} = {}
  /\ UNION {{a} : y \in {}, <<a, b>> \in {42}} = {}
  /\ {a : y \in {}, <<a, b>> \in {42}} = {}
"#;
    let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";
    let tla_const = module("EmptyInnerTupleConst", src_const);
    let h_const = Harness::new(&tla_const, cfg);
    assert_all_tiers_agree(&h_const, "empty_inner_tuple_const", 16, false);
    assert_explore_all_backends_and_paranoid(&tla_const, cfg, &h_const.layout, "empty_inner_tuple_const");

    // 2. Compiled dynamic sequence-shape outer tuple binder (`Shape::Seq { max_len: 2 }`
    //    holding 1-element `<<1>>`) paired with dynamically empty inner domain `t = {}`,
    //    in BOTH bound orders, across `UNION {SetMap}`, `{SetMap}`, and `union_map_quant`.
    let src_dyn = r#"EXTENDS Integers, Sequences
VARIABLES s, t, step
Init ==
  /\ s = {<<1>>}
  /\ t = {}
  /\ step = 0
Next ==
  /\ step = 0
  /\ s' = {<<1, 2>>}
  /\ t' = {10}
  /\ step' = 1
Inv ==
  /\ IF step = 0 THEN
       /\ UNION {{a} : <<a, b>> \in s, y \in t} = {}
       /\ UNION {{a} : y \in t, <<a, b>> \in s} = {}
       /\ {a : <<a, b>> \in s, y \in t} = {}
       /\ {a : y \in t, <<a, b>> \in s} = {}
       /\ ~(\E z \in UNION {{a} : y \in t, <<a, b>> \in s} : z = 1)
     ELSE
       /\ UNION {{a} : <<a, b>> \in s, y \in t} = {1}
       /\ UNION {{a} : y \in t, <<a, b>> \in s} = {1}
       /\ {a : <<a, b>> \in s, y \in t} = {1}
       /\ {a : y \in t, <<a, b>> \in s} = {1}
       /\ \E z \in UNION {{a} : y \in t, <<a, b>> \in s} : z = 1
"#;
    let tla_dyn = module("EmptyInnerTupleDynamic", src_dyn);
    // Use a sequence element universe larger than `MAX_BITSET_UNIVERSE` so `s`
    // is a sorted-array `Shape::Set` of `Shape::Seq` (typed iterable with
    // runtime `SeqLen == 2` tuple-binder check).
    let seq_shape = Shape::Seq { elem: Box::new(Shape::Int { lo: 1, hi: 50 }), max_len: 3 };
    let shapes = vec![
        Shape::Set { elem: Box::new(seq_shape), max_card: 4, witness: SetWitness::Enumerated },
        Shape::Set { elem: Box::new(Shape::Int { lo: 10, hi: 10 }), max_card: 2, witness: SetWitness::Enumerated },
        Shape::Int { lo: 0, hi: 1 },
    ];
    let h_dyn = Harness::with_shapes(&tla_dyn, cfg, shapes);
    assert_zero_host_regions_and_all_backends("empty_inner_tuple_dynamic", &tla_dyn, cfg, &h_dyn, 0x4135);

    // 3. When BOTH domains are non-empty and the sequence has wrong length (`<<1>>`),
    //    the tuple-destructuring error MUST still fire in every backend.
    let src_err = r#"EXTENDS Integers, Sequences
VARIABLES s, t
Init == s = {<<1>>} /\ t = {10}
Next == UNCHANGED <<s, t>>
Inv == UNION {{a} : y \in t, <<a, b>> \in s} = {}
"#;
    let tla_err = module("NonEmptyTupleMismatchErr", src_err);
    let seq_shape_err = Shape::Seq { elem: Box::new(Shape::Int { lo: 1, hi: 50 }), max_len: 3 };
    let layout_err = Arc::new(Layout::new(vec![
        Shape::Set { elem: Box::new(seq_shape_err), max_card: 4, witness: SetWitness::Enumerated },
        Shape::Set { elem: Box::new(Shape::Int { lo: 10, hi: 10 }), max_card: 2, witness: SetWitness::Enumerated },
    ]));
    let base_err = Arc::new(spec::load(&tla_err, cfg));
    let opts = Options { workers: 1, check_deadlock: false, ..Options::default() };
    let irep = explore(base_err.as_ref(), &opts);
    assert!(matches!(irep.outcome, Outcome::Error(_)), "expected tuple binder error in interp, got {:?}", irep.outcome);
    for paranoid in [false, true] {
        for (backend, settings) in backends(paranoid) {
            let model = EncModel::new(base_err.clone(), layout_err.clone(), vec![], &settings);
            let crep = explore(&model, &opts);
            assert!(
                matches!(crep.outcome, Outcome::Error(_)),
                "tuple mismatch [{backend}, paranoid={paranoid}]: expected error, got {:?}",
                crep.outcome
            );
        }
    }
}

#[test]
fn nested_dependent_and_outer_scoped_bounds_match_oracle() {
    // TLA+ evaluates all bounds of a single `SetMap` in the outer scope, so
    // nested comprehensions (`UNION {UNION {{y} : y \in 1..x} : x \in 1..hi}`)
    // express dependent inner bounds; direct synthetic HIR tests for dependent
    // and shadowed `LocalId` sibling bounds live in `lower::binders::tests`.
    let src = r#"EXTENDS Integers
VARIABLES hi
Init == hi = 3
Next == hi < 4 /\ hi' = hi + 1

Inv ==
  /\ UNION {UNION {{y} : y \in 1..x} : x \in 1..hi} = 1..hi
  /\ \A outer \in 1..2 :
       /\ UNION {{y} : x \in 1..outer, y \in 1..hi} = 1..hi
       /\ {y : x \in 1..outer, y \in 1..hi} = 1..hi
       /\ \E z \in UNION {{y} : x \in 1..outer, y \in 1..hi} : z = hi
"#;
    let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";
    let tla = module("NestedDependentBounds", src);
    let h = Harness::new(&tla, cfg);
    let mut rep = h.run_reachable(32);
    h.run_random(&mut Rng::new(seed(0x4136)), 32, &mut rep);
    rep.assert_ok("nested_dependent_and_outer_scoped_bounds");
    assert_explore_all_backends_and_paranoid(&tla, cfg, &h.layout, "nested_dependent_and_outer_scoped_bounds");
}
