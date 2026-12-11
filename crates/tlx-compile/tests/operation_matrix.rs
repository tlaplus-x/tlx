//! The operation-consumer matrix: which execution consumer runs each
//! operation family a case lowers to (docs/development-standards.md CODE-19,
//! ARCH-06).
//!
//! A model that reaches a verdict through the compiled pipeline still says
//! nothing about *which* tier ran each of its operations: a successful run
//! can delegate every operation and conceal an untested backend or fast
//! path. This matrix names, per operation family, the consumer that ran it
//! (`ran`), the consumer an operation was handed to (`delegated`, never
//! counted as execution) or why a consumer has no evidence (`gap`). It is
//! built by `Harness::consumers` from the lowered IR, the generated C source
//! and the native plan.
//!
//! Rows cover the record/reference operations (`ref`), maps, sets,
//! composition (`compose`, which the native tiers refuse) and
//! boxed/interpreted values (`dyn`, a whole-model fallback). `map-slice` is
//! a negative control: a lookup on a fixed-domain function lowers to
//! `Slice`, not to the map kinds, so the map markers report gaps - the
//! matrix must not manufacture coverage for a family the case never lowers.

use std::collections::BTreeSet;

use tlx_compile::ir::{Expr, ExprKind, RefOp, Stmt};
use tlx_layout::store::StoreRef;
use tlx_layout::Shape;
use tlx_testkit::diff::{assert_host_classification_exercised, Backend, Consumer, FamilyConsumers, Harness};
use tlx_testkit::{module, note};
use tlx_value::Value;

const CFG: &str = "INIT Init\nNEXT Next\nINVARIANT Inv\n";

/// A bag of records with an EXCEPT update and a `@@` merge: the encoded
/// store's reference operations.
const BAG: &str = r#"EXTENDS Naturals, Sequences, TLC
VARIABLES bag, n
K(i) == [id |-> i % 3, log |-> <<i, 100 * i>>]
Init == bag = (K(0) :> 0) /\ n = 0
Next == n < 4 /\ \E k \in DOMAIN bag :
          /\ bag' = [bag EXCEPT ![k] = @ + 1] @@ (K(n + 1) :> n)
          /\ n' = n + 1
Inv == \A k \in DOMAIN bag : bag[k] >= 0
"#;

/// A runnable `Shape::Ref` model: one slot per kind (sequence, map, set,
/// record, tuple, Boolean) plus scalar variables that exercise the store
/// conversions. Every `tlx_compile::ir::RefOp` variant is constructed by one
/// of its actions, and [`the_store_fixture_runs_across_consumers`] executes
/// the same actions through the interpreter, the closure executor and the
/// native backend.
const REF_OPS: &str = r#"EXTENDS Naturals, Sequences, FiniteSets, TLC
VARIABLES seq, map, set, rec, tup, flag, n, b, str, has1, has3
Init == /\ seq = <<0, 1>>
        /\ map = (1 :> 0) @@ (2 :> 1)
        /\ set = {1, 2}
        /\ rec = [a |-> 0, c |-> "a"]
        /\ tup = <<0, TRUE, "a">>
        /\ flag = TRUE
        /\ n = 0
        /\ b = TRUE
        /\ str = "a"
        /\ has1 = TRUE
        /\ has3 = FALSE
SeqOps == Len(seq) > 0
          /\ seq' = Append(Tail(seq), 0)
          /\ UNCHANGED <<map, set, rec, tup, flag, n, b, str, has1, has3>>
ConcatSubOps == Len(seq) = 2
                /\ seq' = SubSeq(seq, 1, 1) \o SubSeq(seq, 2, 2)
                /\ UNCHANGED <<map, set, rec, tup, flag, n, b, str, has1, has3>>
HeadOps == Len(seq) > 0
           /\ n' = Head(seq)
           /\ UNCHANGED <<seq, map, set, rec, tup, flag, b, str, has1, has3>>
MapOps == n \in DOMAIN map
          /\ map' = [map EXCEPT ![n] = n]
          /\ UNCHANGED <<seq, set, rec, tup, flag, b, str, has1, has3>>
ApplyOps == 1 \in DOMAIN map
           /\ n' = map[1]
           /\ UNCHANGED <<seq, map, set, rec, tup, flag, b, str, has1, has3>>
DomainOps == Cardinality(DOMAIN map) >= 0
             /\ UNCHANGED <<seq, map, set, rec, tup, flag, n, b, str, has1, has3>>
SetOps == n \in set
          /\ Cardinality(set) >= 0
          /\ UNCHANGED <<seq, map, set, rec, tup, flag, n, b, str, has1, has3>>
RecordOps == rec.a < 5
             /\ rec' = [rec EXCEPT !.a = @ + 1]
             /\ UNCHANGED <<seq, map, set, tup, flag, n, b, str, has1, has3>>
TupleOps == n' = tup[1]
            /\ b' = tup[2]
            /\ str' = tup[3]
            /\ UNCHANGED <<seq, map, set, rec, tup, flag, has1, has3>>
BuildOps == tup' = <<n, b, str>>
            /\ rec' = [a |-> n, c |-> str]
            /\ UNCHANGED <<seq, map, set, flag, n, b, str, has1, has3>>
MergeOps == map' = (n :> n) @@ map
            /\ UNCHANGED <<seq, set, rec, tup, flag, n, b, str, has1, has3>>
EqOps == rec = [a |-> rec.a, c |-> rec.c]
         /\ UNCHANGED <<seq, map, set, rec, tup, flag, n, b, str, has1, has3>>
FlagOps == flag' = b
           /\ UNCHANGED <<seq, map, set, rec, tup, n, b, str, has1, has3>>
BoolOps == (IF flag THEN n' = 1 ELSE n' = 0)
           /\ UNCHANGED <<seq, map, set, rec, tup, flag, b, str, has1, has3>>
Probe == has1' = (1 \in DOMAIN map)
         /\ has3' = (3 \in DOMAIN map)
         /\ UNCHANGED <<seq, map, set, rec, tup, flag, n, b, str>>
Advance == n < 3
           /\ n' = n + 1
           /\ UNCHANGED <<seq, map, set, rec, tup, flag, b, str, has1, has3>>
Next == SeqOps \/ ConcatSubOps \/ HeadOps \/ MapOps \/ ApplyOps \/ DomainOps \/ SetOps \/ RecordOps \/ TupleOps \/ BuildOps \/ MergeOps \/ EqOps \/ FlagOps \/ BoolOps \/ Probe \/ Advance
Inv == TRUE
"#;

/// Maps whose domain is not a fixed range: the encoded map operations.
const MAPS: &str = r#"EXTENDS Naturals, TLC
VARIABLE m
Init == m = [k \in {} |-> 0]
Get == \E k \in 1..3 : m[k] = 0 /\ UNCHANGED m
Ins == \E k \in 1..3 : k \notin DOMAIN m /\ m' = m @@ (k :> 1)
Upd == \E k \in 1..3 : m' = [m EXCEPT ![k] = 1]
Rebuild == \E k \in 1..3 : m' = [j \in DOMAIN m \ {k} |-> m[j]]
Merge == m' = m @@ [k \in 1..3 |-> 2]
Next == Get \/ Ins \/ Upd \/ Rebuild \/ Merge
Inv == \A k \in DOMAIN m : m[k] \in 0..1
"#;

/// Maps whose keys contain a variable-length sequence (no dense bitset universe):
/// the inline sorted-map operations.
const SORTED_MAPS: &str = r#"EXTENDS Naturals, Sequences, TLC
VARIABLES m, n
K(i) == [id |-> i * 1000, log |-> IF i = 0 THEN <<>> ELSE <<i>>]
Init == m = [k \in {} |-> 0] /\ n = 0
Get == \E k \in DOMAIN m : m[k] >= 0 /\ UNCHANGED <<m, n>>
Ins == n < 3 /\ K(n) \notin DOMAIN m /\ m' = m @@ (K(n) :> 1) /\ n' = n + 1
Upd == \E k \in DOMAIN m : m[k] < 3 /\ m' = [m EXCEPT ![k] = @ + 1] /\ n' = n
Rebuild == \E k \in DOMAIN m : m' = [j \in DOMAIN m \ {k} |-> m[j]] /\ n' = n
Merge == n < 3 /\ m' = m @@ [j \in {K(n)} |-> 2] /\ n' = n + 1
Next == Get \/ Ins \/ Upd \/ Rebuild \/ Merge
Inv == \A k \in DOMAIN m : m[k] \in 0..3
"#;

/// Small integer sets: the encoded bitset operations.
const BITSETS: &str = r#"EXTENDS Naturals, FiniteSets
VARIABLES S, T
Init == S = {} /\ T = {1, 2}
Add == \E i \in 1..4 : i \notin S /\ S' = S \cup {i} /\ T' = T
Rem == \E i \in S : S' = S \ {i} /\ T' = T \cup {i}
Mix == S' = S \cap T /\ T' = (T \ S) \cup {Cardinality(S)}
Filt == S' = {i \in T : i > 1} /\ T' = {i + 1 : i \in S \cap 0..3}
Next == Add \/ Rem \/ Mix \/ Filt
Inv == Cardinality(S) <= 4 /\ \A i \in S : i \in 0..5
"#;

/// `A \cdot B`: the composition the C and JIT tiers delegate to the closure
/// executor (docs/design.md "Action composition").
const COMPOSED: &str = r#"EXTENDS Naturals
VARIABLES x, y
Init == x = 0 /\ y = 0
A == x < 2 /\ x' = x + 1
B == x' = x /\ y' = x
Step == (A \cdot B) /\ y' = x + 1
Reset == x = 2 /\ x' = 0 /\ y' = 0
Next == Step \/ Reset
Inv == x + y >= 0
"#;

/// `Head`/`Tail` structural recursion over a sequence: the iterative loops
/// `lower/seq_rec.rs` emits (`SelectSeq`'s filter, a map's collect and the
/// sum fold), including multi-parameter operators with inner `LET` bindings,
/// all of which the native tiers run inline.
const SEQ_RECURSION: &str = r#"EXTENDS Naturals, Sequences
VARIABLES q, n
RECURSIVE RemoveVal(_, _)
RemoveVal(s, target) == CASE s = <<>> -> <<>>
                          [] s /= <<>> -> LET h == Head(s)
                                          IN IF h = target
                                             THEN RemoveVal(Tail(s), target)
                                             ELSE <<h>> \o RemoveVal(Tail(s), target)
RECURSIVE Double(_)
Double(s) == IF s = <<>> THEN <<>>
             ELSE <<2 * Head(s)>> \o Double(Tail(s))
RECURSIVE FoldScale(_, _, _)
FoldScale(lo, s, scale) == IF s = <<>> THEN 0
                           ELSE LET h == Head(s)
                                IN (h - lo) * scale + FoldScale(lo, Tail(s), scale)
Init == q = <<>> /\ n = 0
Push == \E x \in 0..3 : Len(q) < 3 /\ q' = Append(q, x) /\ n' = n + 1
Pop == Len(q) > 0 /\ q' = RemoveVal(Tail(q), 0) /\ n' = n
Next == Push \/ Pop
Inv == FoldScale(0, q, 2) >= 0 /\ Len(Double(q)) = Len(q)
"#;

/// `Shape::Dyn` integer and boolean conversions and scalar comparisons lowered
/// via `ExprKind::Convert` and executed inline without host callbacks or `RefOp`.
const DYN_SCALAR: &str = r#"EXTENDS Naturals
VARIABLES di, db, n
Init == di = 0 /\ db = TRUE /\ n = 0
Next == n < 3 /\ n' = (IF db THEN n + di + 1 ELSE n + 1) /\ UNCHANGED <<di, db>>
Inv == (IF db THEN di + n ELSE di) >= 0 /\ ((db /\ TRUE) \/ db = FALSE) /\ (di = n \/ n # di)
"#;

/// A lookup on a function with a fixed domain: lowers to `Slice` on the
/// encoded function, not to the map kinds (the negative control).
const MAPCALL: &str = r#"EXTENDS Naturals, TLC
VARIABLES m, n
G(k) == m[k]
Init == m = [k \in 1..3 |-> 0] /\ n = 0
Next == n < 2 /\ G(1) = 0 /\ m' = m /\ n' = n + 1
Inv == \A k \in DOMAIN m : m[k] >= 0
"#;

const REF_MARKERS: &[&str] = &["RefOp", "RefElems"];
/// The host callbacks the generated C calls for the store reference
/// operations.
const REF_DELEGATED: &[&str] = &["h->ref_op", "h->ref_elems"];
const MAP_MARKERS: &[&str] = &["MapGet", "MapPut", "MapBuild", "MapMerge"];
const SORTED_MAP_MARKERS: &[&str] =
    &["SortedMapGet", "SortedMapMember", "SortedMapPut", "SortedMapBuild", "SortedMapMerge", "SortedMapDom", "SortedMapKeys"];
const SET_MARKERS: &[&str] = &["BitMember", "BitSet", "BitSetOp", "BitCard", "Filter", "MapSet"];
/// The sequence loop kinds a structural `Head`/`Tail` recursion lowers to.
const SEQ_LOOP_MARKERS: &[&str] = &["SeqFilter", "Collect", "Fold", "SeqIndex", "IntRange"];
/// Boxed/interpreted value kinds: the interpreter fallback inside the
/// compiled tiers.
const BOXED_MARKERS: &[&str] = &["ValOp", "Apply", "Interp", "ValField"];
const COMPOSE_MARKERS: &[&str] = &["Compose"];
const DYN_SCALAR_MARKERS: &[&str] = &["Convert"];

/// The native consumer this configuration built (the C library, or the JIT
/// under `TLX_JIT=1` with the `jit` feature).
fn native(backend: Backend) -> Consumer {
    match backend {
        Backend::C => Consumer::C,
        Backend::Jit => Consumer::Jit,
    }
}

struct Case {
    name: &'static str,
    harness: Harness,
    markers: &'static [&'static str],
    delegated: &'static [&'static str],
}

impl Case {
    fn row(&self) -> FamilyConsumers {
        self.harness.consumers(self.name, self.markers, self.delegated)
    }
}

fn cases() -> Vec<Case> {
    // `shapes: None` speculates the layout from the reachable states
    // (`Harness::new`); an explicit shape list is only needed for a case
    // whose layout the reachable states do not settle (the encoded store
    // reference, composition, the interpreter fallback).
    let mk = |name: &'static str,
              src: &str,
              shapes: Option<Vec<Shape>>,
              markers: &'static [&'static str],
              delegated: &'static [&'static str]| {
        let mod_name = match name {
            "map-slice" => "MapCall",
            "sorted-map" => "SortedMap",
            "dyn-scalar" => "DynScalar",
            "ref-ops" => "RefOps",
            _ => name,
        };
        let src = module(mod_name, src);
        let harness = match shapes {
            Some(shapes) => Harness::with_shapes(&src, CFG, shapes),
            None => Harness::new(&src, CFG),
        };
        Case { name, harness, markers, delegated }
    };
    // Every `Shape::Ref` slot of a run shares one store.
    let store = StoreRef::new(1 << 20);
    vec![
        mk("ref", BAG, Some(vec![Shape::Ref(store.clone()), Shape::Int { lo: 0, hi: 9 }]), REF_MARKERS, REF_DELEGATED),
        mk(
            "ref-ops",
            REF_OPS,
            Some(vec![
                Shape::Ref(store.clone()),
                Shape::Ref(store.clone()),
                Shape::Ref(store.clone()),
                Shape::Ref(store.clone()),
                Shape::Ref(store.clone()),
                Shape::Ref(store),
                Shape::Int { lo: 0, hi: 3 },
                Shape::Bool,
                Shape::Atom(vec![Value::str("a")].into()),
                Shape::Bool,
                Shape::Bool,
            ]),
            REF_MARKERS,
            REF_DELEGATED,
        ),
        mk("map", MAPS, None, MAP_MARKERS, &[]),
        mk("sorted-map", SORTED_MAPS, None, SORTED_MAP_MARKERS, &[]),
        mk("map-slice", MAPCALL, None, MAP_MARKERS, &[]),
        mk("set", BITSETS, None, SET_MARKERS, &[]),
        mk("seqrec", SEQ_RECURSION, None, SEQ_LOOP_MARKERS, &[]),
        mk("dyn-scalar", DYN_SCALAR, Some(vec![Shape::Dyn, Shape::Dyn, Shape::Int { lo: 0, hi: 9 }]), DYN_SCALAR_MARKERS, &[]),
        mk("compose", COMPOSED, Some(vec![Shape::Int { lo: 0, hi: 4 }; 2]), COMPOSE_MARKERS, &[]),
        mk("dyn", BAG, Some(vec![Shape::Dyn, Shape::Int { lo: 0, hi: 9 }]), BOXED_MARKERS, &[]),
    ]
}

fn row_of<'a>(rows: &'a [FamilyConsumers], name: &str) -> &'a FamilyConsumers {
    rows.iter().find(|r| r.family == name).unwrap_or_else(|| panic!("no row {name}"))
}

/// Every cell of every row is exactly one kind of evidence (execution,
/// delegation or a named gap), the interpreter tiers and the closure
/// executor run the families they lower, and the host classification is
/// exercised rather than vacuously true.
///
/// The executed/delegated cells per family pin the shape of the matrix, so a
/// tier that silently stops running a family fails here instead of passing
/// with a smaller count (docs/development-standards.md CODE-19).
#[test]
fn every_family_reaches_a_named_consumer_or_an_explicit_gap() {
    let cases = cases();
    let rows: Vec<FamilyConsumers> = cases.iter().map(Case::row).collect();
    let mut out = String::new();
    for (c, row) in cases.iter().zip(&rows) {
        row.assert_ok();
        let executed = Consumer::ALL.iter().filter(|k| row.cell(**k).is_executed()).count();
        assert!(executed > 0, "{}: no consumer ran the family", c.name);
        out.push_str(&row.render());
        out.push('\n');
    }

    // The interpreter tiers (tree and the pre-resolved code) and the closure
    // executor lower and run every one of these families.
    for name in ["ref", "ref-ops", "map", "sorted-map", "set", "seqrec", "dyn-scalar", "compose", "dyn"] {
        let row = row_of(&rows, name);
        row.assert_lowered();
        row.assert_executed(Consumer::Closure);
    }

    // ref / ref-ops: the native backend hands the store operations to a host
    // callback.
    for name in ["ref", "ref-ops"] {
        let r = cases.iter().find(|c| c.name == name).unwrap();
        let row = row_of(&rows, name);
        row.assert_delegated(native(r.harness.backend));
        row.assert_executed(Consumer::Host);
        assert!(
            row.cell(Consumer::Unsupported).is_gap(),
            "{name}: non-native functions {:?} (lowering notes: {:?})",
            r.harness.not_native(),
            r.harness.notes
        );
    }

    // map, sorted-map, set, the sequence loops and Dyn scalar conversions run
    // inline in the native backend, with no host callback.
    for name in ["map", "sorted-map", "set", "seqrec", "dyn-scalar"] {
        let r = cases.iter().find(|c| c.name == name).unwrap();
        let row = row_of(&rows, name);
        row.assert_executed(native(r.harness.backend));
        row.assert_gap(Consumer::Host);
        row.assert_gap(Consumer::Unsupported);
    }

    // compose and dyn are refused by the native tiers (Compose and the boxed
    // value kinds), so the host executor keeps them.
    for name in ["compose", "dyn"] {
        let r = cases.iter().find(|c| c.name == name).unwrap();
        let row = row_of(&rows, name);
        row.assert_gap(native(r.harness.backend));
        row.assert_executed(Consumer::Host);
        row.assert_executed(Consumer::Unsupported);
    }

    // The negative control: the map markers are absent because the case
    // lowers its lookup to `Slice`, so the map cells are gaps.
    let slice_case = cases.iter().find(|c| c.name == "map-slice").unwrap();
    let slice = row_of(&rows, "map-slice");
    slice.assert_gap(Consumer::Tree);
    slice.assert_gap(Consumer::Closure);
    slice.assert_gap(native(slice_case.harness.backend));

    assert_host_classification_exercised(&rows);
    note(&out);
}

/// Delegation is not execution: `ref` hands its store operations to the host
/// callback `h->ref_op`, so the native cell is a delegation and the matrix
/// refuses to count it as the native backend running the family.
#[test]
#[should_panic(expected = "expected execution")]
fn a_delegated_operation_is_not_native_execution() {
    let c = cases().into_iter().find(|c| c.name == "ref").unwrap();
    c.row().assert_ok().assert_delegated(native(c.harness.backend)).assert_executed(native(c.harness.backend));
}

/// A whole-model fallback is not native execution: `dyn` lowers none of its
/// functions to the native tiers, so claiming the native backend ran the
/// boxed family must fail.
#[test]
#[should_panic(expected = "expected execution")]
fn a_whole_model_fallback_is_not_native_execution() {
    let c = cases().into_iter().find(|c| c.name == "dyn").unwrap();
    c.row().assert_ok().assert_executed(native(c.harness.backend));
}

/// A family the case never lowers reads as a gap, not as coverage: passing
/// the map markers to a case whose lookup lowers to `Slice` must not claim
/// the interpreter ran the map family.
#[test]
#[should_panic(expected = "expected execution")]
fn a_family_the_case_never_lowers_is_a_gap() {
    let c = cases().into_iter().find(|c| c.name == "map-slice").unwrap();
    c.row().assert_ok().assert_executed(Consumer::Tree);
}

/// The matrix must not pass vacuously: rows that never reach the host are
/// refused, so the delegation rules above are always exercised by some row.
#[test]
#[should_panic(expected = "no family in the matrix runs on the host")]
fn the_host_classification_must_be_exercised() {
    let c = cases().into_iter().find(|c| c.name == "map").unwrap();
    assert_host_classification_exercised(&[c.row()]);
}

/// Kinds no case here lowers, recorded so the gap is explicit rather than a
/// silent zero (CODE-19). The boxed record field access and tuple kinds are
/// reached only through the whole-model fallback this matrix exercises with
/// `dyn`; if a case starts lowering them, this fails and the matrix grows.
#[test]
fn unreached_kinds_are_recorded_gaps() {
    let mut kinds: BTreeSet<&'static str> = BTreeSet::new();
    for c in cases() {
        kinds.extend(c.harness.node_kinds());
    }
    let gaps = ["ValField", "Tuple"];
    let reached: Vec<&str> = gaps.iter().copied().filter(|k| kinds.contains(k)).collect();
    assert!(reached.is_empty(), "these kinds are now lowered by a case: add them to a family row instead of leaving a gap: {reached:?}");
}

// ---------------------------------------------------------------------------
// Exhaustive `RefOp` construction

/// The inventory of `RefOp` variants: one row defines both the exhaustive
/// tag match and the expected-variant list, so a new variant cannot be
/// inventoried without also being expected, and the match cannot compile
/// without it (docs/development-standards.md ARCH-03, ARCH-06).
macro_rules! ref_op_inventory {
    ($($variant:pat => $tag:literal),* $(,)?) => {
        /// The tag of a lowered `RefOp`; the match has no wildcard.
        fn ref_op_tag(op: &RefOp) -> &'static str {
            match op {
                $($variant => $tag,)*
            }
        }

        /// Every `RefOp` variant, in declaration order.
        const ALL_REF_OPS: &[&str] = &[$($tag),*];
    };
}

ref_op_inventory! {
    RefOp::Domain => "Domain",
    RefOp::Apply => "Apply",
    RefOp::Select => "Select",
    RefOp::ValueAt => "ValueAt",
    RefOp::SetAt => "SetAt",
    RefOp::Single => "Single",
    RefOp::Merge => "Merge",
    RefOp::Member => "Member",
    RefOp::InDomain => "InDomain",
    RefOp::Field(_) => "Field",
    RefOp::Cardinality => "Cardinality",
    RefOp::Len => "Len",
    RefOp::Append => "Append",
    RefOp::Head => "Head",
    RefOp::Tail => "Tail",
    RefOp::Concat => "Concat",
    RefOp::SubSeq => "SubSeq",
    RefOp::Tuple => "Tuple",
    RefOp::Record(_) => "Record",
    RefOp::Eq => "Eq",
    RefOp::FromInt => "FromInt",
    RefOp::FromBool => "FromBool",
    RefOp::ToInt => "ToInt",
    RefOp::ToBool => "ToBool",
    RefOp::FromEnc(_) => "FromEnc",
    RefOp::ToEnc(_) => "ToEnc",
}

/// The inventoried variants no fixture constructs (a refusal control drives
/// this with one variant removed).
fn missing_ref_ops(observed: &BTreeSet<&'static str>) -> Vec<&'static str> {
    ALL_REF_OPS.iter().copied().filter(|tag| !observed.contains(tag)).collect()
}

fn expr_ref_ops(e: &Expr, out: &mut BTreeSet<&'static str>) {
    if let ExprKind::RefOp { op, .. } = &*e.kind {
        out.insert(ref_op_tag(op));
    }
    e.for_each_child(&mut |c| expr_ref_ops(c, out));
}

fn stmt_ref_ops(s: &Stmt, out: &mut BTreeSet<&'static str>) {
    if let Some(e) = s.expr() {
        expr_ref_ops(e, out);
    }
    s.for_each_sub_stmt(&mut |b| stmt_ref_ops(b, out));
}

/// The `RefOp` variants constructed by the lowered functions of one case.
fn ref_ops(h: &Harness) -> BTreeSet<&'static str> {
    let mut out = BTreeSet::new();
    if let Some(f) = &h.init {
        stmt_ref_ops(&f.body, &mut out);
    }
    for f in h.actions.iter().flatten() {
        stmt_ref_ops(&f.body, &mut out);
    }
    for p in h.invariants.iter().chain(&h.aprops) {
        expr_ref_ops(&p.body, &mut out);
    }
    out
}

/// Every `RefOp` variant is constructed by a `Shape::Ref` fixture, so a new
/// variant cannot enter the IR unconstructed (dead IR) and an inventory entry
/// cannot stop being exercised (ARCH-03, ARCH-06).
#[test]
fn every_ref_op_variant_is_constructed_by_a_store_fixture() {
    let unique: BTreeSet<&str> = ALL_REF_OPS.iter().copied().collect();
    assert_eq!(unique.len(), ALL_REF_OPS.len(), "duplicate tag in ALL_REF_OPS: {ALL_REF_OPS:?}");
    let cases = cases();
    let mut observed = BTreeSet::new();
    for c in cases.iter().filter(|c| matches!(c.name, "ref" | "ref-ops")) {
        observed.extend(ref_ops(&c.harness));
    }
    let missing = missing_ref_ops(&observed);
    assert!(
        missing.is_empty(),
        "RefOp variants not constructed by a Shape::Ref fixture: {missing:?}; observed: {observed:?}. \
         Lower the variant in a fixture (or delete dead IR, ARCH-03/ARCH-06); do not add it to a gap list."
    );
    note(&format!("ref ops: {} of {} variants constructed\n", observed.len(), ALL_REF_OPS.len()));
}

/// The gate refuses a missing inventoried variant before it accepts the real
/// fixture (HARNESS-11): drop `InDomain` from the observed set and require the
/// gate to name it, then accept the runnable fixture that restores it.
#[test]
fn the_ref_op_gate_refuses_an_unconstructed_variant() {
    let cases = cases();
    let observed: BTreeSet<&'static str> = cases.iter().filter(|c| c.name == "ref-ops").flat_map(|c| ref_ops(&c.harness)).collect();
    assert!(
        missing_ref_ops(&observed).is_empty(),
        "the fixture must construct every inventoried variant: {:?}",
        missing_ref_ops(&observed)
    );
    let mut dropped = observed.clone();
    dropped.remove("InDomain");
    assert_eq!(missing_ref_ops(&dropped), vec!["InDomain"], "the gate must refuse a variant no fixture constructs");
    // Fail-repair: the real fixture constructs `InDomain` (and it must, since
    // the runnable model probes present and absent keys).
    assert!(observed.contains("InDomain"));
}

/// The store fixture is runnable: Init, every action and every invariant are
/// compared across the interpreter, the closure executor and the generated C
/// (or JIT), including the `InDomain` probe on a present (`1`) and an absent
/// (`3`) key. `has1` is always true and `has3` becomes true only after the
/// merge adds key `3`, so both outcomes of the store's domain test are
/// observed on reachable states.
#[test]
fn the_store_fixture_runs_across_consumers() {
    let c = cases().into_iter().find(|c| c.name == "ref-ops").unwrap();
    c.harness.run_reachable(300).assert_ok("ref ops across consumers");
    let (states, _) = c.harness.reachable(300);
    let var =
        |name: &str| c.harness.base.ip.prog.vars.iter().position(|v| &*v.name == name).unwrap_or_else(|| panic!("no variable {name}"));
    let (has1, has3) = (var("has1"), var("has3"));
    let mut present = BTreeSet::new();
    let mut absent_then_present = BTreeSet::new();
    for s in &states {
        if let Value::Bool(v) = &s[has1] {
            present.insert(*v);
        }
        if let Value::Bool(v) = &s[has3] {
            absent_then_present.insert(*v);
        }
    }
    assert_eq!(present, BTreeSet::from([true]), "key 1 is always present");
    assert_eq!(
        absent_then_present,
        BTreeSet::from([false, true]),
        "key 3 starts absent and becomes present, so both InDomain outcomes are executed"
    );
}
