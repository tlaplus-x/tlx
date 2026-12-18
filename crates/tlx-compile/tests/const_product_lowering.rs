//! Bounded constant Cartesian product (`A \X B`) lowering tests.
//!
//! Covers:
//! 1. Overlapping lazy unions (`(SUBSET {1}) \cup (SUBSET {1})`, `UNION {SUBSET {1}, SUBSET {1}}`)
//!    in `ActionIter` (`p' \in A \X s` and `p' \in s \X A`): exact successor
//!    multisets (4 successors per state) and `-tlc` counts across interpreter,
//!    closure IR, C, and JIT (including `TLX_PARANOID=1`); plus `SetExt`
//!    (`Cardinality`, `\in`, `=`, assignment) lowering natively.
//! 2. Duplicate-free (`SUBSET {1}`) vs duplicate-producing lazy constant
//!    factors in both orientations.
//! 3. Positive small compact interval controls (`1..3`) and swapped factors.
//! 4. Partial-fit constant controls (ints `{2, 3}`, interval `2..3`, atoms
//!    `{b, c}`, and tight partner universe `1..2048`) retaining every element
//!    in both orientations.
//! 5. Exact element witnesses (`{1..2}` preserving `ToString(1..2) = "1..2"`,
//!    mixed `{{1}, 1..2}`, and non-reducible `{SUBSET {1}}`).
//! 6. Failing operand paired with an empty factor (`{}` and `2..1`) in both
//!    orientations, plus non-set paired with `{}`.
//! 7. Bounded early rejection for huge compact intervals (`1..1_000_000_000`)
//!    and large lazy powersets (`SUBSET (1..20)`, `SUBSET (1..40)`) paired
//!    with tiny dynamic partners in both orientations and both `SetMode`s.

use std::collections::BTreeMap;
use std::sync::Arc;

use tlx_compile::enc::EncModel;
use tlx_layout::{Layout, SetWitness, Shape};
use tlx_runtime::{explore, Model, Options, Outcome};
use tlx_testkit::diff::Harness;
use tlx_testkit::{module, spec};

use crate::support::{self, all_kinds, assert_native_and_agree};

fn state_key<M: Model>(model: &M, s: &M::State) -> String {
    let vals = model.state_values(s).expect("state_values");
    vals.iter().map(|v| format!("{v}")).collect::<Vec<_>>().join(" | ")
}

/// Collect exact successor multisets per reachable state (keyed by rendered
/// `Model::state_values`, preserving witness distinctions like `1..2` vs `{1, 2}`)
/// for `model` via `Model::init_states` and `Model::successors`.
fn successor_multisets<M: Model>(model: &M) -> BTreeMap<String, BTreeMap<String, usize>>
where
    M::State: Clone,
{
    let mut visited: BTreeMap<String, M::State> = BTreeMap::new();
    let mut queue: Vec<(String, M::State)> = Vec::new();
    model
        .init_states(&mut |s| {
            let key = state_key(model, &s);
            if !visited.contains_key(&key) {
                visited.insert(key.clone(), s.clone());
                queue.push((key, s));
            }
        })
        .expect("init_states");
    let mut graph: BTreeMap<String, BTreeMap<String, usize>> = BTreeMap::new();
    let mut idx = 0;
    while idx < queue.len() {
        let (key, state) = queue[idx].clone();
        idx += 1;
        let mut multiset: BTreeMap<String, usize> = BTreeMap::new();
        model
            .successors(&state, &mut |next, _| {
                let nkey = state_key(model, &next);
                *multiset.entry(nkey.clone()).or_insert(0) += 1;
                if !visited.contains_key(&nkey) {
                    visited.insert(nkey.clone(), next.clone());
                    queue.push((nkey, next));
                }
                true
            })
            .expect("successors");
        graph.insert(key, multiset);
    }
    graph
}

/// Compare exact successor multisets and `-tlc` exploration stats across the
/// interpreter and every compiled backend (`ir`, `c`, `jit`, normal + paranoid).
fn assert_multisets_and_explore_agree(
    src: &str,
    cfg: &str,
    layout: &Arc<Layout>,
    label: &str,
) -> BTreeMap<String, BTreeMap<String, usize>> {
    let base = Arc::new(spec::load(src, cfg));
    base.ip.set_compatibility(true);
    let interp_graph = successor_multisets(base.as_ref());

    for paranoid in [false, true] {
        for (backend, settings) in support::backends(paranoid) {
            let model = EncModel::new(base.clone(), layout.clone(), vec![], &settings);
            let comp_graph = successor_multisets(&model);
            assert_eq!(comp_graph, interp_graph, "{label}: successor multiset mismatch on {backend} (paranoid={paranoid})");
        }
    }
    support::assert_explore_all_backends_and_paranoid(src, cfg, layout, label);
    interp_graph
}

fn assert_error_or_ok_agree_all_backends(src: &str, cfg: &str, layout: &Arc<Layout>, label: &str, expect_error: bool) {
    let base = Arc::new(spec::load(src, cfg));
    base.ip.set_compatibility(true);
    let opts = Options { workers: 1, check_deadlock: false, ..Options::default() };
    let interp = explore(base.as_ref(), &opts);
    assert_eq!(matches!(interp.outcome, Outcome::Error(_)), expect_error, "{label}: unexpected interpreter outcome {:?}", interp.outcome);

    for paranoid in [false, true] {
        for (backend, settings) in support::backends(paranoid) {
            let model = EncModel::new(base.clone(), layout.clone(), vec![], &settings);
            let got = explore(&model, &opts);
            match (&interp.outcome, &got.outcome) {
                (Outcome::Error(a), Outcome::Error(b)) => {
                    assert_eq!(
                        a.kind, b.kind,
                        "{label}: error kind mismatch on {backend} (paranoid={paranoid}): interp={a:?} compiled={b:?}"
                    );
                }
                _ => assert_eq!(got.outcome, interp.outcome, "{label}: outcome mismatch on {backend} (paranoid={paranoid})"),
            }
            assert_eq!(got.stats.distinct, interp.stats.distinct, "{label}: distinct on {backend} (paranoid={paranoid})");
            assert_eq!(got.stats.generated, interp.stats.generated, "{label}: generated on {backend} (paranoid={paranoid})");
            assert_eq!(got.stats.depth, interp.stats.depth, "{label}: depth on {backend} (paranoid={paranoid})");
        }
    }
}

/// Overlapping lazy union `A == (SUBSET {1}) \cup (SUBSET {1})` (and `UNION {SUBSET {1}, SUBSET {1}}`)
/// as a constant product factor of an action assignment must preserve the exact
/// 4-successor multiset in both `A \X s` and `s \X A`, while lowering natively
/// under `SetMode::SetExt`.
#[test]
fn overlapping_lazy_union_const_product_preserves_multiset_and_lowers_in_set_ext() {
    let cfg = "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n";
    let cup_cases = [
        ("cup_left", "A == (SUBSET {1}) \\cup (SUBSET {1})", "p = <<{}, 0>>", "p' \\in A \\X s"),
        ("cup_right", "A == (SUBSET {1}) \\cup (SUBSET {1})", "p = <<0, {}>>", "p' \\in s \\X A"),
    ];

    for (idx, (label, def_a, init_p, next_p)) in cup_cases.iter().enumerate() {
        let src = module(
            &format!("OverlapConstProd{idx}"),
            &format!(
                r#"VARIABLES s, p
{def_a}
Init == s = {{0}} /\ {init_p}
Next == s' = s /\ {next_p}
"#
            ),
        );
        let h = Harness::new(&src, cfg);
        let graph = assert_multisets_and_explore_agree(&src, cfg, &h.layout, label);
        // 2 reachable states (`<<{}, 0>>` and `<<{1}, 0>>` or swapped), each emitting
        // 4 successors (multiplicity 2 for each of the 2 distinct successors).
        assert_eq!(graph.len(), 2, "{label}: expected 2 reachable states");
        for (state, multiset) in &graph {
            let total: usize = multiset.values().sum();
            assert_eq!(total, 4, "{label}: state {state} expected 4 successors, got {multiset:?}");
            assert!(multiset.values().all(|&c| c == 2), "{label}: expected multiplicity 2 per successor, got {multiset:?}");
        }
    }

    // Overlapping `UNION {SUBSET {1}, SUBSET {1, 2}}` (distinct members whose
    // elements overlap): 4 distinct successors per state, 6 total (`{}` and `{1}`
    // each emitted twice, `{2}` and `{1, 2}` once).
    for (idx, (label, init_p, next_p)) in
        [("big_union_left", "p = <<{}, 0>>", "p' \\in A \\X s"), ("big_union_right", "p = <<0, {}>>", "p' \\in s \\X A")].iter().enumerate()
    {
        let src = module(
            &format!("OverlapUnionConstProd{idx}"),
            &format!(
                r#"VARIABLES s, p
A == UNION {{SUBSET {{1}}, SUBSET {{1, 2}}}}
Init == s = {{0}} /\ {init_p}
Next == s' = s /\ {next_p}
"#
            ),
        );
        let h = Harness::new(&src, cfg);
        let graph = assert_multisets_and_explore_agree(&src, cfg, &h.layout, label);
        assert_eq!(graph.len(), 4, "{label}: expected 4 reachable states");
        for (state, multiset) in &graph {
            let total: usize = multiset.values().sum();
            assert_eq!(total, 6, "{label}: state {state} expected 6 successors, got {multiset:?}");
            let mut counts: Vec<usize> = multiset.values().copied().collect();
            counts.sort();
            assert_eq!(counts, vec![1, 1, 2, 2], "{label}: unexpected multiplicity distribution for {state}: {multiset:?}");
        }
    }

    // Under `SetMode::SetExt` (`Cardinality`, `\in`, `q' = A \X s`), the overlapping
    // lazy union is deduplicated safely and lowers natively in both orientations.
    for (idx, (label, prod_expr, probe_elem)) in
        [("set_ext_left", "A \\X s", "<<{1}, 0>>"), ("set_ext_right", "s \\X A", "<<0, {1}>>")].iter().enumerate()
    {
        let src = module(
            &format!("OverlapConstProdExt{idx}"),
            &format!(
                r#"EXTENDS FiniteSets
VARIABLES s, q
A == (SUBSET {{1}}) \cup (SUBSET {{1}})
Init == s = {{0}} /\ q = {{}}
Next == s' = {{0}} /\ q' = ({prod_expr})
Inv == Cardinality({prod_expr}) = 2 /\ ({probe_elem} \in ({prod_expr}))
"#
            ),
        );
        let cfg_inv = "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";
        let h = Harness::new(&src, cfg_inv);
        assert_native_and_agree(&h, label, 5200 + idx as u64);
        support::assert_explore_all_backends_and_paranoid(&src, cfg_inv, &h.layout, label);
    }
}

/// Duplicate-free lazy constant factor (`SUBSET {1}`) lowers natively in
/// `ActionIter` in both orientations (2 successors per state), contrasting
/// with duplicate-producing `(SUBSET {1}) \cup (SUBSET {1})` (4 successors).
#[test]
fn duplicate_free_subset_const_product_lowers_natively_both_orientations() {
    let cfg = "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n";
    for (idx, (label, init_p, next_p)) in
        [("subset_left", "p = <<{}, 0>>", "p' \\in B \\X s"), ("subset_right", "p = <<0, {}>>", "p' \\in s \\X B")].iter().enumerate()
    {
        let src = module(
            &format!("DupFreeConstProd{idx}"),
            &format!(
                r#"VARIABLES s, p
B == SUBSET {{1}}
Init == s = {{0}} /\ {init_p}
Next == s' = s /\ {next_p}
"#
            ),
        );
        let h = Harness::new(&src, cfg);
        assert_native_and_agree(&h, label, 5210 + idx as u64);
        let graph = assert_multisets_and_explore_agree(&src, cfg, &h.layout, label);
        assert_eq!(graph.len(), 2, "{label}: expected 2 reachable states");
        for (state, multiset) in &graph {
            let total: usize = multiset.values().sum();
            assert_eq!(total, 2, "{label}: state {state} expected 2 successors, got {multiset:?}");
            assert!(multiset.values().all(|&c| c == 1), "{label}: expected multiplicity 1 per successor, got {multiset:?}");
        }
    }
}

/// Positive small compact interval controls (`1..3`) with both integer and atom
/// dynamic partners lower natively in both orientations and agree across all
/// backends.
#[test]
fn small_interval_const_product_lowers_natively_both_orientations() {
    let cases = [
        (
            "int_partner_left",
            "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n",
            r#"EXTENDS Integers, FiniteSets
VARIABLES s, p
Init == s = {1, 2} /\ p = <<1, 1>>
Next == /\ s' \in {{1}, {1, 2}}
        /\ p' \in (1..3) \X s
Inv == Cardinality((1..3) \X s) = 3 * Cardinality(s)
"#,
        ),
        (
            "int_partner_right",
            "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n",
            r#"EXTENDS Integers, FiniteSets
VARIABLES s, p
Init == s = {1, 2} /\ p = <<1, 1>>
Next == /\ s' \in {{1}, {1, 2}}
        /\ p' \in s \X (1..3)
Inv == Cardinality(s \X (1..3)) = 3 * Cardinality(s)
"#,
        ),
        (
            "atom_partner_left",
            "CONSTANTS A = {a, b}\nINIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n",
            r#"EXTENDS Integers, FiniteSets
CONSTANT A
VARIABLES s, p
Init == s = A /\ p = <<1, CHOOSE x \in A : TRUE>>
Next == /\ s' \in SUBSET A
        /\ p' \in (1..3) \X s
Inv == Cardinality((1..3) \X s) = 3 * Cardinality(s)
"#,
        ),
        (
            "atom_partner_right",
            "CONSTANTS A = {a, b}\nINIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n",
            r#"EXTENDS Integers, FiniteSets
CONSTANT A
VARIABLES s, p
Init == s = A /\ p = <<CHOOSE x \in A : TRUE, 1>>
Next == /\ s' \in SUBSET A
        /\ p' \in s \X (1..3)
Inv == Cardinality(s \X (1..3)) = 3 * Cardinality(s)
"#,
        ),
    ];

    for (idx, (label, cfg, body)) in cases.iter().enumerate() {
        let src = module(&format!("SmallIntervalProd{idx}"), body);
        let h = Harness::new(&src, cfg);
        assert_native_and_agree(&h, label, 5220 + idx as u64);
        assert_multisets_and_explore_agree(&src, cfg, &h.layout, label);
    }
}

/// Partial-fit constants whose elements only partially overlap the dynamic
/// partner's universe (`{2, 3}`, `2..3` against `{1, 2}`; `{b, c}` against
/// `{a, b}`; and `{1, 2}` against a 2048-element integer universe) must retain
/// every element and lower natively in both orientations.
#[test]
fn partial_fit_const_product_retains_every_element_both_orientations() {
    let int_cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";
    let int_cases = [
        ("int_set_left", "{2, 3} \\X s", "p = <<2, 1>>", "p[1] \\in {2, 3} /\\ p[2] \\in {1, 2}"),
        ("int_set_right", "s \\X {2, 3}", "p = <<1, 2>>", "p[1] \\in {1, 2} /\\ p[2] \\in {2, 3}"),
        ("int_iv_left", "(2..3) \\X s", "p = <<2, 1>>", "p[1] \\in 2..3 /\\ p[2] \\in {1, 2}"),
        ("int_iv_right", "s \\X (2..3)", "p = <<1, 2>>", "p[1] \\in {1, 2} /\\ p[2] \\in 2..3"),
    ];
    for (idx, (label, prod, init_p, inv_p)) in int_cases.iter().enumerate() {
        let src = module(
            &format!("PartialFitInt{idx}"),
            &format!(
                r#"EXTENDS Integers, FiniteSets
VARIABLES s, p
Init == s = {{1, 2}} /\ {init_p}
Next == s' = s /\ p' \in {prod}
Inv == ({inv_p}) /\ Cardinality({prod}) = 4
"#
            ),
        );
        let h = Harness::new(&src, int_cfg);
        assert_native_and_agree(&h, label, 5230 + idx as u64);
        let graph = assert_multisets_and_explore_agree(&src, int_cfg, &h.layout, label);
        assert_eq!(graph.len(), 4, "{label}: all 4 pairs (retaining out-of-partner element 3) must be reached");
    }

    // Atom partial fit: partner universe is `{a, b}`, constant factor is `{b, c}`.
    let atom_cfg = "CONSTANTS Left = {a, b} Right = {b, c}\nINIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";
    for (idx, (label, prod, init_p)) in [
        ("atom_left", "Right \\X s", "p = <<CHOOSE x \\in Right : TRUE, CHOOSE y \\in Left : TRUE>>"),
        ("atom_right", "s \\X Right", "p = <<CHOOSE y \\in Left : TRUE, CHOOSE x \\in Right : TRUE>>"),
    ]
    .iter()
    .enumerate()
    {
        let src = module(
            &format!("PartialFitAtom{idx}"),
            &format!(
                r#"EXTENDS FiniteSets
CONSTANTS Left, Right
VARIABLES s, p
Init == s = Left /\ {init_p}
Next == s' = s /\ p' \in {prod}
Inv == Cardinality({prod}) = 4
"#
            ),
        );
        let h = Harness::new(&src, atom_cfg);
        assert_native_and_agree(&h, label, 5240 + idx as u64);
        let graph = assert_multisets_and_explore_agree(&src, atom_cfg, &h.layout, label);
        assert_eq!(graph.len(), 4, "{label}: all 4 atom pairs (retaining c outside Left) must be reached");
    }

    // Tight partner budget (`u = 2048`, so `max_u = 4096 / 2048 = 2`): constant `{1, 2}`
    // must bypass the partner's 2048-element universe and fit tightly into `Int{1..2}`
    // so `2 * 2048 = 4096 <= MAX_BITSET_UNIVERSE` lowers natively.
    let tight_src = module(
        "TightBudgetConstProd",
        r#"EXTENDS Integers, FiniteSets
VARIABLES s, p
Init == s = {1} /\ p = <<1, 1>>
Next == s' = s /\ p' \in {1, 2} \X s
Inv == Cardinality({1, 2} \X s) = 2
"#,
    );
    let tight_s = Shape::Set { elem: Box::new(Shape::Int { lo: 1, hi: 2048 }), max_card: 1, witness: SetWitness::Enumerated };
    let tight_p = Shape::Tuple(Arc::from([Shape::Int { lo: 1, hi: 2 }, Shape::Int { lo: 1, hi: 2048 }]));
    let h = Harness::with_shapes(&tight_src, int_cfg, vec![tight_s, tight_p]);
    assert_native_and_agree(&h, "tight budget 2x2048", 5245);
    assert_multisets_and_explore_agree(&tight_src, int_cfg, &h.layout, "tight budget 2x2048");
}

/// Exact element witnesses (`{1..2}` preserving `ToString(1..2) = "1..2"` against
/// an enumerated-set partner, mixed `{{1}, 1..2}`, and non-reducible `{SUBSET {1}}`)
/// must be preserved in both orientations.
#[test]
fn const_product_preserves_exact_element_witnesses() {
    let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";

    // 1. `{1..2}` paired with enumerated-set partner `s = {{1}}`:
    //    `p[1]` (or `p[2]`) must remain `Value::Interval(1, 2)` so `ToString` yields `"1..2"`.
    for (idx, (label, init_p, next_p, check)) in [
        ("interval_elem_left", "p = <<1..2, {1}>>", "p' \\in A \\X s", r#"ToString(p[1]) = "1..2""#),
        ("interval_elem_right", "p = <<{1}, 1..2>>", "p' \\in s \\X A", r#"ToString(p[2]) = "1..2""#),
    ]
    .iter()
    .enumerate()
    {
        let src = module(
            &format!("WitnessIntervalElem{idx}"),
            &format!(
                r#"EXTENDS Integers, TLC
VARIABLES s, p
A == {{1..2}}
Init == s = {{{{1}}}} /\ {init_p}
Next == s' = s /\ {next_p}
Inv == {check}
"#
            ),
        );
        let h = Harness::new(&src, cfg);
        assert_multisets_and_explore_agree(&src, cfg, &h.layout, label);
    }

    // 2. Mixed witnesses `{{1}, 1..2}` and non-reducible lazy element `{SUBSET {1}}`:
    //    must preserve exact element witnesses/lazy behavior across all backends.
    for (idx, (label, def_a, init_p, next_p, inv_p)) in [
        ("mixed_witness_left", "A == {{1}, 1..2}", "p = <<{1}, 0>>", "p' \\in A \\X s", r#"ToString(p[1]) \in {"{1}", "1..2"}"#),
        ("mixed_witness_right", "A == {{1}, 1..2}", "p = <<0, {1}>>", "p' \\in s \\X A", r#"ToString(p[2]) \in {"{1}", "1..2"}"#),
        ("lazy_elem_left", "A == {SUBSET {1}}", "p = <<SUBSET {1}, 0>>", "p' \\in A \\X s", r#"ToString(p[1]) = "SUBSET {1}""#),
        ("lazy_elem_right", "A == {SUBSET {1}}", "p = <<0, SUBSET {1}>>", "p' \\in s \\X A", r#"ToString(p[2]) = "SUBSET {1}""#),
    ]
    .iter()
    .enumerate()
    {
        let src = module(
            &format!("WitnessMixedOrLazy{idx}"),
            &format!(
                r#"EXTENDS Integers, TLC
VARIABLES s, p
{def_a}
Init == s = {{0}} /\ {init_p}
Next == s' = s /\ {next_p}
Inv == {inv_p}
"#
            ),
        );
        let h = Harness::new(&src, cfg);
        assert_multisets_and_explore_agree(&src, cfg, &h.layout, label);
    }
}

/// Failing operands paired with an empty factor (`{}` or `2..1`) must report the
/// exact operand error in either orientation, and non-set `1` paired with `{}`
/// must preserve TLC's left-to-right emptiness check (`{} \X 1` succeeds empty,
/// `1 \X {}` errors).
#[test]
fn failing_operand_paired_with_empty_factor_preserves_errors_both_orientations() {
    let cfg = "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n";

    // Encoded bitset expression failing via out-of-domain function application,
    // paired with `{}` and with empty interval `2..1` in both orientations.
    let bitset_fail_cases = [
        ("empty_set_left_bitset_fail", "{} \\X BadSet"),
        ("bitset_fail_left_empty_set", "BadSet \\X {}"),
        ("empty_iv_left_bitset_fail", "(2..1) \\X BadSet"),
        ("bitset_fail_left_empty_iv", "BadSet \\X (2..1)"),
    ];
    for (idx, (label, prod)) in bitset_fail_cases.iter().enumerate() {
        let src = module(
            &format!("EmptyFailBitset{idx}"),
            &format!(
                r#"EXTENDS Integers
VARIABLES step, p
F == [i \in {{1}} |-> {{1}}]
BadSet == IF step = 1 THEN F[2] ELSE {{1}}
Init == step = 0 /\ p = <<1, 1>>
Next == /\ step < 2
        /\ step' = step + 1
        /\ (IF step = 0 THEN p' = p ELSE p' \in {prod})
"#
            ),
        );
        let layout = Arc::new(Layout::new(vec![
            Shape::Int { lo: 0, hi: 2 },
            Shape::Tuple(Arc::from([Shape::Int { lo: 1, hi: 1 }, Shape::Int { lo: 1, hi: 1 }])),
        ]));
        assert_error_or_ok_agree_all_backends(&src, cfg, &layout, label, true);
    }

    // Division by zero paired with `{}` in both orientations.
    for (idx, (label, prod)) in [("empty_left_div0", "{} \\X {1 \\div 0}"), ("div0_left_empty", "{1 \\div 0} \\X {}")].iter().enumerate() {
        let src = module(
            &format!("EmptyFailDiv0{idx}"),
            &format!(
                r#"EXTENDS Integers
VARIABLE p
Init == p = 0
Next == p' \in {prod}
"#
            ),
        );
        let layout = Arc::new(Layout::new(vec![Shape::Int { lo: 0, hi: 0 }]));
        assert_error_or_ok_agree_all_backends(&src, cfg, &layout, label, true);
    }

    // Non-set `1` paired with `{}`: `{} \X 1` is empty (no error), `1 \X {}` errors.
    for (idx, (label, prod, expect_err)) in [("empty_x_nonset", "{} \\X 1", false), ("nonset_x_empty", "1 \\X {}", true)].iter().enumerate()
    {
        let src = module(
            &format!("EmptyNonSet{idx}"),
            &format!(
                r#"VARIABLE p
Init == p = 0
Next == p' \in {prod}
"#
            ),
        );
        let layout = Arc::new(Layout::new(vec![Shape::Int { lo: 0, hi: 0 }]));
        assert_error_or_ok_agree_all_backends(&src, cfg, &layout, label, *expect_err);
    }
}

/// Huge compact intervals (`1..1_000_000_000`) and large lazy powersets
/// (`SUBSET (1..20)`, `SUBSET (1..40)`) paired with a tiny dynamic partner
/// (`s = {}` of universe `{0}`) must reject early at compile time without
/// materializing the huge factor and agree with the interpreter across all
/// backends in both `ActionIter` and `SetExt`.
#[test]
fn huge_interval_and_powerset_reject_early_without_materializing() {
    let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";
    let huge_cases = [
        ("huge_iv_left", "(1..1000000000) \\X s"),
        ("huge_iv_right", "s \\X (1..1000000000)"),
        ("huge_sub20_left", "(SUBSET (1..20)) \\X s"),
        ("huge_sub20_right", "s \\X (SUBSET (1..20))"),
        ("huge_sub40_left", "(SUBSET (1..40)) \\X s"),
        ("huge_sub40_right", "s \\X (SUBSET (1..40))"),
        ("huge_diff_left", "((SUBSET (1..20)) \\ {{1}}) \\X s"),
        ("huge_diff_right", "s \\X ((SUBSET (1..20)) \\ {{1}})"),
    ];

    for (idx, (label, prod)) in huge_cases.iter().enumerate() {
        let src = module(
            &format!("HugeConstProd{idx}"),
            &format!(
                r#"EXTENDS Integers, FiniteSets
VARIABLES s, p
Init == s = {{}} /\ p = 0
Next == \/ (s' = s /\ p' \in {prod})
        \/ (s' = {{}} /\ p' = 0)
Inv == (s = {{}} => ({prod}) = {{}}) /\ (p = 0)
"#
            ),
        );
        // Tiny dynamic partner universe (`{0}`, universe size 1).
        let tiny_s = Shape::Set { elem: Box::new(Shape::Int { lo: 0, hi: 0 }), max_card: 1, witness: SetWitness::Enumerated };
        let layout = Arc::new(Layout::new(vec![tiny_s, Shape::Int { lo: 0, hi: 0 }]));
        let h = Harness::with_shapes(&src, cfg, layout.vars.clone());
        let kinds = all_kinds(&h);
        assert!(!kinds.contains("Filter"), "{label}: huge constant factor must reject before bitset Filter lowering: {kinds:?}");
        assert_multisets_and_explore_agree(&src, cfg, &layout, label);
    }
}
