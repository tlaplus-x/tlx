//! Lowerings that keep a fold, a clamped sum, an equality of disjoint kinds
//! and a cartesian product with a constant operand native: before them each
//! was a host region (or an interpreter call) in every action that used it.
//! Each test checks that the functions are native and compares the compiled
//! tier with the interpreter on the reachable states and on random states of
//! the layout.
use std::collections::BTreeSet;

use tlx_testkit::diff::{expr_kinds, stmt_kinds, Harness};
use tlx_testkit::module;

/// The IR kinds of every lowered action and invariant of `h`.
fn all_kinds(h: &Harness) -> BTreeSet<&'static str> {
    let mut kinds = BTreeSet::new();
    for f in h.actions.iter().flatten() {
        stmt_kinds(&f.body, &mut kinds);
    }
    for p in &h.invariants {
        expr_kinds(&p.body, &mut kinds);
    }
    kinds
}

/// Native, without boxed nodes, and equal to the interpreter.
fn assert_native_and_agree(h: &Harness, what: &str, seed: u64) {
    assert!(h.not_native().is_empty(), "{what}: not native: {:?}", h.not_native());
    let k = all_kinds(h);
    assert!(!k.contains("ValOp") && !k.contains("Interp"), "{what}: boxed IR {k:?}");
    let mut report = h.run_reachable(2_000);
    h.run_random(&mut tlx_testkit::Rng::new(seed), 200, &mut report);
    report.assert_ok(what);
    let (ir, native) = report.totals();
    assert_eq!(native.unsupported, 0, "{what}: {}", report.render());
    assert!(ir.agree > 0 && native.agree > 0, "{what}: {}", report.render());
}

/// `Sum(S, f)` written as a `RECURSIVE` operator that takes one element with
/// `CHOOSE` and recurses on the rest (the idiom of specs that do not use the
/// Folds module) is lowered to a fold over the encoded set.
#[test]
fn recursive_set_sum_is_a_native_fold() {
    let src = module(
        "SetSumFold",
        r#"EXTENDS Naturals, FiniteSets
CONSTANTS P, Cap
VARIABLE on
Sum(S, f) ==
    LET RECURSIVE S2(_)
        S2(T) == IF T = {} THEN 0 ELSE LET x == CHOOSE y \in T : TRUE IN f[x] + S2(T \ {x})
    IN S2(S)
W == [p \in P |-> 2]
Init == on = {}
Next == \/ \E p \in P : p \notin on /\ Sum(on, W) + W[p] <= Cap /\ on' = on \cup {p}
        \/ \E p \in on : on' = on \ {p}
Inv == Sum(on, W) <= Cap
"#,
    );
    let h = Harness::new(&src, "CONSTANTS P = {a, b, c, d} Cap = 6\nINIT Init\nNEXT Next\nINVARIANT Inv\n");
    assert!(all_kinds(&h).contains("Fold"), "the sum is not a fold");
    assert_native_and_agree(&h, "set sum", 5101);
}

/// `IF t < k THEN 0 ELSE t` is bounded below by `k`: a sum of such clamped
/// terms over a variable set has addends of one sign, so it folds too (over
/// a constant set the sum is unrolled instead).
#[test]
fn clamped_terms_fold() {
    let src = module(
        "ClampSum",
        r#"EXTENDS Integers
CONSTANT P
VARIABLES d, on
Max0(n) == IF n < 0 THEN 0 ELSE n
Sum(S, f) ==
    LET RECURSIVE S2(_)
        S2(T) == IF T = {} THEN 0 ELSE LET x == CHOOSE y \in T : TRUE IN f[x] + S2(T \ {x})
    IN S2(S)
Init == d = [p \in P |-> 0] /\ on = {}
Next == \/ \E p \in P : \E v \in -2..2 : d' = [d EXCEPT ![p] = v] /\ UNCHANGED on
        \/ \E p \in P : on' = on \cup {p} /\ UNCHANGED d
Over == Sum(on, [p \in P |-> Max0(d[p] - 1)])
Inv == Over <= 3
"#,
    );
    let h = Harness::new(&src, "CONSTANT P = {a, b, c}\nINIT Init\nNEXT Next\nINVARIANT Inv\n");
    assert!(all_kinds(&h).contains("Fold"), "the clamped sum is not a fold");
    assert_native_and_agree(&h, "clamped sum", 5102);
}

/// A model value is never equal to a tuple: comparing a variable whose range
/// is model values with a tuple is `FALSE` without a host comparison.
#[test]
fn model_value_against_tuple_is_native() {
    let src = module(
        "AtomTupleEq",
        r#"CONSTANTS G, Nodes, Idx
VARIABLE rsv
Cards == Nodes \X Idx
Init == rsv = [g \in G |-> CHOOSE n \in G : TRUE]
Next == \E g \in G, h \in G : rsv' = [rsv EXCEPT ![g] = h]
Taken(c) == \E g \in G : rsv[g] = c
Inv == \A c \in Cards : ~Taken(c)
"#,
    );
    let h = Harness::new(&src, "CONSTANTS G = {g1, g2} Nodes = {n1, n2} Idx = {k1, k2}\nINIT Init\nNEXT Next\nINVARIANT Inv\n");
    assert_native_and_agree(&h, "model value against tuple", 5103);
}

/// `{x} \X Idx` with a constant `Idx`: the constant is encoded as a bitset
/// so the product is an encoded set, not a host value.
#[test]
fn product_with_a_constant_operand_is_native() {
    let src = module(
        "ConstProduct",
        r#"CONSTANTS Pods, Nodes, Idx
VARIABLE assign
NodeOf(c) == c[1]
Init == assign = [p \in Pods |-> {}]
Put(p) == assign[p] = {} /\ \E n \in Nodes, i \in Idx : assign' = [assign EXCEPT ![p] = {<<n, i>>}]
Move(p) == assign[p] # {} /\ \E c \in assign[p], c2 \in {NodeOf(CHOOSE x \in assign[p] : TRUE)} \X Idx :
              c2 # c /\ assign' = [assign EXCEPT ![p] = {c2}]
Next == \E p \in Pods : Put(p) \/ Move(p)
Inv == \A p \in Pods : assign[p] \subseteq Nodes \X Idx
"#,
    );
    let h = Harness::new(&src, "CONSTANTS Pods = {q1, q2} Nodes = {n1, n2} Idx = {k1, k2}\nINIT Init\nNEXT Next\nINVARIANT Inv\n");
    assert_native_and_agree(&h, "product with a constant", 5104);
}

fn backend_configs() -> Vec<(&'static str, &'static [(&'static str, &'static str)])> {
    let mut configs: Vec<(&str, &[(&str, &str)])> = vec![
        ("closure", &[("TLX_NO_NATIVE", "1"), ("TLX_JIT", "0"), ("TLX_PARANOID", "1")]),
        ("c", &[("TLX_JIT", "0"), ("TLX_CC_DELAY_MS", "0"), ("TLX_PARANOID", "1")]),
    ];
    #[cfg(feature = "jit")]
    configs.push(("jit", &[("TLX_JIT", "1"), ("TLX_PARANOID", "1")]));
    configs
}

fn disjoint_rsv_shapes() -> (tlx_layout::Shape, tlx_layout::Shape, tlx_layout::Shape) {
    use std::sync::Arc;
    use tlx_layout::{FcnWitness, Shape};
    use tlx_value::{Sym, Value};

    let mut g_vals = vec![Value::ModelValue(Sym::new("a")), Value::ModelValue(Sym::new("b"))];
    g_vals.sort();
    let g_dom: Arc<[Value]> = Arc::from(g_vals);
    let none_atom = Shape::Atom(Arc::from(vec![Value::ModelValue(Sym::new("None"))]));
    let narrow_rsv =
        Shape::Fcn { dom: g_dom.clone(), range: Box::new(none_atom.clone()), witness: FcnWitness::Enumerated, key_variants: Arc::from([]) };
    let wide_rsv = Shape::Fcn {
        dom: g_dom.clone(),
        range: Box::new(Shape::Union(Arc::from(vec![
            none_atom,
            Shape::Tuple(Arc::from(vec![Shape::Atom(g_dom), Shape::Int { lo: 1, hi: 1 }])),
        ]))),
        witness: FcnWitness::Enumerated,
        key_variants: Arc::from([]),
    };
    (narrow_rsv, wide_rsv, Shape::Int { lo: 0, hi: 4 })
}

/// Representation disjointness stays available to `coerce_enc`:
/// a guarded dead disjoint coercion (`IF step = 2 THEN tuple ELSE mv` while
/// `step < 2`) lowers natively to `Fail` with zero boxed nodes and completes
/// across closure, C, and JIT with no layout miss, while an error while
/// computing its source (`<<g, f[3]>>`) reports a real evaluation error.
#[test]
fn disjoint_coercion_dead_branch_and_source_error() {
    use std::sync::Arc;

    use tlx_compile::enc::EncModel;
    use tlx_compile::settings::Settings;
    use tlx_runtime::{explore, Options, Outcome};

    let (narrow_rsv, _, step_shape) = disjoint_rsv_shapes();
    let opts = Options { workers: 1, check_deadlock: false, ..Options::default() };
    let configs = backend_configs();

    // 1. Guarded dead coercion: `step < 2` so `step = 2` is never taken.
    let dead_src = module(
        "DeadDisjointCoercion",
        r#"EXTENDS Naturals
CONSTANTS G, None
VARIABLES rsv, step
Init == rsv = [g \in G |-> None] /\ step = 0
Next == /\ step < 2
        /\ step' = step + 1
        /\ \E g \in G : IF step = 2 THEN rsv' = [rsv EXCEPT ![g] = <<g, 1>>] ELSE UNCHANGED rsv
Inv == \A g \in G : rsv[g] = None
"#,
    );
    let dead_cfg = "CONSTANTS G = {a, b} None = None\nINIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";
    let h_dead = Harness::with_shapes(&dead_src, dead_cfg, vec![narrow_rsv.clone(), step_shape.clone()]);
    assert!(h_dead.not_native().is_empty(), "dead coercion not native: {:?}", h_dead.not_native());
    let k_dead = all_kinds(&h_dead);
    assert!(!k_dead.contains("ValOp") && !k_dead.contains("Interp"), "dead coercion boxed: {k_dead:?}");
    assert!(k_dead.contains("Fail"), "dead coercion should lower to Fail: {k_dead:?}");
    let want_dead = explore(&h_dead.base, &opts);
    assert!(matches!(want_dead.outcome, Outcome::Ok), "{:?}", want_dead.outcome);
    for (label, env) in &configs {
        let settings = Settings::from_lookup(|k| env.iter().find(|(n, _)| *n == k).map(|(_, v)| v.to_string())).expect("settings");
        let base = Arc::new(tlx_testkit::spec::load(&dead_src, dead_cfg));
        let model = EncModel::new(base, h_dead.layout.clone(), Vec::new(), &settings);
        let got = explore(&model, &opts);
        assert!(matches!(got.outcome, Outcome::Ok), "dead coercion [{label}]: {:?}", got.outcome);
        assert_eq!(
            (got.stats.generated, got.stats.distinct, got.stats.depth),
            (want_dead.stats.generated, want_dead.stats.distinct, want_dead.stats.depth),
            "dead coercion [{label}] stats mismatch"
        );
    }

    // 2. Source error while computing the disjoint coercion's value (`f[step + 1]`).
    let err_src = module(
        "SourceErrorDisjointCoercion",
        r#"EXTENDS Naturals
CONSTANTS G, None
VARIABLES rsv, step, f
Init == rsv = [g \in G |-> None] /\ step = 0 /\ f = <<1, 2>>
Next == /\ step < 3
        /\ step' = step + 1
        /\ UNCHANGED f
        /\ \E g \in G : IF step = 2 THEN rsv' = [rsv EXCEPT ![g] = <<g, f[step + 1]>>] ELSE UNCHANGED rsv
Inv == \A g \in G : rsv[g] = None
"#,
    );
    let err_cfg = "CONSTANTS G = {a, b} None = None\nINIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";
    let f_shape =
        tlx_layout::Shape::Tuple(Arc::from(vec![tlx_layout::Shape::Int { lo: 1, hi: 2 }, tlx_layout::Shape::Int { lo: 1, hi: 2 }]));
    let h_err = Harness::with_shapes(&err_src, err_cfg, vec![narrow_rsv, step_shape, f_shape]);
    assert!(h_err.not_native().is_empty(), "source-error coercion not native: {:?}", h_err.not_native());
    let k_err = all_kinds(&h_err);
    assert!(!k_err.contains("ValOp") && !k_err.contains("Interp"), "source-error coercion boxed: {k_err:?}");
    assert!(k_err.contains("Fail"), "source-error coercion should still lower to Fail: {k_err:?}");
    let want_err = explore(&h_err.base, &opts);
    assert!(matches!(want_err.outcome, Outcome::Error(_)), "expected interp error: {:?}", want_err.outcome);
    for (label, env) in &configs {
        let settings = Settings::from_lookup(|k| env.iter().find(|(n, _)| *n == k).map(|(_, v)| v.to_string())).expect("settings");
        let base = Arc::new(tlx_testkit::spec::load(&err_src, err_cfg));
        let model = EncModel::new(base, h_err.layout.clone(), Vec::new(), &settings);
        let got = explore(&model, &opts);
        assert!(
            matches!(&got.outcome, Outcome::Error(e) if !e.is_layout_miss()),
            "source-error coercion [{label}]: expected evaluation error (not layout miss), got {:?}",
            got.outcome
        );
    }
}

/// Reaching the disjoint coercion (`LayoutMissDisjoint` from a narrow
/// atom-only slot) reports a layout miss across closure, C, and JIT, and the
/// widened union layout reproduces the exact oracle (11 generated, 7 distinct,
/// depth 5).
#[test]
fn disjoint_coercion_reached_layout_miss_and_widened_oracle() {
    use std::sync::Arc;

    use tlx_compile::enc::EncModel;
    use tlx_compile::settings::Settings;
    use tlx_runtime::{explore, Options, Outcome};

    let (narrow_rsv, wide_rsv, step_shape) = disjoint_rsv_shapes();
    let opts = Options { workers: 1, check_deadlock: false, ..Options::default() };
    let configs = backend_configs();

    let miss_src = module(
        "LayoutMissDisjointInline",
        r#"EXTENDS Naturals
CONSTANTS G, None
VARIABLES rsv, step
Init == rsv = [g \in G |-> None] /\ step = 0
Next == /\ step < 4
        /\ step' = step + 1
        /\ \E g \in G : IF step = 2 THEN rsv' = [rsv EXCEPT ![g] = <<g, 1>>] ELSE UNCHANGED rsv
Inv == \A g \in G : rsv[g] = None \/ rsv[g][2] = 1
"#,
    );
    let miss_cfg = "CONSTANTS G = {a, b} None = None\nINIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";
    let h_narrow = Harness::with_shapes(&miss_src, miss_cfg, vec![narrow_rsv, step_shape.clone()]);
    assert!(h_narrow.native.actions.iter().all(|&n| n), "narrow miss action not native: {:?}", h_narrow.not_native());
    let mut act_kinds = BTreeSet::new();
    for f in h_narrow.actions.iter().flatten() {
        stmt_kinds(&f.body, &mut act_kinds);
    }
    assert!(!act_kinds.contains("ValOp") && !act_kinds.contains("Interp"), "narrow miss action boxed: {act_kinds:?}");
    assert!(act_kinds.contains("Fail"), "narrow miss action should lower to Fail: {act_kinds:?}");

    let want_miss = explore(&h_narrow.base, &opts);
    assert!(matches!(want_miss.outcome, Outcome::Ok), "{:?}", want_miss.outcome);
    assert_eq!((want_miss.stats.generated, want_miss.stats.distinct, want_miss.stats.depth), (11, 7, 5));

    let h_wide = Harness::with_shapes(&miss_src, miss_cfg, vec![wide_rsv, step_shape]);
    assert!(h_wide.not_native().is_empty(), "widened layout not native: {:?}", h_wide.not_native());

    for (label, env) in &configs {
        let settings = Settings::from_lookup(|k| env.iter().find(|(n, _)| *n == k).map(|(_, v)| v.to_string())).expect("settings");

        let base_narrow = Arc::new(tlx_testkit::spec::load(&miss_src, miss_cfg));
        let model_narrow = EncModel::new(base_narrow, h_narrow.layout.clone(), Vec::new(), &settings);
        let got_narrow = explore(&model_narrow, &opts);
        assert!(
            matches!(&got_narrow.outcome, Outcome::Error(e) if e.is_layout_miss()),
            "narrow miss [{label}]: expected layout miss, got {:?}",
            got_narrow.outcome
        );

        let base_wide = Arc::new(tlx_testkit::spec::load(&miss_src, miss_cfg));
        let model_wide = EncModel::new(base_wide, h_wide.layout.clone(), Vec::new(), &settings);
        let got_wide = explore(&model_wide, &opts);
        assert!(matches!(got_wide.outcome, Outcome::Ok), "wide [{label}]: {:?}", got_wide.outcome);
        assert_eq!((got_wide.stats.generated, got_wide.stats.distinct, got_wide.stats.depth), (11, 7, 5), "wide [{label}] stats mismatch");
    }
}
