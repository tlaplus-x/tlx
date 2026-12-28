//! End-to-end all-backend (`-interp`, IR closure, C native, Cranelift JIT)
//! and `TLX_PARANOID=1` regression tests for unbounded `Shape::Int`
//! (`i64::MIN..=i64::MAX`) C codegen, offset arithmetic, and syntactic
//! perturbations.

use crate::support;

use std::sync::Arc;

use tlx_compile::enc::EncModel;
use tlx_layout::{Layout, Shape};
use tlx_runtime::{explore, Model, Options, Outcome};
use tlx_testkit::spec;

fn run_all_backends(src: &str, cfg: &str, layout: Arc<Layout>, label: &str) -> u64 {
    let base = Arc::new(spec::load(src, cfg));
    let opts = Options { workers: 1, check_deadlock: false, ..Options::default() };
    let interp = explore(base.as_ref(), &opts);
    assert_eq!(interp.outcome, Outcome::Ok, "{label}: interpreter outcome");
    assert!(interp.stats.distinct > 0, "{label}: non-empty state space");

    for (name, settings) in support::backends(true) {
        let model = EncModel::new(base.clone(), layout.clone(), vec![], &settings);
        if name == "c" {
            assert!(
                model.notes.iter().any(|n| n.contains("native code:") && n.contains("1/1 invariants")),
                "{label}: C backend must compile invariant natively (notes: {:?})",
                model.notes
            );
        }
        let compiled = explore(&model, &opts);
        assert_eq!(compiled.outcome, interp.outcome, "{label}: {name} paranoid outcome mismatch");
        assert_eq!(compiled.stats.distinct, interp.stats.distinct, "{label}: {name} paranoid distinct mismatch");
        assert_eq!(compiled.stats.generated, interp.stats.generated, "{label}: {name} paranoid generated mismatch");
    }
    interp.stats.distinct
}

/// Minimized reproducer where `DOMAIN (0 :> {})` lowers to `ConstElems` with
/// unbounded `Shape::Int { lo: i64::MIN, hi: i64::MAX }`. Previously, C codegen
/// emitted `(-9223372036854775808LL)` which C11 promoted to `uint64_t`, causing
/// `y0 >= -1` to compare `0ULL >= UINT64_MAX` (`false`) under `cc -O2`.
#[test]
fn const_domain_unbounded_int_reproducer_all_backends_paranoid() {
    let src = r#"---- MODULE ConstDomI64Min ----
EXTENDS Integers, Sequences, FiniteSets, TLC, Bags, FiniteSetsExt, Functions, SequencesExt, Folds
CONSTANTS m1, m2, m3
VARIABLES v2, v3
vars == <<v2, v3>>
Pool == <<"ababc", "ab", "a", "x", "b", "abb", "ba", "c", "", "abc", "abbab">>
Fields == [a |-> 0, b |-> 0, c |-> 0]
RECURSIVE RCard(_)
RCard(S) == IF S = {} THEN 0 ELSE 1 + RCard(S \ {CHOOSE e \in S : TRUE})
RECURSIVE RLen(_)
RLen(s) == IF s = <<>> THEN 0 ELSE 1 + RLen(Tail(s))
OkV2(x) == (Cardinality(DOMAIN x) <= 3 /\ \A y0 \in DOMAIN x : y0 \in -1..1 /\ (Cardinality(x[y0]) <= 2 /\ \A y1 \in x[y0] : y1 \in -1..1))
OkV3(x) == x \in {m1, m2, m3}
TypeOK == OkV2(v2) /\ OkV3(v3)
Init ==
    /\ v2 = (0 :> {})
    /\ v3 = m1
A2 ==
    /\ (IsStrictPrefix(<<v3, v3>>, <<>>))
    /\ UNCHANGED <<v2, v3>>
Next ==
    \/ A2
Spec == Init /\ [][Next]_vars
===="#;
    let cfg = "CONSTANTS m1 = m1 m2 = m2 m3 = m3\nSPECIFICATION Spec\nINVARIANT TypeOK\nCHECK_DEADLOCK FALSE\n";
    let base = spec::load(src, cfg);
    let layout = Arc::new(Layout::new(support::observe_shapes(&base)));
    // Prove the reproducer genuinely emits unbounded `Shape::Int { lo: i64::MIN, .. }`
    // decoded with `INT64_MIN` in generated C (and never raw `9223372036854775808LL`).
    let mut lw = tlx_compile::lower::Lowerer::with_typing(&base.ip, tlx_compile::types::Typing::new(layout.clone()));
    let init = lw.lower_init(base.init_expr()).ok();
    let actions: Vec<_> = base.actions().iter().map(|a| lw.lower_action(a).ok()).collect();
    let invs: Vec<_> = base.invariant_exprs().iter().zip(base.invariant_names()).map(|(e, n)| lw.lower_pred(n, e)).collect();
    let verified = tlx_compile::verify::Program::new(&lw.typing, init.as_ref(), &actions, &invs, &[]).expect("verified IR");
    let mixed = tlx_compile::native_plan::Mixed { oracle: &lw, force: 0, loops: true };
    let plan = tlx_compile::native_plan::build_plan(&verified, None, Some(&mixed));
    assert!(plan.native.invariants[0], "reproducer TypeOK must compile natively in mixed mode");
    let c_src =
        tlx_compile::cgen::CGen::new(&verified).library(&plan, base.action_names(), base.invariant_names()).expect("C codegen succeeds");
    assert!(c_src.contains("+ (uint64_t)INT64_MIN"), "reproducer must exercise unbounded i64::MIN C decode:\n{c_src}");
    assert!(!c_src.contains("9223372036854775808LL"), "raw unsigned-promoted i64::MIN literal emitted:\n{c_src}");

    let distinct = run_all_backends(src, cfg, layout, "const_domain_i64_min_reproducer");
    assert_eq!(distinct, 1);
}

/// Syntactic-perturbation and boundary-invariance suite covering unbounded
/// `Shape::Int { lo: i64::MIN, hi: i64::MAX }` inside `DOMAIN f`, set filters,
/// tuples/records, `0..n-1` vs `-1..1` vs negative bounds (`-5..-1`), multi-binder
/// quantifiers (`\A x, y, z`), reversed inequalities, helper parameters, and
/// `IntRange` up to `i32::MAX`.
#[test]
fn unbounded_int_syntactic_perturbations_all_backends_paranoid() {
    let cases: &[(&str, &str)] = &[
        (
            "ReversedBoundsAndFilter",
            r#"EXTENDS Integers, FiniteSets, TLC
VARIABLE f
Init == f = (0 :> {-1, 0}) @@ (-1 :> {1})
Next == UNCHANGED f
Check(m, lo, hi) ==
    /\ \A y0 \in DOMAIN m : (hi >= y0 /\ lo <= y0) /\ \A y1 \in m[y0] : (1 >= y1 /\ -1 <= y1)
    /\ Cardinality({y \in DOMAIN m : -1 <= y /\ y <= 1}) = Cardinality(DOMAIN m)
Inv == Check(f, -1, 1)
"#,
        ),
        (
            "MultiBinderAndNegRange",
            r#"EXTENDS Integers, FiniteSets, TLC
VARIABLE f
Init == f = (-3 :> {}) @@ (-2 :> {-5}) @@ (-1 :> {-4, -1})
Next == UNCHANGED f
Inv ==
    /\ \A x, y, z \in DOMAIN f :
         /\ x \in -5..-1 /\ y \in -5..-1 /\ z \in -5..-1
         /\ (x <= y \/ y < x)
    /\ \A k \in DOMAIN f : \A v \in f[k] : v \in -5..-1
"#,
        ),
        (
            "ZeroToNMinusOneAndTuplesRecords",
            r#"EXTENDS Integers, FiniteSets, TLC
VARIABLES f, r, t
Init ==
    /\ f = (0 :> {}) @@ (1 :> {0}) @@ (2 :> {0, 1})
    /\ r = [a |-> 0, b |-> -1]
    /\ t = <<0, -1, 1>>
Next == UNCHANGED <<f, r, t>>
CheckTuple(p, n) ==
    /\ \A i \in 0..(n - 1) : i \in DOMAIN f /\ (0 <= i /\ i <= n - 1)
    /\ p[1] >= -1 /\ p[2] = -1 /\ p[3] <= 1
    /\ r.a >= -1 /\ r.b <= 0
Inv == CheckTuple(t, 3)
"#,
        ),
        (
            "IntRangeNearI32Max",
            r#"EXTENDS Integers
VARIABLE x
Init == x = 2147483646
Next == x < 2147483647 /\ x' = x + 1
Inv == \E y \in 2147483646..2147483647 : y = x /\ \A z \in 2147483646..2147483647 : z >= 2147483646
"#,
        ),
    ];

    for &(name, body) in cases {
        let src = format!("---- MODULE {name} ----\n{body}====\n");
        let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";
        let base = spec::load(&src, cfg);
        // Exercise both inferred shapes (which include unbounded `Shape::Int` for `ConstElems`)
        // and recursively widened unbounded `Shape::Int { lo: i64::MIN, hi: i64::MAX }` shapes.
        let inferred = support::observe_shapes(&base);
        let widened: Vec<Shape> = inferred.iter().map(widen_ints).collect();
        run_all_backends(&src, cfg, Arc::new(Layout::new(inferred)), name);
        run_all_backends(&src, cfg, Arc::new(Layout::new(widened)), &format!("{name}_widened"));
    }
}

fn widen_ints(s: &Shape) -> Shape {
    match s {
        Shape::Int { .. } => Shape::Int { lo: i64::MIN, hi: i64::MAX },
        Shape::Tuple(es) => Shape::Tuple(es.iter().map(widen_ints).collect()),
        Shape::Record(fs) => Shape::Record(fs.iter().map(|(k, v)| (*k, widen_ints(v))).collect()),
        Shape::Set { elem, max_card, witness } => Shape::Set { elem: Box::new(widen_ints(elem)), max_card: *max_card, witness: *witness },
        Shape::Map { key, range, max_card, witness } => {
            Shape::Map { key: Box::new(widen_ints(key)), range: Box::new(widen_ints(range)), max_card: *max_card, witness: *witness }
        }
        Shape::Fcn { dom, range, witness, key_variants } => {
            Shape::Fcn { dom: dom.clone(), range: Box::new(widen_ints(range)), witness: *witness, key_variants: key_variants.clone() }
        }
        other => other.clone(),
    }
}
