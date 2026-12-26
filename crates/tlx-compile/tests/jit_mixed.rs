//! Mixed mode in the Cranelift JIT (docs/design.md §6.6): the JIT
//! library calls the host regions of the C library where the C code calls
//! them, so that the two libraries share one region table and are
//! interchangeable (`TLX_JIT=tier` swaps them during a search).
//!
//! - `jit_calls_the_regions_of_the_c_code`: on specs with boxed parts
//!   (loops over boxed sets through `host->elems`, regions in `ENABLED`,
//!   handles released per loop iteration), also with forced regions, the JIT
//!   has the C library's native functions and mixed flags, reports its
//!   region table, and every action, invariant and action property gives
//!   the same results as the C library on all reachable states and steps;
//! - `*_search_matches_the_interpreter`: whole searches of `EncModel`s on
//!   the JIT library alone under `TLX_PARANOID`, and on the default tiers
//!   with the C library replacing the JIT library during the search.

use std::sync::Arc;

use tlx_compile::cgen::CGen;
use tlx_compile::enc::mixed::{FastRegions, HostRegions};
use tlx_compile::enc::EncModel;
use tlx_compile::lower::Lowerer;
use tlx_compile::native_plan::{build_plan, Mixed, NativeSet};
use tlx_compile::settings::Settings;
use tlx_compile::types::Typing;
use tlx_native::build::{build, BuildOptions};
use tlx_native::mixed::MixedCx;
use tlx_native::native::{Mixed as MixedCall, NativeLib};
use tlx_runtime::{explore, Model, Options, Outcome};
use tlx_testkit::diff::Harness;
use tlx_testkit::module;

const CFG: &str = "INIT Init\nNEXT Next\nINVARIANT Inv Live\nPROPERTY Mono\n";

/// `SUBSET` loops over boxed sets, `Cardinality` of boxed sets, functions
/// of boxed domains, `ENABLED` of an action with boxed parts.
const SETS: &str = r#"EXTENDS Naturals, FiniteSets
VARIABLES x, s, f
Init == x = 0 /\ s = {} /\ f = [i \in 1..2 |-> {}]
Grow == x < 3 /\ x' = x + 1 /\ s' = s \cup {x} /\ UNCHANGED f
Pick == \E t \in SUBSET s : Cardinality(t) = 2 /\ s' = t /\ UNCHANGED <<x, f>>
Fold == \E g \in [s -> s] : s' = {g[i] : i \in s} /\ UNCHANGED <<x, f>>
Put == \E i \in 1..2 : f' = [f EXCEPT ![i] = SUBSET s] /\ UNCHANGED <<x, s>>
Inv == Cardinality({t \in SUBSET s : x \in t}) < 10
Live == x < 3 \/ ENABLED Fold \/ Cardinality(s) < 2
Mono == [][Cardinality(s') <= Cardinality(s) + 1]_<<x, s, f>>
Next == Grow \/ Pick \/ Put \/ Fold"#;

/// Boxed values bound by LETs and used in loop bodies, records, sequences,
/// CHOOSE, IF on boxed values, filters with boxed predicates.
const LOOPS: &str = r#"EXTENDS Naturals, FiniteSets, Sequences
VARIABLES n, r, q
Init == n = 0 /\ r = [a |-> {}, b |-> 0] /\ q = <<>>
Step == n < 3 /\ Len(q) < 3 /\ n' = n + 1 /\ r' = [r EXCEPT !.a = @ \cup {n}] /\ q' = Append(q, n)
Shuffle == \E g \in [r.a -> r.a] :
             LET u == {g[i] : i \in r.a} \cup {n}
                 v == IF Cardinality(u) > 2 THEN u \ {n} ELSE u
             IN /\ Cardinality(v) > 1
                /\ r' = [r EXCEPT !.b = Cardinality(v)]
                /\ UNCHANGED <<n, q>>
Pop == q # <<>> /\ q' = Tail(q) /\ UNCHANGED r
       /\ n' = IF r.a = {} THEN 0 ELSE CHOOSE z \in r.a : \A w \in r.a : z <= w
Next == Step \/ Shuffle \/ Pop
Inv == \A t \in SUBSET r.a : Cardinality(t) <= 4 /\ LET c == {Len(q)} \cup t IN c # {}
Live == ENABLED Shuffle \/ Cardinality(r.a) < 3 \/ r.b > 0
Mono == [][Len(q') <= Len(q) + 1 /\ (\A z \in r'.a : z \in r.a \/ z = n) /\ Cardinality({y \in r'.a : y > n}) < 3]_<<n, r, q>>"#;

fn key(n: &NativeSet) -> String {
    format!(
        "{:?}",
        (
            n.init,
            &n.actions,
            &n.invariants,
            &n.action_properties,
            n.mixed,
            n.mixed_init,
            &n.mixed_actions,
            &n.mixed_invariants,
            &n.mixed_action_properties
        )
    )
}

struct MixedEnv<'a> {
    actions: &'a [Option<tlx_compile::ir::ActionFn>],
    aprops: usize,
    plan: &'a tlx_compile::native_plan::NativePlan,
    host: &'a HostRegions<'a>,
    c: &'a NativeLib,
    jit: &'a NativeLib,
}

/// Lower `h`, build its mixed-mode `NativePlan`, emit & load both C and JIT
/// libraries against the shared host region table, verify native-set and
/// region-table parity, and pass the live environment to `f`.
fn with_mixed_libraries(label: &str, h: &Harness, force: u32, f: impl FnOnce(MixedEnv<'_>)) {
    let ip = h.base.ip.clone();
    let mut lw = Lowerer::with_typing(&ip, Typing::new(h.layout.clone()));
    let init = lw.lower_init(h.base.init_expr()).ok();
    let actions: Vec<_> = h.base.actions().iter().map(|a| lw.lower_action(a).ok()).collect();
    let invariants: Vec<_> = h.base.invariant_exprs().iter().zip(h.base.invariant_names()).map(|(e, n)| lw.lower_pred(n, e)).collect();
    let aprops: Vec<_> =
        h.base.action_property_exprs().iter().zip(h.base.action_property_names()).map(|(e, n)| lw.lower_trans_pred(n, e)).collect();
    let typing = &lw.typing;
    let (names, inv_names) = (h.base.action_names(), h.base.invariant_names());
    let verified = tlx_compile::verify::Program::new(typing, init.as_ref(), &actions, &invariants, &aprops).expect("valid IR");
    let mixed_cfg = Mixed { oracle: &lw, force, loops: true };
    let plan = build_plan(&verified, None, Some(&mixed_cfg));
    assert!(plan.native.mixed > 0 && !plan.regions.is_empty(), "{label}: no regions");
    let c_src = CGen::new(&verified).library(&plan, names, inv_names).expect("C library matches plan");
    let j = tlx_compile::jit::library_with_plan(&verified, &plan, None, names, inv_names).expect("JIT library");
    assert_eq!(key(&j.native), key(&plan.native), "{label} force {force}: native functions");
    assert_eq!(
        (j.lib.n_regions() as usize, j.lib.regions_hash()),
        (plan.regions.len(), plan.regions.hash()),
        "{label}: region table of the JIT library"
    );

    let scratch = tlx_testkit::TempDir::new("tlx-jit-mixed");
    let dir = scratch.child_path("cache");
    let prog = tlx_compile::exec::fast::Program::new(typing);
    let slots = FastRegions::slots(&plan.regions);
    let host =
        HostRegions { ip: &h.base.ip, typing, table: &plan.regions, memo: 0, fast: Some(FastRegions { prog: &prog, progs: &slots }) };
    let path = build(&c_src, &BuildOptions { cache_dir: dir, ..Default::default() }).expect("generated C builds");
    // SAFETY: CGen emitted this library from verified IR with plan.regions;
    // host uses those signatures. The test compiler/cache are trusted.
    let c = unsafe { NativeLib::load_with(&path, Some(&host), None) }.expect("load against the region table");
    f(MixedEnv { actions: &actions, aprops: aprops.len(), plan: &plan, host: &host, c: &c, jit: &j.lib });
}

/// The C and JIT libraries of `src` in mixed mode (with `force`) give the
/// same results on all reachable states and steps.
fn check(name: &str, body: &str, force: u32) {
    let src = module(name, body);
    let h = Harness::new(&src, CFG);
    let (names, inv_names) = (h.base.action_names(), h.base.invariant_names());
    with_mixed_libraries(name, &h, force, |env| {
        let (states, steps) = h.reachable(2000);
        let enc: Vec<Box<[u64]>> = states.iter().map(|v| h.encode(v).expect("state fits the layout")).collect();
        let mut cx = MixedCx::new();
        {
            let mut both = |f: &dyn Fn(&NativeLib, MixedCall<'_>) -> String| {
                let a = f(env.c, MixedCall { cx: &mut cx, regions: env.host, level: 1 });
                let b = f(env.jit, MixedCall { cx: &mut cx, regions: env.host, level: 1 });
                (a, b)
            };
            let succ = |res: tlx_native::native::FlatResult, words: usize, flat: Vec<u64>| {
                let mut out: Vec<Vec<u64>> =
                    if words == 0 { vec![Vec::new(); res.states] } else { flat.chunks_exact(words).map(|w| w.to_vec()).collect() };
                out.sort();
                format!("{} {out:?}", res.rc)
            };
            let (a, b) = both(&|l, m| {
                let mut out = Vec::new();
                succ(l.init_mixed_flat(m, &mut out), l.words(), out)
            });
            assert_eq!(a, b, "{name} force {force}: Init");
            for (k, s) in enc.iter().enumerate() {
                for i in 0..names.len() as u32 {
                    let (a, b) = both(&|l, m| {
                        let mut out = Vec::new();
                        succ(l.next_mixed_flat(m, s, i, &mut out), l.words(), out)
                    });
                    assert_eq!(a, b, "{name} force {force}: action {} on {:?}", names[i as usize], states[k]);
                }
                for i in 0..inv_names.len() as u32 {
                    let (a, b) = both(&|l, m| l.invariant_mixed(m, s, i).to_string());
                    assert_eq!(a, b, "{name} force {force}: invariant {} on {:?}", inv_names[i as usize], states[k]);
                }
            }
            for &(x, y) in &steps {
                for i in 0..env.aprops as u32 {
                    let (a, b) = both(&|l, m| l.action_property_mixed(m, &enc[x], &enc[y], i).to_string());
                    assert_eq!(a, b, "{name} force {force}: action property {i} on {:?} -> {:?}", states[x], states[y]);
                }
            }
        }
        assert_eq!(cx.live_values(), 0, "handles freed after the calls");
        assert!(cx.evals > 0);
    });
}

#[test]
fn jit_calls_the_regions_of_the_c_code() {
    for force in [0, 1, 3] {
        check("JitMixedSets", SETS, force);
        check("JitMixedLoops", LOOPS, force);
    }
}

/// Search `body` with an `EncModel` with the given settings and compare
/// the result with the interpreter's. Returns the model's notes.
fn search(name: &str, body: &str, env: &[(&str, &str)]) -> Vec<String> {
    let src = module(name, body);
    let h = Harness::new(&src, CFG);
    let opts = Options::default();
    let want = explore(&h.base, &opts);
    let settings = Settings::from_lookup(|n| env.iter().find(|(k, _)| *k == n).map(|(_, v)| v.to_string())).expect("settings");
    let base = Arc::new(tlx_testkit::spec::load(&src, CFG));
    let m = EncModel::new(base, h.layout.clone(), Vec::new(), &settings);
    let got = explore(&m, &opts);
    let key = |s: &tlx_runtime::Stats| (s.distinct, s.generated, s.depth);
    assert_eq!(key(&got.stats), key(&want.stats), "{name} {env:?}: counts");
    assert_eq!(format!("{:?}", got.outcome), format!("{:?}", want.outcome), "{name} {env:?}: outcome");
    assert!(matches!(want.outcome, Outcome::Ok), "{name}: {:?}", want.outcome);
    assert!(!m.notes.iter().any(|n| n.contains("JIT disabled")), "{name} {env:?}: {:?}", m.notes);
    m.notes.clone()
}

#[test]
fn jit_search_matches_the_interpreter() {
    for (name, body) in [("JitMixedSets", SETS), ("JitMixedLoops", LOOPS)] {
        for force in ["0", "2"] {
            let notes = search(name, body, &[("TLX_JIT", "1"), ("TLX_PARANOID", "1"), ("TLX_MIXED_FORCE", force)]);
            assert!(notes.iter().any(|n| n.contains("mixed: ")), "{name}: no mixed function: {notes:?}");
        }
    }
}

/// The default tiers, with the C library built at once (it replaces the
/// JIT library during the search).
#[test]
fn tiered_search_matches_the_interpreter() {
    for (name, body) in [("JitMixedSets", SETS), ("JitMixedLoops", LOOPS)] {
        search(name, body, &[("TLX_CC_DELAY_MS", "0"), ("TLX_MIXED_ADAPT", "0")]);
    }
}

/// Fused `tlx_next_all` tau-prioritization (`TLX_OK_EMITTED` / `OK_EMITTED`)
/// agrees between C and JIT built from the exact same `NativePlan`.
#[test]
fn fused_next_all_ok_emitted_parity_between_c_and_jit() {
    const PRIO: &str = r#"EXTENDS Naturals
VARIABLES x, y
Init == x = 0 /\ y = 0
Tau == x < 1 /\ x' = x + 1 /\ y' = y
Step == y < 2 /\ x' = x /\ y' = y + 1
Next == Tau \/ Step
Inv == x <= 1 /\ y <= 2
"#;
    const PRIO_CFG: &str = "INIT Init\nNEXT Next\nINVARIANT Inv\n";
    let src = module("OkEmittedParity", PRIO);
    let h = Harness::new(&src, PRIO_CFG);
    let verified =
        tlx_compile::verify::Program::new(&h.typing, h.init.as_ref(), &h.actions, &h.invariants, &h.aprops).expect("valid lowered IR");
    let names = h.base.action_names();
    let inv_names = h.base.invariant_names();
    let plan = build_plan(&verified, None, None);
    assert_eq!(plan.native.actions, vec![true, true]);

    let c_src = CGen::new(&verified).library(&plan, names, inv_names).expect("C library");
    assert!(c_src.contains("TLX_OK_EMITTED"), "generated C must reference shared TLX_OK_EMITTED ABI constant");
    assert!(!c_src.contains("ACT_OK_EMITTED"), "generated C must not define local ACT_OK_EMITTED");

    let j = tlx_compile::jit::library_with_plan(&verified, &plan, None, names, inv_names).expect("JIT library");
    assert_eq!(key(&j.native), key(&plan.native));

    let scratch = tlx_testkit::TempDir::new("tlx-ok-emitted");
    let dir = scratch.child_path("cache");
    let path = build(&c_src, &BuildOptions { cache_dir: dir, ..Default::default() }).expect("generated C builds");
    // SAFETY: CGen emitted this library from verified IR without regions/refops;
    // the test compiler and cache directory are trusted.
    let c = unsafe { NativeLib::load(&path) }.expect("load C library");

    // State (0, 0): action 0 (`Tau`) emits -> with prio_count=1, both C and JIT
    // short-circuit via `OK_EMITTED` and skip action 1 (`Step`).
    let s0 = h.encode(&[tlx_value::Value::Int(0), tlx_value::Value::Int(0)]).unwrap();
    // State (1, 0): action 0 (`Tau`) emits nothing -> both fall through to action 1 (`Step`).
    let s1 = h.encode(&[tlx_value::Value::Int(1), tlx_value::Value::Int(0)]).unwrap();

    for (label, state) in [("tau_emits", &s0), ("tau_disabled", &s1)] {
        for prio in [0u32, 1u32] {
            let (mut cs, mut cr) = (Vec::new(), Vec::new());
            let (mut js, mut jr) = (Vec::new(), Vec::new());
            let c_res = c.next_all_flat(state, prio, &mut cs, &mut cr);
            let j_res = j.lib.next_all_flat(state, prio, &mut js, &mut jr);
            assert_eq!(c_res, j_res, "{label} prio={prio}: NextAllResult");
            assert_eq!(cs, js, "{label} prio={prio}: emitted states");
            assert_eq!(cr, jr, "{label} prio={prio}: action runs");
            if label == "tau_emits" && prio == 1 {
                assert_eq!(cr, vec![(0, 1)], "tau action 0 must short-circuit via OK_EMITTED");
            }
            if label == "tau_disabled" && prio == 1 {
                assert_eq!(cr, vec![(1, 1)], "disabled tau action 0 must fall through to action 1");
            }
        }
    }
}

/// Mixed-mode `Stmt::Assign` where `value` itself has a planned host region at
/// `site(value, false)` (after `Planner::plan_into` rollback) and `<= 4`-word
/// identity `ExceptAt` (both word-aligned and bit-packed) under `TLX_MIXED_FORCE`
/// must stay in strict lockstep between `NativePlan`, `CGen`, and `JIT`.
#[test]
fn mixed_stmt_assign_value_region_and_small_identity_except_at_jit_cgen_parity() {
    use tlx_compile::ir::{ExprKind, Stmt};
    use tlx_compile::native_plan::site;
    use tlx_layout::Shape;

    // 1. Spec with <= 4-word (word-aligned & packed-bitfield) identity ExceptAt
    //    inside actions, invariants, and action properties, plus mixed-mode
    //    `Stmt::Assign` values whose RHS triggers host-region fallback.
    const SPEC: &str = r#"EXTENDS Naturals, FiniteSets
VARIABLES r, p, s
Init == r = [a |-> 0, b |-> 1] /\ p = [flag |-> FALSE, k |-> 0] /\ s = {1}
IdStep ==
  /\ r.a < 2
  /\ r' = [r EXCEPT !.a = r.a + 1, !.b = r.b]
  /\ p' = [p EXCEPT !.flag = p.flag, !.k = (p.k + 1) % 3]
  /\ s' = s \cup {Cardinality({g \in [s -> s] : g[1] = 1})}
IdOnly ==
  /\ r' = [r EXCEPT !.a = r.a]
  /\ p' = [p EXCEPT !.flag = p.flag]
  /\ UNCHANGED s
BoxedFieldAssign ==
  /\ r' = [r EXCEPT !.b = Cardinality({g \in [s -> s] : g[1] = 1})]
  /\ UNCHANGED <<p, s>>
Next == IdStep \/ IdOnly \/ BoxedFieldAssign
Inv == [r EXCEPT !.a = r.a] = r /\ [p EXCEPT !.flag = p.flag] = p
Live == [r EXCEPT !.b = r.b].a <= 2 /\ Cardinality({g \in [s -> s] : g[1] = 1}) <= 8
Mono == [][[r' EXCEPT !.a = r'.a] = r' /\ [p' EXCEPT !.k = p'.k] = p']_<<r, p, s>>
"#;
    for force in [0, 1, 2, 3, 5] {
        check("JitMixedIdentityExceptAt", SPEC, force);
    }
    for force in ["0", "1", "3"] {
        search("JitMixedIdentityExceptAt", SPEC, &[("TLX_JIT", "1"), ("TLX_PARANOID", "1"), ("TLX_MIXED_FORCE", force)]);
    }

    // 2. Real TLA+ `Stmt::Assign` where `Planner::plan_into` fails its stack
    //    budget inside a non-Copy `inplace::plan` (`Plan::LetHere` / `Plan::At`),
    //    rolls back, and records a planned host region directly at
    //    `site(value, false)` (plus a `Plan::Copy` assign value with a region at
    //    `site(value, false)`). Both `CGen` and `JIT` must consume the exact same
    //    planned regions without `RegionCursor::finish` mismatch and agree on
    //    all emitted states.
    const ROLLBACK_SPEC: &str = r#"EXTENDS Naturals, Sequences, FiniteSets
VARIABLES r, s
W(n) == <<n, 0>>
Init == r = [f1 |-> <<W(1)>>, f2 |-> <<W(1)>>, f3 |-> <<W(1)>>, f4 |-> <<W(1)>>, f5 |-> <<W(1)>>] /\ s = {1}
\* 5 fields x 600 words = 3000 words (24,000 B for s1; 41,536 B remaining of 64 KiB).
\* Chaining 10 `Append`s on 600-word fields inside `plan_into` exceeds 64 KiB,
\* so `Planner::plan_into` rolls back and records a single host region at
\* `site(value, false)` (24,000 B <= 41,536 B).
RollbackAssign ==
  /\ r' = [r EXCEPT
            !.f1 = Append(@, W(1)), !.f2 = Append(@, W(1)), !.f3 = Append(@, W(1)), !.f4 = Append(@, W(1)), !.f5 = Append(@, W(1)),
            !.f1 = Append(@, W(2)), !.f2 = Append(@, W(2)), !.f3 = Append(@, W(2)), !.f4 = Append(@, W(2)), !.f5 = Append(@, W(2))]
  /\ UNCHANGED s
BoxedAssign ==
  /\ s' = {g[1] : g \in [s -> s]}
  /\ UNCHANGED r
Next == RollbackAssign \/ BoxedAssign
Inv == Len(r.f1) >= 1
Live == 1 \in s
Mono == [][Len(r'.f1) >= Len(r.f1)]_<<r, s>>
"#;
    let src = module("JitMixedAssignRollback", ROLLBACK_SPEC);
    let int32 = Shape::Int { lo: i32::MIN as i64, hi: i32::MAX as i64 };
    let word_elem = Shape::Tuple(Arc::from(vec![int32.clone(), int32]));
    let seq600 = Shape::Seq { elem: Box::new(word_elem), max_len: 599 };
    assert_eq!(tlx_layout::layout::words(&seq600), 600);
    let mut rec3000_fields = vec![
        (tlx_value::Sym::new("f1"), seq600.clone()),
        (tlx_value::Sym::new("f2"), seq600.clone()),
        (tlx_value::Sym::new("f3"), seq600.clone()),
        (tlx_value::Sym::new("f4"), seq600.clone()),
        (tlx_value::Sym::new("f5"), seq600),
    ];
    rec3000_fields.sort_by_key(|f| f.0);
    let rec3000 = Shape::Record(Arc::from(rec3000_fields));
    assert_eq!(tlx_layout::layout::words(&rec3000), 3000);
    let set_shape = Shape::Set { elem: Box::new(Shape::Int { lo: 1, hi: 3 }), max_card: 3, witness: tlx_layout::SetWitness::Enumerated };
    let h = Harness::with_shapes(&src, CFG, vec![rec3000, set_shape]);
    with_mixed_libraries("JitMixedAssignRollback", &h, 0, |env| {
        assert_eq!(env.plan.native.actions, vec![true, true], "both rollback actions must plan native");
        assert_eq!(env.plan.native.mixed_actions, vec![true, true], "both rollback actions must be mixed");

        // Verify action 0's `Stmt::Assign` RHS is a chained EXCEPT (`ExprKind::Let`
        // -> non-Copy `Plan::LetHere`) whose `Planner::plan_into` rolled back and
        // recorded a planned host region directly at `site(value, false)`.
        let a0_assign_val = match &env.actions[0].as_ref().unwrap().body {
            Stmt::Assign { value, .. } => value,
            other => panic!("expected Assign in action 0, got {other:?}"),
        };
        assert!(
            matches!(&*a0_assign_val.kind, ExprKind::Let { .. } | ExprKind::ExceptAt { .. }),
            "action 0 assign value must be a non-Copy update expression, got {:?}",
            a0_assign_val.kind
        );
        assert!(
            env.plan.sites.contains(&site(a0_assign_val, false)),
            "action 0 assign value must have a planned host region at site(value, false)"
        );

        let a1_assign_val = match &env.actions[1].as_ref().unwrap().body {
            Stmt::Assign { value, .. } => value,
            other => panic!("expected Assign in action 1, got {other:?}"),
        };
        assert!(
            env.plan
                .sites
                .iter()
                .any(|&s| s == site(a1_assign_val, false)
                    || matches!(&*a1_assign_val.kind, ExprKind::Convert(inner) if s == site(inner, true))),
            "action 1 assign value must have a planned host region"
        );

        let w1 = tlx_value::Value::Tuple(Arc::from(vec![tlx_value::Value::Int(1), tlx_value::Value::Int(0)]));
        let seq1 = tlx_value::Value::Tuple(Arc::from(vec![w1]));
        let init_vals = vec![
            tlx_value::Value::record(vec![
                (tlx_value::Sym::new("f1"), seq1.clone()),
                (tlx_value::Sym::new("f2"), seq1.clone()),
                (tlx_value::Sym::new("f3"), seq1.clone()),
                (tlx_value::Sym::new("f4"), seq1.clone()),
                (tlx_value::Sym::new("f5"), seq1),
            ]),
            tlx_value::Value::set_from(vec![tlx_value::Value::Int(1)]).unwrap(),
        ];
        let s0 = h.encode(&init_vals).expect("encode init");
        let mut cx = MixedCx::new();
        for act in 0..2u32 {
            let (mut co, mut jo) = (Vec::new(), Vec::new());
            let cr = env.c.next_mixed_flat(MixedCall { cx: &mut cx, regions: env.host, level: 1 }, &s0, act, &mut co);
            let jr = env.jit.next_mixed_flat(MixedCall { cx: &mut cx, regions: env.host, level: 1 }, &s0, act, &mut jo);
            assert_eq!((cr.rc, cr.states, &co), (jr.rc, jr.states, &jo), "C vs JIT rollback action {act}");
            assert_eq!(cr.rc, tlx_native::native::OK);
            assert_eq!(cr.states, 1);
        }
        assert_eq!(cx.live_values(), 0);
    });
}

/// Prove `ExceptAt` evaluates `base` strictly BEFORE `value` in both `CGen`
/// and `JIT` for both `<= 4`-word (word-aligned and packed bitfield) and
/// `> MAX_SSA_WORDS` (`18`-word) records: when `base` fails, a planned host
/// region in `value` must NOT be called (`cx.evals == 0`).
#[test]
fn except_at_base_before_value_skips_value_region_on_base_error() {
    use tlx_layout::Shape;

    const SPEC: &str = r#"EXTENDS Integers, FiniteSets
VARIABLES mode, s, small, packed, wide
W(n) == <<n, 0>>
Init ==
  /\ mode = 0
  /\ s = {1, 2}
  /\ small = [a |-> W(1), b |-> W(2)]
  /\ packed = [flag |-> FALSE, tag |-> 0]
  /\ wide = [
       w01 |-> W(1), w02 |-> W(2), w03 |-> W(3), w04 |-> W(4), w05 |-> W(5), w06 |-> W(6),
       w07 |-> W(7), w08 |-> W(8), w09 |-> W(9), w10 |-> W(10), w11 |-> W(11), w12 |-> W(12),
       w13 |-> W(13), w14 |-> W(14), w15 |-> W(15), w16 |-> W(16), w17 |-> W(17), w18 |-> W(18)
     ]

\* `base` fails when `mode = 0` (`1 \div mode`), succeeds when `mode = 1` or `2`.
\* `value` is a host region (boxed `[s -> s]` comprehension) that succeeds when
\* `mode = 1` and fails inside the host region when `mode = 2`.
BoxedVal == Cardinality({g \in [s -> s] : g[1] = 1 \div (2 - mode)})

SmallOrder ==
  /\ small' = LET t == [small EXCEPT !.a = W(5)]
              IN [[(IF (1 \div mode) >= 0 THEN t ELSE t) EXCEPT !.b = W(9)] EXCEPT !.a = W(BoxedVal + t.b[1])]
  /\ UNCHANGED <<mode, s, packed, wide>>

PackedOrder ==
  /\ packed' = LET t == [packed EXCEPT !.flag = TRUE]
               IN [[(IF (1 \div mode) >= 0 THEN t ELSE t) EXCEPT !.tag = 2] EXCEPT !.flag = (BoxedVal = t.tag)]
  /\ UNCHANGED <<mode, s, small, wide>>

WideOrder ==
  /\ wide' = LET t == [wide EXCEPT !.w01 = W(40)]
             IN [[(IF (1 \div mode) >= 0 THEN t ELSE t) EXCEPT !.w02 = W(50)] EXCEPT !.w03 = W(BoxedVal + t.w02[1])]
  /\ UNCHANGED <<mode, s, small, packed>>

Next == SmallOrder \/ PackedOrder \/ WideOrder
Inv == mode >= 0
Live == mode <= 2
Mono == [][mode' = mode]_<<mode, s, small, packed, wide>>
"#;
    let src = module("ExceptAtBaseBeforeValueMixed", SPEC);
    let int32 = Shape::Int { lo: i32::MIN as i64, hi: i32::MAX as i64 };
    let word_field = Shape::Tuple(Arc::from(vec![int32.clone(), int32]));
    assert_eq!(tlx_layout::layout::words(&word_field), 1);
    let rec_from = |mut fs: Vec<(tlx_value::Sym, Shape)>| {
        fs.sort_by_key(|f| f.0);
        Shape::Record(Arc::from(fs))
    };
    let rec = |names: &[&str], field_shape: Shape| rec_from(names.iter().map(|n| (tlx_value::Sym::new(n), field_shape.clone())).collect());
    let set_shape = Shape::Set { elem: Box::new(Shape::Int { lo: 1, hi: 2 }), max_card: 2, witness: tlx_layout::SetWitness::Enumerated };
    let small_shape = rec(&["a", "b"], word_field.clone());
    let packed_shape =
        rec_from(vec![(tlx_value::Sym::new("flag"), Shape::Bool), (tlx_value::Sym::new("tag"), Shape::Int { lo: 0, hi: 3 })]);
    let wide_shape = rec(
        &["w01", "w02", "w03", "w04", "w05", "w06", "w07", "w08", "w09", "w10", "w11", "w12", "w13", "w14", "w15", "w16", "w17", "w18"],
        word_field,
    );
    assert!(tlx_layout::layout::words(&small_shape) <= 4);
    assert_eq!(tlx_layout::layout::words(&packed_shape), 1);
    assert!(tlx_layout::layout::words(&wide_shape) > 16);

    let shapes = vec![Shape::Int { lo: 0, hi: 2 }, set_shape, small_shape, packed_shape, wide_shape];
    let h = Harness::with_shapes(&src, CFG, shapes);
    with_mixed_libraries("ExceptAtBaseBeforeValueMixed", &h, 0, |env| {
        assert_eq!(env.plan.native.actions, vec![true, true, true]);
        assert_eq!(env.plan.native.mixed_actions, vec![true, true, true]);

        let w = |n: i64| tlx_value::Value::Tuple(Arc::from(vec![tlx_value::Value::Int(n), tlx_value::Value::Int(0)]));
        let mk_state = |mode: i64| {
            let wide_fields: Vec<(tlx_value::Sym, tlx_value::Value)> =
                (1..=18).map(|i| (tlx_value::Sym::new(&format!("w{i:02}")), w(i))).collect();
            h.encode(&[
                tlx_value::Value::Int(mode),
                tlx_value::Value::set_from(vec![tlx_value::Value::Int(1), tlx_value::Value::Int(2)]).unwrap(),
                tlx_value::Value::record(vec![(tlx_value::Sym::new("a"), w(1)), (tlx_value::Sym::new("b"), w(2))]),
                tlx_value::Value::record(vec![
                    (tlx_value::Sym::new("flag"), tlx_value::Value::Bool(false)),
                    (tlx_value::Sym::new("tag"), tlx_value::Value::Int(0)),
                ]),
                tlx_value::Value::record(wide_fields),
            ])
            .expect("encode state")
        };

        for act in 0..3u32 {
            // mode = 0: base fails -> value host region MUST NOT run (`evals == 0`).
            let s_base_fail = mk_state(0);
            for (backend, lib) in [("C", env.c), ("JIT", env.jit)] {
                let mut cx = MixedCx::new();
                let mut out = Vec::new();
                let res = lib.next_mixed_flat(MixedCall { cx: &mut cx, regions: env.host, level: 1 }, &s_base_fail, act, &mut out);
                assert_eq!(res.rc, tlx_native::native::ERR, "{backend} act {act}: base error must return ERR");
                assert_eq!(cx.evals, 0, "{backend} act {act}: value region must not run when base fails");
                assert_eq!(cx.live_values(), 0);
            }

            // mode = 1: base succeeds, value region succeeds -> C and JIT match with identical > 0 evals.
            let s_ok = mk_state(1);
            let (mut cx_c, mut cx_j) = (MixedCx::new(), MixedCx::new());
            let (mut co, mut jo) = (Vec::new(), Vec::new());
            let cr = env.c.next_mixed_flat(MixedCall { cx: &mut cx_c, regions: env.host, level: 1 }, &s_ok, act, &mut co);
            let jr = env.jit.next_mixed_flat(MixedCall { cx: &mut cx_j, regions: env.host, level: 1 }, &s_ok, act, &mut jo);
            assert_eq!((cr.rc, cr.states, &co), (jr.rc, jr.states, &jo), "act {act}: C vs JIT ok state");
            assert_eq!(cr.rc, tlx_native::native::OK);
            assert!(cx_c.evals > 0 && cx_c.evals == cx_j.evals, "act {act}: value region must run identically in C and JIT");
            let ok_evals = cx_c.evals;

            // mode = 2: base succeeds, value region fails -> ERR with identical > 0 evals.
            let s_val_fail = mk_state(2);
            let (mut cx_c2, mut cx_j2) = (MixedCx::new(), MixedCx::new());
            let (mut co2, mut jo2) = (Vec::new(), Vec::new());
            let cr2 = env.c.next_mixed_flat(MixedCall { cx: &mut cx_c2, regions: env.host, level: 1 }, &s_val_fail, act, &mut co2);
            let jr2 = env.jit.next_mixed_flat(MixedCall { cx: &mut cx_j2, regions: env.host, level: 1 }, &s_val_fail, act, &mut jo2);
            assert_eq!(cr2.rc, tlx_native::native::ERR, "C act {act}: value error must return ERR");
            assert_eq!(jr2.rc, tlx_native::native::ERR, "JIT act {act}: value error must return ERR");
            assert!(
                cx_c2.evals > 0 && cx_c2.evals <= ok_evals && cx_c2.evals == cx_j2.evals,
                "act {act}: value region must run identically when base succeeds ({} vs {})",
                cx_c2.evals,
                cx_j2.evals
            );
            assert_eq!((cx_c2.live_values(), cx_j2.live_values()), (0, 0));
        }
    });
}
