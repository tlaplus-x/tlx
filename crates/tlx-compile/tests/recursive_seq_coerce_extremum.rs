//! End-to-end native-coverage, syntactic-perturbation, all-backend parity, and
//! negative soundness tests for:
//! 1. Active-slot bounded `Seq -> Seq` coercion (`min(m1, m2) <= 16`) with
//!    upfront length-overflow checks (`m1 > m2`) and transactional rollback.
//! 2. Recursive sequence-building operators (`\o` / `Append` / prepend) with
//!    `Shape::Seq` return-type inference (`into == None`) and `into: Some(sid)`
//!    fallback to natural inference + outer coercion.
//! 3. Integer extremum (`Max` / `Min`) uniqueness in `unique_choice` across
//!    `\A`, `~(\E ...)`, guarded forms, helper peeling, and thunk parameters.

use std::sync::Arc;

use tlx_compile::coverage::Coverage;
use tlx_compile::enc::{self, EncModel};
use tlx_layout::{Layout, Shape};
use tlx_runtime::{explore, Options, Outcome};
use tlx_testkit::diff::{expr_kinds, host_callbacks, Harness, HOST_OPERATION_CALLBACKS};
use tlx_testkit::{module, seed, spec};
use tlx_value::{Sym, Value};

use crate::support::{all_kinds, assert_all_tiers_agree, assert_explore_all_backends_and_paranoid, assert_native_and_agree, backends};

fn all_kinds_including_funcs(h: &Harness) -> std::collections::BTreeSet<&'static str> {
    let mut kinds = all_kinds(h);
    for f in &h.typing.funcs {
        expr_kinds(&f.body, &mut kinds);
    }
    kinds
}

fn assert_fully_typed_zero_host(h: &Harness, what: &str) {
    assert!(h.notes.is_empty(), "{what}: lowering notes: {:?}", h.notes);
    for (i, a) in h.actions.iter().enumerate() {
        if let Some(a) = a {
            let c = Coverage::of_stmt(&a.body);
            assert!(c.fully_typed(), "{what}: action {} has boxed/interpreted nodes: {c:?}", h.base.actions()[i].name);
        }
    }
    for p in &h.invariants {
        let mut c = Coverage::default();
        c.expr(&p.body);
        assert!(c.fully_typed(), "{what}: invariant {} has boxed/interpreted nodes: {c:?}", p.name);
    }
    assert_eq!(h.lib.as_ref().expect("native C library built").n_regions(), 0, "{what}: expected 0 host regions");
    assert!(h.not_native().is_empty(), "{what}: not native: {:?}", h.not_native());
    let callbacks = host_callbacks(&h.c_src);
    let delegated: Vec<&String> = callbacks.iter().filter(|c| HOST_OPERATION_CALLBACKS.contains(&c.as_str())).collect();
    assert!(delegated.is_empty(), "{what}: generated C delegates to host: {delegated:?}");
}

fn assert_default_and_tlc_all_backends(name: &str, tla: &str, cfg: &str, h: &Harness, seed_val: u64) {
    assert_fully_typed_zero_host(h, name);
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
// 1. BlockDag!Linearize-shaped recursive operator: direct `into` & `LET` bound
// ---------------------------------------------------------------------------

#[test]
fn blockdag_linearize_direct_and_let_bound_compile_100_percent_native() {
    // Vertex universe: `{<<>>} \cup (Node \X (1..6))` has cardinality 1 + 3*6 = 19 (> 16),
    // so `OrderSet(remaining \ {l})` produces `Seq(max 19) of Union([Tuple(0), Tuple(2)])`
    // and `Linearize(...) \o OrderSet(...) \o <<l>>` has static source capacity > 20 (> 16),
    // while `log[self]` has `Seq(max <= 6) of Tuple(2)`.
    let make_spec = |assign_stmt: &str| {
        format!(
            r#"EXTENDS Integers, Sequences, FiniteSets
CONSTANTS Node
VARIABLES dag, log

RECURSIVE OrderSet(_)
OrderSet(S) == IF S = {{}} THEN <<>>
               ELSE LET e == CHOOSE x \in S : TRUE
                    IN Append(OrderSet(S \ {{e}}), e)

Max(S) == CHOOSE x \in S : \A y \in S : y <= x

Vertices(d) == {{<<>>}} \cup d

LeaderOf(r) == IF r % 3 = 1 THEN "n1" ELSE IF r % 3 = 2 THEN "n2" ELSE "n3"

PrevLeaders(d, r) == {{v \in d : v # <<>> /\ v[2] < r /\ v[1] = LeaderOf(v[2])}}

RECURSIVE Linearize(_, _)
Linearize(d, l) ==
    IF Vertices(d) = {{<<>>}} \/ l = <<>> THEN <<>>
    ELSE LET prevs == PrevLeaders(d, l[2])
         IN IF prevs = {{}}
            THEN OrderSet((Vertices(d) \ {{<<>>}}) \ {{l}}) \o <<l>>
            ELSE LET prevR == Max({{v[2] : v \in prevs}})
                     prevL == <<LeaderOf(prevR), prevR>>
                     dagOfPrev == {{v \in d : v = <<>> \/ v[2] <= prevR}}
                     remaining == (Vertices(d) \ Vertices(dagOfPrev))
                 IN Linearize(dagOfPrev, prevL) \o OrderSet(remaining \ {{l}}) \o <<l>>

Init ==
    /\ dag = {{<<>>}}
    /\ log = [p \in Node |-> <<>>]

AddVertex ==
    /\ Cardinality(dag) < 4
    /\ \E n \in Node, r \in 1..6 :
         /\ <<n, r>> \notin dag
         /\ \A v \in dag \ {{<<>>}} : v[2] < r
         /\ LET d2 == dag \cup {{<<n, r>>}}
            IN /\ dag' = d2
               /\ IF n = LeaderOf(r)
                  THEN \E self \in {{n}} : {assign_stmt}
                  ELSE UNCHANGED log

Next == AddVertex

Inv ==
    \A p \in Node :
        /\ \A i \in 1..Len(log[p]) : log[p][i] \in dag /\ log[p][i] # <<>>
        /\ \A i \in 1..Len(log[p]) : \A j \in 1..Len(log[p]) : i # j => log[p][i] # log[p][j]
"#
        )
    };
    let cfg = "CONSTANTS Node = {\"n1\", \"n2\", \"n3\"}\nINIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";

    // (a) Direct destination `into`: `[log EXCEPT ![self] = Linearize(d2, <<n, r>>)]`
    let direct_tla = module("LinearizeDirect", &make_spec("log' = [log EXCEPT ![self] = Linearize(d2, <<n, r>>)]"));
    let h_direct = Harness::new(&direct_tla, cfg);
    let kinds_direct = all_kinds_including_funcs(&h_direct);
    assert!(kinds_direct.contains("Call"), "expected native Call for direct Linearize, got {kinds_direct:?}");
    assert!(kinds_direct.contains("Collect"), "expected native Collect for OrderSet inside Linearize, got {kinds_direct:?}");
    assert!(!kinds_direct.contains("Interp"), "unexpected Interp in direct Linearize: {kinds_direct:?}");
    assert!(!kinds_direct.contains("ValOp"), "unexpected ValOp in direct Linearize: {kinds_direct:?}");
    assert_default_and_tlc_all_backends("linearize_direct", &direct_tla, cfg, &h_direct, 0x4141);

    // (b) `LET`-bound (`into == None`): `LET s == Linearize(d2, <<n, r>>) IN log' = [log EXCEPT ![self] = s]`
    let let_tla = module("LinearizeLet", &make_spec("LET s == Linearize(d2, <<n, r>>) IN log' = [log EXCEPT ![self] = s]"));
    let h_let = Harness::new(&let_tla, cfg);
    let kinds_let = all_kinds_including_funcs(&h_let);
    assert!(kinds_let.contains("Call"), "expected native Call for LET-bound Linearize, got {kinds_let:?}");
    assert!(kinds_let.contains("Collect"), "expected native Collect for OrderSet inside Linearize, got {kinds_let:?}");
    assert!(!kinds_let.contains("Interp"), "unexpected Interp in LET-bound Linearize: {kinds_let:?}");
    assert!(!kinds_let.contains("ValOp"), "unexpected ValOp in LET-bound Linearize: {kinds_let:?}");
    assert_default_and_tlc_all_backends("linearize_let", &let_tla, cfg, &h_let, 0x4142);
}

// ---------------------------------------------------------------------------
// 2. Syntactic perturbations: Concat, Prepend, Append, direct vs LET, into fallback
// ---------------------------------------------------------------------------

#[test]
fn recursive_seq_builders_concat_append_prepend_and_into_fallback_compile_natively() {
    let src = r#"EXTENDS Integers, Sequences
VARIABLES n, outApp, outPre, outMid, outLetApp, outLetPre, pair, fnSeq

RECURSIVE BuildApp(_)
BuildApp(k) == IF k = 0 THEN <<>> ELSE Append(BuildApp(k - 1), k)

RECURSIVE BuildPre(_)
BuildPre(k) == IF k = 0 THEN <<>> ELSE <<k>> \o BuildPre(k - 1)

RECURSIVE BuildMid(_)
BuildMid(k) == IF k = 0 THEN <<>> ELSE BuildMid(k - 1) \o <<k * 10>> \o <<k>>

RecFn[k \in 0..5] == IF k = 0 THEN <<>> ELSE Append(RecFn[k - 1], k + 1)

Init ==
    /\ n = 0
    /\ outApp = <<>>
    /\ outPre = <<>>
    /\ outMid = <<>>
    /\ outLetApp = <<>>
    /\ outLetPre = <<>>
    /\ pair = <<1, 2>>
    /\ fnSeq = <<>>

Next ==
    /\ n < 5
    /\ LET m == n + 1
           la == BuildApp(m)
           lp == BuildPre(m)
       IN /\ n' = m
          /\ outApp' = BuildApp(m)
          /\ outPre' = BuildPre(m)
          /\ outMid' = IF m <= 3 THEN BuildMid(m) ELSE outMid
          /\ outLetApp' = la
          /\ outLetPre' = lp
          \* `pair` has fixed Tuple([Int, Int]) shape: `into` cannot serve as recursive
          \* fixed point, so `recursive_call` falls back to `into: None` + `coerce_enc`.
          /\ pair' = BuildApp(2)
          /\ fnSeq' = RecFn[m]

Inv ==
    /\ Len(outApp) = n
    /\ Len(outPre) = n
    /\ outApp = outLetApp
    /\ outPre = outLetPre
    /\ pair = <<1, 2>>
    /\ Len(fnSeq) = n
    /\ \A i \in 1..n : outApp[i] = i /\ outPre[i] = n + 1 - i /\ fnSeq[i] = i + 1
    /\ (n >= 3 => outMid = <<10, 1, 20, 2, 30, 3>>)
"#;
    let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";
    let tla = module("RecursiveSeqPerturbations", src);
    let h = Harness::new(&tla, cfg);
    let kinds = all_kinds(&h);
    assert!(kinds.contains("Call"), "expected compiled recursive Call, got {kinds:?}");
    assert!(!kinds.contains("Interp"), "unexpected Interp in recursive seq perturbations: {kinds:?}");
    assert_default_and_tlc_all_backends("recursive_seq_perturbations", &tla, cfg, &h, 0x4143);
}

#[test]
fn state_dependent_recursive_seq_into_fixed_tuple_dest_falls_back_to_natural_seq_natively() {
    // Non-constant-driven recursive sequence builder assigned into a fixed
    // 2-tuple destination `pair`: the destination `Tuple([0..6, 0..6])` cannot
    // represent the `k = 0` base case `<<>>` or intermediate lengths, so
    // `call_fn_or_coerce` must reject the boxed/failing destination
    // specialization, infer the natural `Shape::Seq` return type, and coerce
    // only the outer call result to `Tuple` with zero bailouts.
    let src = r#"EXTENDS Integers, Sequences
VARIABLES pair, n

RECURSIVE Build(_, _)
Build(k, a) == IF k = 0 THEN <<>> ELSE Append(Build(k - 1, a), a + k)

Init == pair = <<1, 2>> /\ n = 0
Next == /\ n < 3 /\ n' = n + 1 /\ pair' = Build(2, n)
Inv == pair[1] >= 1 /\ pair[2] = pair[1] + 1 /\ pair[1] <= 4
"#;
    let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";
    let tla = module("StateDependentSeqIntoFixedTuple", src);
    let shapes = vec![Shape::Tuple(vec![Shape::Int { lo: 0, hi: 6 }, Shape::Int { lo: 0, hi: 6 }].into()), Shape::Int { lo: 0, hi: 6 }];
    let h = Harness::with_shapes(&tla, cfg, shapes);
    let kinds = all_kinds_including_funcs(&h);
    assert!(kinds.contains("Call"), "expected compiled recursive Call for Build, got {kinds:?}");
    assert!(!kinds.contains("ValOp"), "unexpected boxed ValOp in Build: {kinds:?}");
    assert!(!kinds.contains("Interp"), "unexpected Interp in Build: {kinds:?}");
    assert_default_and_tlc_all_backends("state_dep_seq_into_tuple", &tla, cfg, &h, 0x4147);
    let report = h.run_reachable(64);
    report.assert_ok("state_dep_seq_into_tuple_zero_bailout");
    let (ir, native) = report.totals();
    assert_eq!(ir.bailout + native.bailout + ir.wrong + native.wrong, 0, "{}", report.render());
}

#[test]
fn seq_coerce_small_source_into_wide_target_word_and_bit_packed() {
    // Exercises `m1 <= 16` coerced into `m2 > 16` (`mid_sid` + `zero_pad`) for
    // both bit-packed (`Int {0..3}`) and word-aligned (`Tuple([Int, Int])`) elements.
    let src = r#"EXTENDS Integers, Sequences
VARIABLES sBit, sWord, wideBit, wideWord, step

Init ==
    /\ sBit = <<1, 2>>
    /\ sWord = << <<1, 1>>, <<2, 2>> >>
    /\ wideBit = <<1, 2>>
    /\ wideWord = << <<1, 1>>, <<2, 2>> >>
    /\ step = 0

Next ==
    /\ step < 2
    /\ step' = step + 1
    /\ sBit' = IF step = 0 THEN <<0, 1, 2>> ELSE <<3>>
    /\ sWord' = IF step = 0 THEN << <<1, 2>>, <<3, 4>> >> ELSE << <<2, 1>> >>
    /\ wideBit' = sBit'
    /\ wideWord' = sWord'

Inv ==
    /\ Len(wideBit) = Len(sBit)
    /\ \A i \in 1..Len(sBit) : wideBit[i] = sBit[i]
    /\ Len(wideWord) = Len(sWord)
    /\ \A i \in 1..Len(sWord) : wideWord[i][1] = sWord[i][1] /\ wideWord[i][2] = sWord[i][2]
"#;
    let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";
    let tla = module("SeqSmallToWideCoerce", src);
    let shapes = vec![
        Shape::Seq { elem: Box::new(Shape::Int { lo: 0, hi: 3 }), max_len: 4 },
        Shape::Seq { elem: Box::new(Shape::Tuple(vec![Shape::Int { lo: 1, hi: 4 }, Shape::Int { lo: 1, hi: 4 }].into())), max_len: 4 },
        Shape::Seq { elem: Box::new(Shape::Int { lo: 0, hi: 7 }), max_len: 24 },
        Shape::Seq { elem: Box::new(Shape::Tuple(vec![Shape::Int { lo: 0, hi: 10 }, Shape::Int { lo: 0, hi: 10 }].into())), max_len: 24 },
        Shape::Int { lo: 0, hi: 2 },
    ];
    let h = Harness::with_shapes(&tla, cfg, shapes);
    assert_default_and_tlc_all_backends("seq_small_to_wide_coerce", &tla, cfg, &h, 0x4144);
    let interp = explore(&h.base, &Options { workers: 1, check_deadlock: false, ..Options::default() });
    assert_eq!(interp.outcome, Outcome::Ok);
    assert_eq!(interp.stats.distinct, 3);
}

// ---------------------------------------------------------------------------
// 3. Negative soundness: runtime length overflow (`m1 > m2`, actual len > m2)
// ---------------------------------------------------------------------------

#[test]
fn seq_coerce_runtime_length_overflow_widens_without_truncating() {
    // Source `src` has capacity 32 (elem `0..10`), target `dst` starts with a
    // narrow layout capacity `m2 = 4` (elem `0..20`, so `e1 != e2`), while the
    // transition assigns a length-6 sequence into `dst`. Compiled execution
    // must trigger a layout miss (never silently truncating to 4 elements!),
    // and `enc::check` must widen and agree with `-interp`.
    let src = r#"EXTENDS Integers, Sequences
VARIABLES src, dst, step

Init ==
    /\ src = <<1, 2, 3, 4, 5, 6>>
    /\ dst = <<1, 2>>
    /\ step = 0

Next ==
    /\ step < 2
    /\ step' = step + 1
    /\ src' = src
    /\ dst' = IF step = 0 THEN <<1, 2, 3>> ELSE src

Inv == (step = 2 => Len(dst) = 6 /\ dst[5] = 5 /\ dst[6] = 6)
"#;
    let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";
    let tla = module("SeqCoerceLenOverflow", src);
    let base = Arc::new(spec::load(&tla, cfg));

    // Narrow layout: `src` has `m1 = 32` (`Int 0..10`), `dst` has `m2 = 4` (`Int 0..20`).
    let narrow_shapes = vec![
        Shape::Seq { elem: Box::new(Shape::Int { lo: 0, hi: 10 }), max_len: 32 },
        Shape::Seq { elem: Box::new(Shape::Int { lo: 0, hi: 20 }), max_len: 4 },
        Shape::Int { lo: 0, hi: 2 },
    ];
    let narrow_layout = Arc::new(Layout::new(narrow_shapes.clone()));
    let h = Harness::with_shapes(&tla, cfg, narrow_shapes);
    assert_eq!(h.lib.as_ref().expect("C lib built").n_regions(), 0, "expected native length-guarded seq coercion");
    // Step-by-step check across closure, C, JIT: length-6 sequence into `m2 = 4`
    // must trigger a layout-miss bailout, never silently truncating (`wrong == 0`).
    let report = h.run_reachable(64);
    report.assert_ok("seq_coerce_len_overflow_narrow");
    let (ir, native) = report.totals();
    assert_eq!(ir.wrong + native.wrong, 0, "must never truncate:\n{}", report.render());
    assert!(ir.bailout > 0 && native.bailout > 0, "expected layout-miss bailout on len 6 > m2=4:\n{}", report.render());

    // Fixed narrow layout must report `LayoutMiss` across every backend + `TLX_PARANOID=1`
    // (never silently truncating to 4 elements!), and `enc::check` must widen and match `-interp`.
    let opts = Options { workers: 1, check_deadlock: false, ..Options::default() };
    let interp = explore(base.as_ref(), &opts);
    assert_eq!(interp.outcome, Outcome::Ok);
    assert_eq!(interp.stats.distinct, 3);
    for paranoid in [false, true] {
        for (backend, settings) in backends(paranoid) {
            let model = EncModel::new(base.clone(), narrow_layout.clone(), vec![], &settings);
            let rep = explore(&model, &opts);
            assert!(
                matches!(&rep.outcome, Outcome::Error(e) if e.kind == tlx_runtime::ErrorKind::LayoutMiss),
                "seq_coerce_len_overflow [{backend}, paranoid={paranoid}]: expected LayoutMiss, got {:?}",
                rep.outcome
            );
        }
    }
    let (_enc_model, widened) = enc::check(base, &opts, 1).expect("enc::check widens on length overflow");
    assert_eq!(widened.outcome, interp.outcome);
    assert_eq!(widened.stats.distinct, interp.stats.distinct);
    assert_eq!(widened.stats.generated, interp.stats.generated);
}

// ---------------------------------------------------------------------------
// 4. Negative soundness: union-arm element coercion (active vs inactive slots)
// ---------------------------------------------------------------------------

#[test]
fn seq_coerce_union_arm_active_vs_inactive_padding_soundness() {
    let pair_shape = Shape::Tuple(vec![Shape::Atom(vec![Value::Str(Sym::new("a"))].into()), Shape::Int { lo: 1, hi: 4 }].into());
    let union_elem = Shape::Union(vec![Shape::Tuple(vec![].into()), pair_shape.clone()].into());

    // (a) Inactive padding slots `i > n` hold zeroed arm-0 (`<<>>`) words while
    //     active slots `1..=n` are all `Tuple(2)`: must succeed 100% natively!
    let padding_src = r#"EXTENDS Integers, Sequences
VARIABLES src, dst, step

Init ==
    /\ src = << <<"a", 1>>, <<"a", 2>> >>
    /\ dst = <<>>
    /\ step = 0

Next ==
    /\ step < 2
    /\ step' = step + 1
    /\ src' = IF step = 0 THEN << <<"a", 3>> >> ELSE <<>>
    /\ dst' = src'

Inv == step = 0 \/ (Len(dst) = Len(src) /\ \A i \in 1..Len(dst) : dst[i] = src[i])
"#;
    let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";
    let pad_tla = module("SeqUnionPaddingOk", padding_src);
    let union_to_pair_shapes = vec![
        Shape::Seq { elem: Box::new(union_elem.clone()), max_len: 24 },
        Shape::Seq { elem: Box::new(pair_shape.clone()), max_len: 4 },
        Shape::Int { lo: 0, hi: 2 },
    ];
    let union_to_pair_layout = Arc::new(Layout::new(union_to_pair_shapes.clone()));
    let h_pad = Harness::with_shapes(&pad_tla, cfg, union_to_pair_shapes.clone());
    assert_default_and_tlc_all_backends("seq_union_padding_ok", &pad_tla, cfg, &h_pad, 0x4145);

    // (b) An active element `i <= n` actually IS `<<>>` (disallowed union arm):
    //     must trigger layout-miss widening and match `-interp` (never corrupt!).
    let bad_arm_src = r#"EXTENDS Integers, Sequences
VARIABLES src, dst, step

Init ==
    /\ src = << <<"a", 1>>, <<>> >>
    /\ dst = << <<"a", 1>> >>
    /\ step = 0

Next ==
    /\ step < 1
    /\ step' = step + 1
    /\ src' = src
    /\ dst' = src

Inv == (step = 1 => Len(dst) = 2 /\ dst[1] = <<"a", 1>> /\ dst[2] = <<>>)
"#;
    let bad_tla = module("SeqUnionActiveBadArm", bad_arm_src);
    let bad_base = Arc::new(spec::load(&bad_tla, cfg));
    let h_bad = Harness::with_shapes(&bad_tla, cfg, union_to_pair_shapes);
    assert_eq!(h_bad.lib.as_ref().expect("C lib built").n_regions(), 0, "expected native union-arm seq coercion");
    let report = h_bad.run_reachable(64);
    report.assert_ok("seq_union_active_bad_arm_narrow");
    let (ir, native) = report.totals();
    assert_eq!(ir.wrong + native.wrong, 0, "must never corrupt disallowed union arm:\n{}", report.render());
    assert!(ir.bailout > 0 && native.bailout > 0, "expected layout-miss bailout on active <<>> arm:\n{}", report.render());
    let opts = Options { workers: 1, check_deadlock: false, ..Options::default() };
    let interp = explore(bad_base.as_ref(), &opts);
    assert_eq!(interp.outcome, Outcome::Ok);
    assert_eq!(interp.stats.distinct, 2);
    for paranoid in [false, true] {
        for (backend, settings) in backends(paranoid) {
            let model = EncModel::new(bad_base.clone(), union_to_pair_layout.clone(), vec![], &settings);
            let rep = explore(&model, &opts);
            assert!(
                matches!(&rep.outcome, Outcome::Error(e) if e.kind == tlx_runtime::ErrorKind::LayoutMiss),
                "seq_union_active_bad_arm [{backend}, paranoid={paranoid}]: expected LayoutMiss, got {:?}",
                rep.outcome
            );
        }
    }
    let (_enc_model, widened) = enc::check(bad_base, &opts, 1).expect("enc::check widens on disallowed union arm");
    assert_eq!(widened.outcome, interp.outcome);
    assert_eq!(widened.stats.distinct, interp.stats.distinct);
    assert_eq!(widened.stats.generated, interp.stats.generated);
}

// ---------------------------------------------------------------------------
// 5. Integer extremum `unique_choice`: perturbations & negative controls
// ---------------------------------------------------------------------------

#[test]
fn unique_extremum_choose_max_min_perturbations_compile_natively() {
    let src = r#"EXTENDS Integers, FiniteSets
VARIABLES S, lo, hi

MaxLe(T) == CHOOSE x \in T : \A y \in T : y <= x
MaxGe(T) == CHOOSE x \in T : \A y \in T : x >= y
MaxNotGt(T) == CHOOSE x \in T : \A y \in T : ~(y > x)
MaxNotLt(T) == CHOOSE x \in T : \A y \in T : ~(x < y)
MaxNotExGt(T) == CHOOSE x \in T : ~(\E y \in T : y > x)
MaxNotExLt(T) == CHOOSE x \in T : ~(\E y \in T : x < y)
IsMaxHelper(x, T) == \A y \in T : y <= x
MaxHelper(T) == CHOOSE x \in T : IsMaxHelper(x, T)
MaxOdd(T) == CHOOSE x \in T : (x % 2 = 1) /\ \A y \in T : (y % 2 = 1) => y <= x
MaxOddNotEx(T) == CHOOSE x \in T : (x % 2 = 1) /\ ~(\E y \in T : (y % 2 = 1) /\ y > x)

MinLe(T) == CHOOSE x \in T : \A y \in T : x <= y
MinGe(T) == CHOOSE x \in T : \A y \in T : y >= x
MinNotGt(T) == CHOOSE x \in T : \A y \in T : ~(x > y)
MinNotLt(T) == CHOOSE x \in T : \A y \in T : ~(y < x)
MinNotExLt(T) == CHOOSE x \in T : ~(\E y \in T : y < x)
MinNotExGt(T) == CHOOSE x \in T : ~(\E y \in T : x > y)
MinOdd(T) == CHOOSE x \in T : (x % 2 = 1) /\ \A y \in T : (y % 2 = 1) => x <= y

Init == S = {1, 3, 5} /\ lo = 1 /\ hi = 4
Next ==
    /\ hi < 6
    /\ S' = S \cup {hi}
    /\ lo' = lo + 1
    /\ hi' = hi + 1

Inv ==
    /\ MaxLe(S) = MaxGe(S)
    /\ MaxLe(S) = MaxNotGt(S)
    /\ MaxLe(S) = MaxNotLt(S)
    /\ MaxLe(S) = MaxNotExGt(S)
    /\ MaxLe(S) = MaxNotExLt(S)
    /\ MaxLe(S) = MaxHelper(S)
    /\ MaxOdd(S) = 5
    /\ MaxOddNotEx(S) = 5
    /\ MinLe(S) = MinGe(S)
    /\ MinLe(S) = MinNotGt(S)
    /\ MinLe(S) = MinNotLt(S)
    /\ MinLe(S) = MinNotExLt(S)
    /\ MinLe(S) = MinNotExGt(S)
    /\ MinOdd(S) = 1
    /\ MaxLe(lo..hi) = hi
    /\ MinLe(lo..hi) = lo
"#;
    let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";
    let tla = module("UniqueExtremumPerturbations", src);
    let h = Harness::new(&tla, cfg);
    assert_default_and_tlc_all_backends("unique_extremum_perturbations", &tla, cfg, &h, 0x4146);
}

#[test]
fn unique_extremum_empty_set_and_heterogeneous_set_raise_exact_errors() {
    let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";

    // 1. Empty set `Max({})` and `Min({})`: exact TLC `CHOOSE` empty-witness error.
    let empty_max = module(
        "EmptySetMaxError",
        r#"EXTENDS Integers
VARIABLES S
Max(T) == CHOOSE x \in T : \A y \in T : y <= x
Init == S = {}
Next == UNCHANGED S
Inv == Max(S) = 0
"#,
    );
    assert_both_error_all_backends("empty_set_max_error", &empty_max, cfg, "no element of S satisfied P");

    let empty_min = module(
        "EmptySetMinError",
        r#"EXTENDS Integers
VARIABLES S
Min(T) == CHOOSE x \in T : ~(\E y \in T : y < x)
Init == S = {}
Next == UNCHANGED S
Inv == Min(S) = 0
"#,
    );
    assert_both_error_all_backends("empty_set_min_error", &empty_min, cfg, "no element of S satisfied P");

    // 2. Heterogeneous set `{1, "a"}`: must NOT falsely treat as integer set;
    //    must raise TLC's comparison type error identically across all backends.
    let hetero_max = module(
        "HeteroSetMaxError",
        r#"EXTENDS Integers
VARIABLES S
Max(T) == CHOOSE x \in T : \A y \in T : y <= x
Init == S = {1, "a"}
Next == UNCHANGED S
Inv == Max(S) = 1
"#,
    );
    assert_both_error_all_backends("hetero_set_max_error", &hetero_max, cfg, "compare");
}
