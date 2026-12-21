use std::sync::Arc;

use tlx_sema::hir::{DefKind, ExprKind};
use tlx_value::{ops, CustomSet, LazyFcn, Value};

use crate::env::Env;
use crate::eval::{Ctx, Snap};
use crate::interp::Interp;

use super::fcn::{ConstLazyEntry, RecursiveFcn};
use super::filter_set::{FilterSet, FilterSetCore};
use super::memo::{LazyMemoTables, MemoKey, MAX_MEMO_KEY_INTERVAL};
use super::InterpRef;

mod memo_effect_tests {
    use super::*;

    #[test]
    fn rollback_preserves_pure_memo_and_dry_checks_do_not_cache_effects() {
        let dir = tlx_testkit::TempDir::new("lazy-memo");
        let path = dir.join("MemoEffects.tla");
        std::fs::write(
            &path,
            r#"---- MODULE MemoEffects ----
EXTENDS Naturals, TLC
Pure[i \in 1..2] == IF i = 1 THEN 1 ELSE Pure[i-1] + 1
Effect[i \in 1..2] == IF i = 1 THEN IF PrintT("memo effect") THEN 1 ELSE 0 ELSE Effect[i-1] + 1
====
"#,
        )
        .unwrap();
        let ip = Interp::new(tlx_sema::Program::load(&path, &[]).unwrap(), Default::default()).unwrap();
        let make = |name| {
            let def = ip.root_def(name).unwrap();
            let DefKind::Fn { bounds, body } = &ip.prog.defs[def.idx()].kind else { panic!("function") };
            RecursiveFcn::new(ip.clone(), def, bounds.clone(), body.clone(), Env::default(), &Ctx::NONE).unwrap()
        };
        let pure = make("Pure");
        let effect = make("Effect");
        assert!(!pure.memo.sensitive(&ip, &pure.body, &pure.env));
        assert!(effect.memo.sensitive(&ip, &effect.body, &effect.env));
        ip.effects_active(true);
        assert_eq!(pure.apply(&Value::Int(2)).unwrap(), Value::Int(2));
        assert_eq!(effect.apply(&Value::Int(2)).unwrap(), Value::Int(2));
        let entries = pure.memo.mode_len(false);
        assert!(entries > 0);
        ip.effects_rollback_run().unwrap();
        assert_eq!(pure.memo.mode_len(false), entries);
        assert_eq!(effect.memo.mode_len(false), 0);
        assert_eq!(ip.without_effects(|| effect.apply(&Value::Int(2))).unwrap(), Value::Int(2));
        assert_eq!(effect.memo.mode_len(false), 0);
    }

    #[test]
    fn lazy_memo_pressure_shrinks_both_pure_tables_preserves_effects_and_mode_isolation() {
        struct ResetPressure;
        impl Drop for ResetPressure {
            fn drop(&mut self) {
                tlx_runtime::cache_mem::reset_pressure();
            }
        }

        let _lock = crate::memo::CACHE_MEM_TEST_LOCK.lock().unwrap_or_else(|e| e.into_inner());
        let _reset = ResetPressure;
        tlx_runtime::cache_mem::reset_pressure();
        let _ = tlx_runtime::cache_mem::shrink();
        tlx_runtime::cache_mem::reset_pressure();

        let dir = tlx_testkit::TempDir::new("lazy-memo-pressure");
        let path = dir.join("MemoPressure.tla");
        std::fs::write(
            &path,
            r#"---- MODULE MemoPressure ----
EXTENDS Naturals, Sequences, TLC
Variant(tag, val) == [k \in {tag} |-> val]
VariantGetOrElse(tag, v, default) == IF tag \in DOMAIN v THEN v[tag] ELSE default
V == VariantGetOrElse("A", Variant("B", CASE FALSE -> <<1>>), <<1, 2, 3>>)
PureKept == [i \in 1..4 |-> IF i <= 2 THEN i + 10 ELSE Len(V)]
Effect[i \in 1..2] == IF i = 1 THEN IF PrintT("memo pressure effect") THEN 1 ELSE 0 ELSE Effect[i-1] + 1
====
"#,
        )
        .unwrap();
        let ip = Interp::new(tlx_sema::Program::load(&path, &[]).unwrap(), Default::default()).unwrap();

        // Materialize PureKept through `const_lazy_cache` so its `LazyMemo` is
        // shared across wrappers via `ConstLazyFcn`.
        let pure_def = ip.root_def("PureKept").unwrap();
        let pure_val = ip.call_def(pure_def, &Env::default(), &Ctx::NONE.lazy(true), tlx_sema::hir::Span::default()).unwrap();
        let Value::LazyFcn(pure_fcn) = pure_val else { panic!("expected LazyFcn") };
        let tmpl = match ip.const_lazy_cache[pure_def.idx()].get() {
            Some(ConstLazyEntry::LazyFcn(tmpl)) => tmpl.clone(),
            _ => panic!("expected cached ConstLazyFcn template"),
        };

        // Populate both strict (`i = 1`) and `keep_lazy` (`i = 3`, which fails
        // strictly) entries in the pure memo, plus an effectful memo entry.
        assert_eq!(pure_fcn.apply_with_lazy(&Value::Int(1), false).unwrap(), Value::Int(11));
        assert_eq!(pure_fcn.apply_with_lazy(&Value::Int(3), true).unwrap(), Value::Int(3));
        assert!(pure_fcn.apply_with_lazy(&Value::Int(3), false).is_err(), "strict read must not reuse keep_lazy entry before shrink");
        assert_eq!(tmpl.memo.mode_len(false), 2, "strict table holds i=1 Ok and i=3 Err");
        assert_eq!(tmpl.memo.mode_len(true), 1, "lazy table holds i=3 Ok");
        assert!(tmpl.memo.pure_capacity() > 0);

        let eff_def = ip.root_def("Effect").unwrap();
        let DefKind::Fn { bounds, body } = &ip.prog.defs[eff_def.idx()].kind else { panic!("function") };
        let eff_fcn = RecursiveFcn::new(ip.clone(), eff_def, bounds.clone(), body.clone(), Env::default(), &Ctx::NONE).unwrap();
        ip.effects_active(true);
        assert_eq!(eff_fcn.apply(&Value::Int(1)).unwrap(), Value::Int(1));
        assert_eq!(eff_fcn.apply(&Value::Int(2)).unwrap(), Value::Int(2));
        assert_eq!(eff_fcn.memo.mode_len(false), 2);

        // Stage 1 pressure releases BOTH pure tables (strict + lazy) and their
        // backing bucket allocations while leaving effectful entries intact.
        assert!(tlx_runtime::cache_mem::shrink(), "pressure shrink must reclaim populated pure LazyMemo tables");
        assert_eq!(tmpl.memo.mode_len(false), 0, "strict pure table must be cleared");
        assert_eq!(tmpl.memo.mode_len(true), 0, "lazy pure table must be cleared");
        assert_eq!(tmpl.memo.pure_capacity(), 0, "backing buckets must be released");
        assert_eq!(eff_fcn.memo.mode_len(false), 2, "effect-sensitive memo must survive pressure shrink");
        assert!(!tlx_runtime::cache_mem::Shrinker::shrink(&*ip.lazy_memos), "second shrink with empty pure tables must return false");

        // Rollback still clears the effect-sensitive memo cleanly.
        ip.effects_rollback_run().unwrap();
        assert_eq!(eff_fcn.memo.mode_len(false), 0);

        // Subsequent reads after shrink recompute cleanly and still isolate
        // `keep_lazy = true` results from strict (`keep_lazy = false`) reads.
        assert_eq!(pure_fcn.apply_with_lazy(&Value::Int(3), true).unwrap(), Value::Int(3));
        assert!(pure_fcn.apply_with_lazy(&Value::Int(3), false).is_err(), "strict read must remain isolated after shrink");
        assert_eq!(pure_fcn.apply_with_lazy(&Value::Int(1), false).unwrap(), Value::Int(11));

        // Combined budget with FIFO eviction applies across strict + lazy tables together.
        let mut tables = LazyMemoTables::default();
        assert!(tables.insert(MemoKey(Value::Int(1)), false, Ok(Value::Int(1)), Some(2)));
        assert!(tables.insert(MemoKey(Value::Int(2)), true, Ok(Value::Int(2)), Some(2)));
        // Crossing capacity evicts the oldest entry (strict key 1) and admits new key 3.
        assert!(tables.insert(MemoKey(Value::Int(3)), false, Ok(Value::Int(3)), Some(2)));
        assert_eq!(tables.mode_len(false) + tables.mode_len(true), 2);
        assert!(tables.get(&Value::Int(1), false).is_none(), "oldest strict key must be evicted");
        assert_eq!(tables.get(&Value::Int(2), true).and_then(Result::ok), Some(Value::Int(2)));
        assert_eq!(tables.get(&Value::Int(3), false).and_then(Result::ok), Some(Value::Int(3)));
        // Next new lazy key evicts the next oldest entry (lazy key 2).
        assert!(tables.insert(MemoKey(Value::Int(4)), true, Ok(Value::Int(4)), Some(2)));
        assert_eq!(tables.mode_len(false) + tables.mode_len(true), 2);
        assert!(tables.get(&Value::Int(2), true).is_none(), "oldest lazy key must be evicted");
        assert_eq!(tables.get(&Value::Int(4), true).and_then(Result::ok), Some(Value::Int(4)));
        // Updating an existing key stays within cap without evicting siblings.
        assert!(tables.insert(MemoKey(Value::Int(3)), false, Ok(Value::Int(30)), Some(2)));
        assert_eq!(tables.mode_len(false) + tables.mode_len(true), 2);
        assert_eq!(tables.get(&Value::Int(3), false).and_then(Result::ok), Some(Value::Int(30)));
        assert_eq!(tables.get(&Value::Int(4), true).and_then(Result::ok), Some(Value::Int(4)));
    }

    #[test]
    fn lazy_memo_undo_keeps_fifo_queue_bounded_and_preserves_order_after_reinsertion() {
        // Repeated insert + LIFO undo keeps `order` synchronized and empty.
        let mut tables = LazyMemoTables::default();
        for i in 0..512i64 {
            let k = MemoKey(Value::Int(i));
            assert!(tables.insert(k.clone(), false, Ok(Value::Int(i)), Some(16)));
            tables.remove(&k, false);
            assert_eq!(tables.order.len(), 0);
            assert_eq!(tables.mode_len(false), 0);
        }

        // Removing a non-tail entry and reinserting moves it to the back of the
        // FIFO queue without leaving duplicate/stale entries.
        assert!(tables.insert(MemoKey(Value::Int(1)), false, Ok(Value::Int(1)), Some(3)));
        assert!(tables.insert(MemoKey(Value::Int(2)), true, Ok(Value::Int(2)), Some(3)));
        assert!(tables.insert(MemoKey(Value::Int(3)), false, Ok(Value::Int(3)), Some(3)));
        tables.remove(&MemoKey(Value::Int(2)), true);
        assert_eq!(tables.order.len(), 2);
        // Reinsert key 2 (now newest behind 1 and 3), then insert key 4: key 1
        // (oldest) must be evicted while keys 3, 2, 4 remain.
        assert!(tables.insert(MemoKey(Value::Int(2)), true, Ok(Value::Int(20)), Some(3)));
        assert_eq!(tables.order.len(), 3);
        assert!(tables.insert(MemoKey(Value::Int(4)), false, Ok(Value::Int(4)), Some(3)));
        assert_eq!(tables.order.len(), 3);
        assert!(tables.get(&Value::Int(1), false).is_none(), "oldest key 1 must be evicted first");
        assert_eq!(tables.get(&Value::Int(3), false).and_then(Result::ok), Some(Value::Int(3)));
        assert_eq!(tables.get(&Value::Int(2), true).and_then(Result::ok), Some(Value::Int(20)));
        assert_eq!(tables.get(&Value::Int(4), false).and_then(Result::ok), Some(Value::Int(4)));
        // Next insert (key 5) evicts key 3 (older than reinserted key 2).
        assert!(tables.insert(MemoKey(Value::Int(5)), false, Ok(Value::Int(5)), Some(3)));
        assert_eq!(tables.order.len(), 3);
        assert!(tables.get(&Value::Int(3), false).is_none(), "key 3 must be evicted before reinserted key 2");
        assert_eq!(tables.get(&Value::Int(2), true).and_then(Result::ok), Some(Value::Int(20)));

        // End-to-end: state-dependent pure `RecursiveFcn` under `without_effects`
        // triggers immediate undo on every call and must leave `order` empty.
        let dir = tlx_testkit::TempDir::new("lazy-memo-undo-fifo");
        let path = dir.join("StateRec.tla");
        std::fs::write(
            &path,
            r#"---- MODULE StateRec ----
EXTENDS Naturals
VARIABLE y
F[i \in 0..200] == IF i = 0 THEN y ELSE F[i - 1] + 1
====
"#,
        )
        .unwrap();
        let ip = Interp::new(tlx_sema::Program::load(&path, &[]).unwrap(), Default::default()).unwrap();
        let def = ip.root_def("F").unwrap();
        let DefKind::Fn { bounds, body } = &ip.prog.defs[def.idx()].kind else { panic!("function") };
        let state = [Value::Int(10)];
        let fcn = RecursiveFcn::new(ip.clone(), def, bounds.clone(), body.clone(), Env::default(), &Ctx::state(&state, 0)).unwrap();
        assert!(fcn.memo.sensitive(&ip, &fcn.body, &fcn.env), "state-dependent body is rollback-sensitive");
        assert!(fcn.memo.is_recomputable(&ip, &fcn.body, &fcn.env, &fcn.snap), "effect-free body is recomputable");
        for i in 0..64i64 {
            assert_eq!(ip.without_effects(|| fcn.apply(&Value::Int(i))).unwrap(), Value::Int(10 + i));
        }
        assert_eq!(fcn.memo.mode_len(false), 0, "without_effects undo must clear map entries");
        assert_eq!(fcn.memo.pure_order_len(), 0, "without_effects undo must not retain FIFO queue entries");
    }

    #[test]
    fn recursive_fcn_fifo_eviction_crosses_memo_cap_without_blowup() {
        tlx_base::stack::run_on_big_stack(tlx_base::stack::EVAL_STACK_SIZE, || {
            let dir = tlx_testkit::TempDir::new("lazy-memo-fifo-grid");
            let path = dir.join("Grid.tla");
            std::fs::write(
                &path,
                r#"---- MODULE Grid ----
EXTENDS Naturals
Paths[i, j \in 0..300] == IF i = 0 \/ j = 0 THEN 1
                          ELSE (Paths[i - 1, j] + Paths[i, j - 1]) % 1009
Result == Paths[300, 300]
====
"#,
            )
            .unwrap();
            let ip = Interp::new(tlx_sema::Program::load(&path, &[]).unwrap(), Default::default()).unwrap();
            let res_def = ip.root_def("Result").unwrap();
            let val = ip.call_def(res_def, &Env::default(), &Ctx::NONE, tlx_sema::hir::Span::default()).unwrap();
            assert_eq!(val, Value::Int(257), "Paths[300, 300] = C(600, 300) mod 1009 = 257");
        });
    }

    #[test]
    fn lazy_memo_isolates_keep_lazy_from_strict_reads() {
        let dir = tlx_testkit::TempDir::new("lazy-memo-mode");
        let path = dir.join("MemoModes.tla");
        std::fs::write(
            &path,
            r#"---- MODULE MemoModes ----
EXTENDS Naturals, Sequences
Variant(tag, val) == [k \in {tag} |-> val]
VariantGetOrElse(tag, v, default) == IF tag \in DOMAIN v THEN v[tag] ELSE default
V == VariantGetOrElse("A", Variant("B", CASE FALSE -> <<1>>), <<1, 2, 3>>)
RecV[i \in {1}] == IF FALSE THEN RecV[i] ELSE Len(V)
RecF[i \in {1}] == IF FALSE THEN RecF[i] ELSE [u \in {"A", "B"} |-> CASE u = "A" -> 10]
====
"#,
        )
        .unwrap();
        let ip = Interp::new(tlx_sema::Program::load(&path, &[]).unwrap(), Default::default()).unwrap();
        let make = |name| {
            let def = ip.root_def(name).unwrap();
            let DefKind::Fn { bounds, body } = &ip.prog.defs[def.idx()].kind else { panic!("function") };
            RecursiveFcn::new(ip.clone(), def, bounds.clone(), body.clone(), Env::default(), &Ctx::NONE).unwrap()
        };
        // Concrete value produced under keep_lazy = true must NOT be reused for keep_lazy = false.
        let rec_v = make("RecV");
        assert_eq!(rec_v.apply_with_lazy(&Value::Int(1), true).unwrap(), Value::Int(3));
        assert!(rec_v.apply_with_lazy(&Value::Int(1), false).is_err(), "strict apply must not reuse keep_lazy memo");
        assert!(rec_v.apply(&Value::Int(1)).is_err(), "default apply is strict");

        // LazyFcn produced under keep_lazy = true must NOT be reused for keep_lazy = false.
        let rec_f = make("RecF");
        let lazy_res = rec_f.apply_with_lazy(&Value::Int(1), true).unwrap();
        assert!(matches!(lazy_res, Value::LazyFcn(_)));
        assert!(rec_f.apply_with_lazy(&Value::Int(1), false).is_err(), "strict apply must materialize inner body and fail");
    }

    #[test]
    fn lazy_memo_tables_eviction_and_lookup_under_tight_fuel_never_panic() {
        let grid_lazy = ops::product(vec![ops::interval(1, 30), ops::interval(1, 30)]).unwrap();
        let grid_norm = grid_lazy.normalize().unwrap();
        assert!(!grid_lazy.is_hash_key_ready(Some(MAX_MEMO_KEY_INTERVAL)));
        assert!(grid_norm.is_hash_key_ready(Some(MAX_MEMO_KEY_INTERVAL)));

        let mut tables = LazyMemoTables::default();
        assert!(tables.insert(MemoKey(grid_norm.clone()), false, Ok(Value::Int(1)), Some(2)));
        assert!(tables.insert(MemoKey(grid_norm.clone()), true, Ok(Value::Int(2)), Some(2)));
        // Under a 1-step budget, lookup and FIFO eviction of the normalized
        // `grid_norm` entries across BOTH strict and keep_lazy modes never touch
        // fuel or panic.
        tlx_value::fuel::with_fuel(1, || {
            assert_eq!(tables.get(&grid_norm, false).unwrap().unwrap(), Value::Int(1));
            assert_eq!(tables.get(&grid_norm, true).unwrap().unwrap(), Value::Int(2));
            assert!(tables.insert(MemoKey(Value::Int(10)), false, Ok(Value::Int(10)), Some(2)));
            assert!(tables.insert(MemoKey(Value::Int(20)), true, Ok(Value::Int(20)), Some(2)));
            assert!(tables.get(&grid_norm, false).is_none());
            assert!(tables.get(&grid_norm, true).is_none());
        });
    }
}

mod let_cycle_tests {
    use super::*;

    /// A lazy value cached by a LET captures the LET's environment; the
    /// cache must not keep the value alive through it (an `Arc` cycle
    /// leaked about 40 KB per state on GameOfLife). (The definitions take a
    /// parameter, so that the LETs are not closed constant expressions,
    /// whose values are kept per thread.)
    #[test]
    fn lazy_values_cached_by_a_let_are_freed() {
        let dir = tlx_testkit::TempDir::new("let-cycle");
        let path = dir.join("LetCycle.tla");
        std::fs::write(
            &path,
            "---- MODULE LetCycle ----\nEXTENDS Naturals\n\
             Filter(k) == LET n == {q \\in Nat : q > k} IN n\n\
             Lambda(k) == LET f == [q \\in Nat |-> q + k] IN f\n\
             Used(k) == LET n == {q \\in Nat : q > k} IN IF 3 \\in n THEN n ELSE {}\n====\n",
        )
        .unwrap();
        let ip = Interp::new(tlx_sema::Program::load(&path, &[]).unwrap(), Default::default()).unwrap();
        let eval = |name: &str| {
            let def = ip.root_def(name).unwrap();
            let DefKind::Op(body) = &ip.prog.defs[def.idx()].kind else { panic!("operator") };
            let env = Env::default().bind_val(ip.prog.defs[def.idx()].params[0], Value::Int(1));
            ip.eval(body, &env, &Ctx::NONE).unwrap()
        };
        for name in ["Filter", "Lambda", "Used"] {
            let v = eval(name);
            let count = match &v {
                Value::LazySet(s) => Arc::strong_count(s),
                Value::LazyFcn(f) => Arc::strong_count(f),
                v => panic!("{name}: not lazy: {v}"),
            };
            assert_eq!(count, 1, "{name}: the LET cache still holds the value");
        }
        // Still usable after the LET's evaluation ended (re-evaluated).
        let v = eval("Used");
        assert!(ops::member(&Value::Int(5), &v).unwrap());
        assert!(!ops::member(&Value::Int(1), &v).unwrap());
    }
}

mod paranoid_filter_tests {
    use super::*;

    fn build_filter_set(ip: &Arc<Interp>, name: &str) -> FilterSet {
        let def = ip.root_def(name).expect("root def");
        let DefKind::Op(expr) = &ip.prog.defs[def.idx()].kind else { panic!("expected Op") };
        let ExprKind::SetFilter { bound, pred } = &*expr.kind else { panic!("expected SetFilter") };
        let base = ip.eval(&bound.set, &Env::default(), &Ctx::NONE).expect("eval base");
        let core = Arc::new(FilterSetCore::new(ip, bound.vars.clone(), base, pred.clone(), Env::default(), Snap::of(&Ctx::NONE)));
        FilterSet::from_core(InterpRef::Strong(Arc::clone(ip)), core)
    }

    #[test]
    fn paranoid_mode_bypasses_seqfilter_and_subsetfilter_fast_paths() {
        let dir = tlx_testkit::TempDir::new("lazy-paranoid");
        let path = dir.write(
            "ParanoidFilter.tla",
            &tlx_testkit::module(
                "ParanoidFilter",
                "\
EXTENDS Integers, FiniteSets, Sequences
SeqF == {s \\in [1..3 -> 1..4] : s[1] + s[2] = 4 /\\ s[2] =< s[3]}
SubF == {E \\in SUBSET (1..5) : (\\A x \\in E : x > 1) /\\ Cardinality(E) = 2}
UnionSeqF == {s \\in UNION {[1..k -> 1..3] : k \\in 1..2} : \\A i \\in 1..Len(s) : s[i] >= 2}
UnionSubF == {E \\in UNION {SUBSET (1..4)} : 2 \\in E /\\ Cardinality(E) =< 2}
",
            ),
        );
        let load = |paranoid: bool| -> Arc<Interp> {
            let prog = tlx_sema::Program::load(&path, &[]).expect("load");
            let mut ip = Interp::new(prog, Default::default()).expect("interp");
            Arc::get_mut(&mut ip).expect("unique Interp").paranoid = paranoid;
            ip
        };
        let ip_fast = load(false);
        let ip_paranoid = load(true);

        for (name, expect_seq, expect_sub) in
            [("SeqF", true, false), ("SubF", false, true), ("UnionSeqF", true, false), ("UnionSubF", false, true)]
        {
            let fast = build_filter_set(&ip_fast, name);
            let para = build_filter_set(&ip_paranoid, name);

            let fast_elems = fast.enumerate().expect("fast enum").expect("finite");
            let para_elems = para.enumerate().expect("paranoid enum").expect("finite");

            assert_eq!(fast_elems, para_elems, "{name}: fast and paranoid results must match element-for-element");
            if expect_seq {
                assert!(fast.core.seq_pred.get().and_then(|o| o.as_ref()).is_some(), "{name}: non-paranoid FilterSet must install SeqPred");
            }
            if expect_sub {
                assert!(
                    fast.core.subset_pred.get().and_then(|o| o.as_ref()).is_some(),
                    "{name}: non-paranoid FilterSet must install SubsetPred"
                );
            }
            assert!(para.core.seq_pred.get().is_none(), "{name}: paranoid FilterSet must bypass SeqPred");
            assert!(para.core.subset_pred.get().is_none(), "{name}: paranoid FilterSet must bypass SubsetPred");
        }
    }

    #[test]
    fn filtered_union_preserves_subset_pruning_candidate_count() {
        let dir = tlx_testkit::TempDir::new("lazy-union-subset-prune");
        let path = dir.write(
            "UnionSubsetPrune.tla",
            &tlx_testkit::module(
                "UnionSubsetPrune",
                "\
EXTENDS Naturals, FiniteSets
Exact20 == {s \\in SUBSET (1..20) : Cardinality(s) = 20}
AtLeast19 == {s \\in SUBSET (1..20) : Cardinality(s) >= 19}
UnionSub20 == {s \\in UNION {SUBSET (1..5), SUBSET (1..20)} : Cardinality(s) = 20}
",
            ),
        );
        let prog = tlx_sema::Program::load(&path, &[]).expect("load");
        let ip = Interp::new(prog, Default::default()).expect("interp");

        let exact = build_filter_set(&ip, "Exact20");
        let mut base = exact.prepare_enumerable(&Value::empty_set()).unwrap().expect("prepared base");
        let first = exact.pop_first_prepared(&mut base).unwrap().expect("incremental").expect("first element");
        assert_eq!(ops::cardinality(&first).unwrap(), 20);
        assert_eq!(exact.diagnostic_routes(), &["subsetfilter"]);
        let mut raw_remaining = 0usize;
        base.for_each(&mut |_| {
            raw_remaining += 1;
            Ok(true)
        })
        .unwrap();
        assert_eq!(raw_remaining, 0, "Exact20 continuation must visit 0 raw candidates");

        let ge19 = build_filter_set(&ip, "AtLeast19");
        let mut base = ge19.prepare_enumerable(&Value::empty_set()).unwrap().expect("prepared base");
        let first = ge19.pop_first_prepared(&mut base).unwrap().expect("incremental").expect("first element");
        assert_eq!(ops::cardinality(&first).unwrap(), 19);
        assert!(base.in_constrained_subset());
        let mut raw_remaining = 0usize;
        base.for_each(&mut |_| {
            raw_remaining += 1;
            Ok(true)
        })
        .unwrap();
        assert_eq!(raw_remaining, 20, "AtLeast19 continuation must visit exactly 20 raw candidates");
        let mut kept_remaining = 0usize;
        ge19.for_each_prepared(&base, &mut |_| {
            kept_remaining += 1;
            Ok(true)
        })
        .unwrap();
        assert_eq!(kept_remaining, 20);

        let union_sub = build_filter_set(&ip, "UnionSub20");
        let mut base = union_sub.prepare_enumerable(&Value::empty_set()).unwrap().expect("prepared base");
        let first = union_sub.pop_first_prepared(&mut base).unwrap().expect("incremental").expect("first element");
        assert_eq!(ops::cardinality(&first).unwrap(), 20);
        let mut raw_remaining = 0usize;
        base.for_each(&mut |_| {
            raw_remaining += 1;
            Ok(true)
        })
        .unwrap();
        assert_eq!(raw_remaining, 0, "UnionSub20 continuation must visit 0 raw candidates");

        let seq_path = dir.write(
            "UnionAlphabetSeq.tla",
            &tlx_testkit::module(
                "UnionAlphabetSeq",
                "\
EXTENDS Naturals, Sequences
AlphabetSet == UNION {0..1, 1..2}
EmptySeqs == {t \\in [1..16 -> AlphabetSet] : t[1] = 9}
",
            ),
        );
        let seq_ip = Interp::new(tlx_sema::Program::load(&seq_path, &[]).expect("load"), Default::default()).expect("interp");
        let seq_filter = build_filter_set(&seq_ip, "EmptySeqs");
        assert!(seq_filter.enumerate().unwrap().expect("finite").is_empty());
        assert_eq!(seq_filter.diagnostic_routes(), &["seqfilter"]);
    }

    #[test]
    fn filter_set_memo_releases_cached_elements_on_cache_mem_shrink() {
        struct ResetPressure;
        impl Drop for ResetPressure {
            fn drop(&mut self) {
                tlx_runtime::cache_mem::reset_pressure();
            }
        }

        let _lock = crate::memo::CACHE_MEM_TEST_LOCK.lock().unwrap_or_else(|e| e.into_inner());
        let _reset = ResetPressure;
        tlx_runtime::cache_mem::reset_pressure();
        let _ = tlx_runtime::cache_mem::shrink();
        tlx_runtime::cache_mem::reset_pressure();

        let dir = tlx_testkit::TempDir::new("filter-set-cache-mem");
        let path = dir.write(
            "FilterShrink.tla",
            &tlx_testkit::module(
                "FilterShrink",
                "\
EXTENDS Naturals, FiniteSets
SubF == {s \\in SUBSET (1..4) : Cardinality(s) = 2}
",
            ),
        );
        let ip = Interp::new(tlx_sema::Program::load(&path, &[]).expect("load"), Default::default()).expect("interp");
        let filter = build_filter_set(&ip, "SubF");

        assert!(!filter.has_memo());
        let elems = filter.enumerate().expect("enumerate").expect("finite");
        assert_eq!(elems.len(), 6);
        assert!(filter.has_memo(), "FilterSet must memoize completed pure enumeration");

        let e0 = tlx_runtime::cache_mem::epoch();
        assert!(tlx_runtime::cache_mem::shrink(), "cache_mem::shrink must reclaim populated FilterSet memo");
        assert_eq!(tlx_runtime::cache_mem::epoch(), e0 + 1);
        assert!(!filter.has_memo(), "FilterSet memo must be cleared synchronously on shrink");
        assert!(!tlx_runtime::cache_mem::Shrinker::shrink(&*ip.lazy_memos), "second shrink with empty FilterSet memo must report false");

        // Subsequent enumeration recomputes cleanly and repopulates at the new epoch.
        let again = filter.enumerate().expect("re-enumerate").expect("finite");
        assert_eq!(again, elems);
        assert!(filter.has_memo());
    }

    #[test]
    fn pair_cache_shrink_reclaims_dead_slice_weaks_and_preserves_live_dags() {
        use tlx_sema::hir::{Expr, ExprKind, OpRef, Span};
        struct ResetPressure;
        impl Drop for ResetPressure {
            fn drop(&mut self) {
                tlx_runtime::cache_mem::reset_pressure();
            }
        }

        let _lock = crate::memo::CACHE_MEM_TEST_LOCK.lock().unwrap_or_else(|e| e.into_inner());
        let _reset = ResetPressure;
        tlx_runtime::cache_mem::reset_pressure();
        let _ = tlx_runtime::cache_mem::shrink();
        tlx_runtime::cache_mem::reset_pressure();

        let dir = tlx_testkit::TempDir::new("pair-cache-shrink");
        let path = dir.write(
            "PairShrink.tla",
            &tlx_testkit::module(
                "PairShrink",
                "\
EXTENDS Integers, TLC
Store == LET g == [i \\in Nat |-> i] IN TLCSet(2, [j \\in 1..512 |-> g])
Clear == TLCSet(2, 0)
ReadCleared == TLCGet(2) = 0
ReadStored == TLCGet(2)[1][5]
MakeSlice(k) == CASE TLCSet(9, k) -> LET g == [i \\in Nat |-> i + k] IN [j \\in 1..64 |-> g]
BuildDag(k) ==
    LET t0 == [i \\in Nat |-> i + k]
        t1 == <<t0, t0>>
        t2 == <<t1, t1>>
        t3 == <<t2, t2>>
        t4 == <<t3, t3>>
        t5 == <<t4, t4>>
        t6 == <<t5, t5>>
        t7 == <<t6, t6>>
        t8 == <<t7, t7>>
        t9 == <<t8, t8>>
        t10 == <<t9, t9>>
        t11 == <<t10, t10>>
        t12 == <<t11, t11>>
    IN t12
LoadReg == TLCGet(2)
",
            ),
        );
        let ip = Interp::new(tlx_sema::Program::load(&path, &[]).expect("load"), Default::default()).expect("interp");
        let call0 = |name: &str| {
            let d = ip.root_def(name).expect(name);
            Expr::new(ExprKind::Apply { op: OpRef::Def(d), args: vec![] }, Span::default())
        };
        let call1 = |name: &str, arg: i128| {
            let d = ip.root_def(name).expect(name);
            Expr::new(ExprKind::Apply { op: OpRef::Def(d), args: vec![Expr::new(ExprKind::Num(arg), Span::default())] }, Span::default())
        };

        // 1. Five Store/Clear cycles leave dead slice entries that `cache_mem::shrink()`
        //    reclaims completely without relying on an RSS threshold.
        for _ in 0..5 {
            assert_eq!(ip.eval(&call0("Store"), &Env::default(), &Ctx::NONE).unwrap(), Value::TRUE);
            assert_eq!(ip.eval(&call0("Clear"), &Env::default(), &Ctx::NONE).unwrap(), Value::TRUE);
            assert_eq!(ip.eval(&call0("ReadCleared"), &Env::default(), &Ctx::NONE).unwrap(), Value::TRUE);
        }
        let (total_before, dead_before) = ip.lazy_handles.pair_cache_counts();
        assert!(total_before >= 10 && dead_before == total_before, "expected dead PairCache entries before shrink");
        assert!(tlx_runtime::cache_mem::shrink(), "cache_mem::shrink must reclaim dead PairCache entries");
        assert_eq!(ip.lazy_handles.pair_cache_counts(), (0, 0), "all dead PairCache Weak refs must be released on shrink");
        assert!(!tlx_runtime::cache_mem::Shrinker::shrink(&*ip.lazy_handles), "second shrink must report false");

        // 2. Expired counterpart Weak on a still-live register entry is also pruned on shrink.
        assert_eq!(ip.eval(&call0("Store"), &Env::default(), &Ctx::NONE).unwrap(), Value::TRUE);
        let (_, dead_half) = ip.lazy_handles.pair_cache_counts();
        assert!(dead_half > 0, "temporary original slice expired while detached copy stays live in register");
        assert!(tlx_runtime::cache_mem::shrink(), "shrink must drop expired counterpart Weak on live entry");
        assert_eq!(ip.lazy_handles.pair_cache_counts().1, 0, "no expired Weak refs may remain after shrink");
        assert_eq!(ip.eval(&call0("ReadStored"), &Env::default(), &Ctx::NONE).unwrap(), Value::Int(5));

        // 3. Live external slice whose detached register copy was cleared: verify
        //    `Arc::weak_count` on the live slice drops to 0 after `cache_mem::shrink()`.
        let live_val = ip.eval(&call1("MakeSlice", 1), &Env::default(), &Ctx::NONE).unwrap();
        let Value::Tuple(live_slice) = &live_val else { panic!("expected Tuple slice") };
        ip.set_register(2, live_val.clone());
        assert_eq!(ip.eval(&call0("Clear"), &Env::default(), &Ctx::NONE).unwrap(), Value::TRUE);
        assert!(Arc::weak_count(live_slice) > 0, "PairCache still holds weak ref before shrink");
        assert!(tlx_runtime::cache_mem::shrink(), "shrink must release dead counterpart and orphaned entry");
        assert_eq!(Arc::weak_count(live_slice), 0, "shrink must release all PairCache weak refs once counterpart dies");
        drop(live_val);

        // 4. Live pair (both external DAG and register copy alive): `shrink()` preserves
        //    live entries so `TLCGet` keeps `Arc::ptr_eq` and linear 12-tuple sharing.
        let orig_dag = ip.eval(&call1("BuildDag", 2), &Env::default(), &Ctx::NONE).unwrap();
        ip.set_register(2, orig_dag.clone());
        // Clear any unrelated dead entries from step 3 first, then verify live DAG survives shrink.
        let _ = tlx_runtime::cache_mem::shrink();
        let (live_total, live_dead) = ip.lazy_handles.pair_cache_counts();
        assert!(live_total >= 24 && live_dead == 0, "live DAG pairs must survive shrink (got total={live_total}, dead={live_dead})");

        let loaded_dag = ip.eval(&call0("LoadReg"), &Env::default(), &Ctx::NONE).unwrap();
        let (Value::Tuple(a), Value::Tuple(b)) = (&orig_dag, &loaded_dag) else { panic!("expected Tuple DAG") };
        assert!(Arc::ptr_eq(a, b), "live DAG PairCache entry must preserve Arc::ptr_eq across shrink");

        let weak_ip = Arc::downgrade(&ip);
        drop(orig_dag);
        drop(loaded_dag);
        drop(ip);
        assert_eq!(weak_ip.strong_count(), 0);
    }

    #[test]
    fn deep_captured_env_detaches_beyond_probe_limit_and_shares_frames() {
        use std::sync::atomic::AtomicU8;
        use tlx_sema::hir::{Bound, BoundVars, DefKind, Expr, ExprKind, LocalId, Span};

        use crate::env::{Binding, Lambda, OpVal, Thunk};
        use crate::lazy::LambdaFcn;

        let dir = tlx_testkit::TempDir::new("deep-env-detach");
        let path = dir.write("DeepEnv.tla", &tlx_testkit::module("DeepEnv", "EXTENDS Integers, TLC\nZero == 0\n"));
        let ip = Interp::new(tlx_sema::Program::load(&path, &[]).expect("load"), Default::default()).expect("interp");
        let weak_ip = Arc::downgrade(&ip);
        let zero_def = ip.root_def("Zero").expect("Zero");
        let zero_expr_id = match &ip.prog.defs[zero_def.idx()].kind {
            DefKind::Op(e) => ip.prog.expr_id(e).expect("arena ExprId"),
            _ => panic!("expected Op"),
        };

        let dummy_expr = Expr::new(ExprKind::Num(0), Span::default());
        let dummy_bounds = vec![Bound { vars: BoundVars::Many(vec![LocalId(1)]), set: dummy_expr.clone() }];
        let inner_fcn = Value::LazyFcn(LambdaFcn::new(
            Arc::clone(&ip),
            dummy_bounds.clone(),
            dummy_expr.clone(),
            Value::LazySet(Arc::new(tlx_value::LazySet::Nat)),
            Env::default(),
            &Ctx::NONE,
            false,
        ));

        // 1. Nest a strong LambdaFcn 12 levels deep through alternating
        //    Name, Thunk, and OpVal::Lambda bindings (past depth-8 probe limit).
        let base_shared = Env::default().bind_val(LocalId(10), inner_fcn);
        let mut deep_env = base_shared.clone();
        for i in 0..12u32 {
            let id = LocalId(20 + i);
            let b = match i % 3 {
                0 => Binding::Name(zero_expr_id, deep_env.clone()),
                1 => Binding::Thunk(Arc::new(Thunk { expr: dummy_expr.clone(), env: deep_env.clone(), memo: None })),
                _ => Binding::Op(OpVal::Lambda(Arc::new(Lambda {
                    params: Arc::from([]),
                    body: dummy_expr.clone(),
                    env: deep_env.clone(),
                    effect_cache: AtomicU8::new(0),
                }))),
            };
            deep_env = Env::default().bind(id, b);
        }

        // 2. Also share `base_shared` across two sibling bindings in one Env
        //    and verify `Env::map_values` preserves frame identity sharing.
        let shared_parent = Env::default()
            .bind(LocalId(100), Binding::Name(zero_expr_id, base_shared.clone()))
            .bind(LocalId(101), Binding::Thunk(Arc::new(Thunk { expr: dummy_expr.clone(), env: base_shared, memo: None })));
        let mapped_shared = shared_parent.map_values(&|v| ip.lazy_handles.detach_value(v.clone()));
        let p_name = match mapped_shared.lookup(LocalId(100)) {
            Some(Binding::Name(_, e)) => e.ptr_id(),
            _ => panic!("expected Name binding"),
        };
        let p_thunk = match mapped_shared.lookup(LocalId(101)) {
            Some(Binding::Thunk(t)) => t.env.ptr_id(),
            _ => panic!("expected Thunk binding"),
        };
        assert_eq!(p_name, p_thunk, "Env::map_values must preserve shared frame identity across bindings");
        drop(shared_parent);
        drop(mapped_shared);

        // 3. Wrap `deep_env` in an outer LambdaFcn, store in a register, drop
        //    all external refs, and verify Interp drops to strong_count == 0.
        let outer = Value::LazyFcn(LambdaFcn::new(
            Arc::clone(&ip),
            dummy_bounds,
            dummy_expr,
            Value::LazySet(Arc::new(tlx_value::LazySet::Nat)),
            deep_env,
            &Ctx::NONE,
            false,
        ));
        ip.set_register(2, outer);
        drop(ip);
        assert_eq!(weak_ip.strong_count(), 0, "12-level deep captured env in register must detach completely");
    }
}
