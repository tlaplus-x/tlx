//! Integration tests for non-`Init` pure constant-level operator memoization
//! (`Interp::def_memo` + `Interp::call_def_memo_with` via `code.rs`).

use std::sync::{Arc, RwLock};

use tlx_eval::env::Env;
use tlx_eval::eval::Ctx;
use tlx_eval::{Interp, InterpModel};
use tlx_front::cfg::{parse_cfg, Config};
use tlx_runtime::{cache_mem, explore, Options, Outcome};
use tlx_sema::hir::{DefId, Expr, ExprKind, OpRef, RootSymbol};
use tlx_sema::Program;
use tlx_value::{LazySet, Value};

/// Process-wide `cache_mem::shrink()` advances the shared epoch; non-shrink
/// tests take a read lock (running concurrently) while the shrink test takes
/// the write lock so epoch advances never race sibling hit-count assertions.
static CACHE_MEM_LOCK: RwLock<()> = RwLock::new(());

struct ResetPressure;

impl Drop for ResetPressure {
    fn drop(&mut self) {
        let _ = cache_mem::shrink();
        cache_mem::reset_pressure();
    }
}

fn load_interp(name: &str, body: &str, cfg_src: &str, paranoid: bool) -> (tlx_testkit::TempDir, Arc<Interp>) {
    let dir = tlx_testkit::TempDir::new(name);
    let path = dir.write(&format!("{name}.tla"), &tlx_testkit::module(name, body));
    let prog = Program::load(&path, &[]).unwrap_or_else(|e| panic!("load {name}: {e:?}"));
    let cfg = if cfg_src.is_empty() { Config::default() } else { parse_cfg(cfg_src).unwrap_or_else(|e| panic!("cfg {name}: {e:?}")) };
    let mut ip = Interp::new(prog, cfg).unwrap_or_else(|e| panic!("interp {name}: {e}"));
    Arc::get_mut(&mut ip).expect("unique Interp").set_paranoid(paranoid);
    (dir, ip)
}

fn def_id(ip: &Interp, name: &str) -> DefId {
    match ip.prog.lookup_resolved_root(name) {
        Some(RootSymbol::Def(d)) => d,
        _ => panic!("missing root def {name}"),
    }
}

fn eval_op0(ip: &Arc<Interp>, name: &str, cx: &Ctx<'_>) -> Result<Value, String> {
    let call = Expr::new(ExprKind::Apply { op: OpRef::Def(def_id(ip, name)), args: vec![] }, Default::default());
    ip.eval(&call, &Env::default(), cx).map_err(|e| e.to_string())
}

fn bfs(body: &str, cfg: &str, paranoid: bool) -> (Outcome, u64, u64, Arc<Interp>) {
    let (_dir, ip) = load_interp("BfsMemo", body, cfg, paranoid);
    let model = InterpModel::new(ip.clone()).expect("model");
    let opts = Options { workers: 1, check_deadlock: false, ..Options::default() };
    let res = explore(&model, &opts);
    (res.outcome, res.stats.generated, res.stats.distinct, ip)
}

#[test]
fn state_action_memo_hits_reuses_filterset_and_retains_no_state_arcs() {
    let _shared = CACHE_MEM_LOCK.read().unwrap_or_else(|e| e.into_inner());
    let body = r#"EXTENDS Integers, Sequences, FiniteSets
VARIABLES dom, extra, lazy_var

Automorphisms(S) == {f \in [S -> S] : \A a, b \in S : f[a] = f[b] => a = b}
MkLazy(k) == [i \in Nat |-> i + k]
PermsCount(S) == Cardinality(Automorphisms(S))

\* State-level wrappers (depend on state variable `dom` so they are NOT 0-ary def_const).
CallAuto == Automorphisms(1..dom)
CallLazy == MkLazy(dom)
CallCount == PermsCount(1..dom)
SeedLazy == MkLazy(99)
"#;
    let (_dir, fast) = load_interp("StateMemo", body, "", false);
    let (_dir2, reference) = load_interp("StateMemoRef", body, "", true);
    let d_auto = def_id(&fast, "Automorphisms");
    let d_lazy = def_id(&fast, "MkLazy");
    let d_count = def_id(&fast, "PermsCount");
    assert!(fast.is_memo_def(d_auto));
    assert!(fast.is_memo_def(d_lazy));
    assert!(fast.is_memo_def(d_count));

    // Build state s0 containing a tracked Arc<[Value]> tuple AND an unrelated
    // LazyFcn in `lazy_var` to verify both zero state Arc retention and
    // FilterSet::can_memoize independence from caller state.
    let sentinel_arc: Arc<[Value]> = Arc::from([Value::Int(10), Value::Int(20), Value::Int(30)]);
    let sentinel_weak = Arc::downgrade(&sentinel_arc);
    let unrelated_lazy = eval_op0(&fast, "SeedLazy", &Ctx::NONE).expect("unrelated lazy");
    assert!(matches!(unrelated_lazy, Value::LazyFcn(_)));

    let s0_a = vec![Value::Int(3), Value::Tuple(sentinel_arc), unrelated_lazy.clone()];
    let cx_a = Ctx::state(&s0_a, 1);
    let auto_a = eval_op0(&fast, "CallAuto", &cx_a).expect("auto state a");
    let lazy_a = eval_op0(&fast, "CallLazy", &cx_a).expect("lazy state a");

    // Action context with tracked s1 Arc<[Value]>.
    let s1_arc: Arc<[Value]> = Arc::from([Value::Int(77), Value::Int(88)]);
    let s1_weak = Arc::downgrade(&s1_arc);
    let s1 = vec![Some(Value::Int(3)), Some(Value::Tuple(s1_arc)), Some(Value::Int(1))];
    let cx_act = Ctx::action(&s0_a, &s1, 1);
    let count_act = eval_op0(&fast, "CallCount", &cx_act).expect("count action");
    assert_eq!(count_act, Value::Int(6));

    // Drop s0_a and s1 while cached FilterSet and LazyFcn remain alive in TABLE
    // and in `auto_a` / `lazy_a`: zero state buffers may be retained.
    drop(s0_a);
    drop(s1);
    assert!(sentinel_weak.upgrade().is_none(), "cached FilterSet/LazyFcn must not retain s0 state Arc");
    assert!(s1_weak.upgrade().is_none(), "cached result must not retain s1 state Arc");

    // Second distinct state hits TABLE and shares the exact FilterSet Arc
    // (including its OnceLock enumeration cache).
    let s0_b = vec![Value::Int(3), Value::Int(999), Value::Int(42)];
    let cx_b = Ctx::state(&s0_b, 2);
    let auto_b = eval_op0(&fast, "CallAuto", &cx_b).expect("auto state b");
    let lazy_b = eval_op0(&fast, "CallLazy", &cx_b).expect("lazy state b");
    let count_b = eval_op0(&fast, "CallCount", &cx_b).expect("count state b");
    assert_eq!(count_b, Value::Int(6));

    let (Value::LazySet(a1), Value::LazySet(a2)) = (&auto_a, &auto_b) else {
        panic!("expected LazySet FilterSet");
    };
    assert!(matches!(&**a1, LazySet::Custom(_)));
    assert!(Arc::ptr_eq(a1, a2), "FilterSet must be shared across states via memo");
    let (Value::LazyFcn(l1), Value::LazyFcn(l2)) = (&lazy_a, &lazy_b) else {
        panic!("expected LazyFcn");
    };
    assert!(Arc::ptr_eq(l1, l2), "LazyFcn must be shared across states via memo");

    // Enumerating the FilterSet succeeds (detached Snap has no state LazyFcn).
    let LazySet::Custom(cs) = &**a1 else { unreachable!() };
    let elems = cs.enumerate().expect("finite").expect("enumerable");
    assert_eq!(elems.len(), 6);

    let (auto_lookups, auto_hits) = fast.memo_stats(d_auto);
    assert!(auto_lookups >= 3 && auto_hits >= 2, "expected Automorphisms memo hits, got ({auto_lookups}, {auto_hits})");
    let (count_lookups, count_hits) = fast.memo_stats(d_count);
    assert_eq!((count_lookups, count_hits), (2, 1));

    // TLX_PARANOID=1 bypasses non-const memoization.
    let d_count_ref = def_id(&reference, "PermsCount");
    assert_eq!(eval_op0(&reference, "CallCount", &Ctx::state(&s0_b, 2)).expect("ref"), Value::Int(6));
    assert_eq!(reference.memo_stats(d_count_ref), (0, 0), "TLX_PARANOID=1 must bypass non-const memo");

    // Init context bypasses non-const memoization.
    let (_dir3, fresh_init) = load_interp("InitBypass", body, "", false);
    let d_count_init = def_id(&fresh_init, "PermsCount");
    let init_s1 = vec![Some(Value::Int(3)), Some(Value::Int(1)), Some(Value::Int(2))];
    assert_eq!(eval_op0(&fresh_init, "CallCount", &Ctx::init(&init_s1)).expect("init"), Value::Int(6));
    assert_eq!(fresh_init.memo_stats(d_count_init), (0, 0), "Init context must bypass non-const memo");
}

#[test]
fn witness_preserving_keys_and_keep_lazy_separation() {
    let _shared = CACHE_MEM_LOCK.read().unwrap_or_else(|e| e.into_inner());
    let body = r#"EXTENDS Integers, TLC
VARIABLE x

SetRepr(S) == ToString(S)
DomRepr(f) == ToString(DOMAIN f)
BadApply(f) == f["bad"]
MkFcn(k) == [i \in 1..3 |-> i + k]

\* State-level wrappers reading `x` so calls execute in state context via memo.
TestSetRepr == SetRepr(x)
TestDomRepr == DomRepr(x)
TestBadApply == BadApply(x)
TestMkFcn == MkFcn(x)
"#;
    let (_dir, fast) = load_interp("WitnessFast", body, "", false);
    let (_dir2, reference) = load_interp("WitnessRef", body, "", true);

    let eval_with = |ip: &Arc<Interp>, op: &str, v: Value, keep_lazy: bool| {
        let s0 = vec![v];
        let cx = Ctx::state(&s0, 1).lazy(keep_lazy);
        eval_op0(ip, op, &cx)
    };

    // 1..2 vs {1, 2} must produce distinct entries and match reference oracle.
    let iv_val = Value::Interval(1, 2);
    let es_val = Value::set_from(vec![Value::Int(1), Value::Int(2)]).expect("set");
    let iv_f = eval_with(&fast, "TestSetRepr", iv_val.clone(), false).expect("1..2");
    let es_f = eval_with(&fast, "TestSetRepr", es_val.clone(), false).expect("{1, 2}");
    let iv_r = eval_with(&reference, "TestSetRepr", iv_val.clone(), false).expect("ref 1..2");
    let es_r = eval_with(&reference, "TestSetRepr", es_val.clone(), false).expect("ref {1, 2}");
    assert_eq!(iv_f, iv_r);
    assert_eq!(es_f, es_r);
    assert_ne!(iv_f, es_f, "ToString observes Value::Interval vs Value::Set representation");
    // Repeat hits preserve exact witness separation.
    assert_eq!(eval_with(&fast, "TestSetRepr", iv_val, false).expect("hit 1..2"), iv_f);
    assert_eq!(eval_with(&fast, "TestSetRepr", es_val, false).expect("hit {1, 2}"), es_f);
    assert_eq!(fast.memo_stats(def_id(&fast, "SetRepr")), (4, 2));

    // <<1, 2>> vs [i \in {1, 2} |-> i] must produce distinct entries.
    let tup_val = Value::tuple(vec![Value::Int(1), Value::Int(2)]);
    let enum_fcn_12 =
        Value::Fcn(Arc::from([(Value::Int(1), Value::Int(1)), (Value::Int(2), Value::Int(2))]), tlx_value::FcnDom::Enumerated);
    let td_f = eval_with(&fast, "TestDomRepr", tup_val.clone(), false).expect("tuple dom");
    let ed_f = eval_with(&fast, "TestDomRepr", enum_fcn_12.clone(), false).expect("enum fcn dom");
    let td_r = eval_with(&reference, "TestDomRepr", tup_val.clone(), false).expect("ref tuple dom");
    let ed_r = eval_with(&reference, "TestDomRepr", enum_fcn_12.clone(), false).expect("ref enum fcn dom");
    assert_eq!(td_f, td_r);
    assert_eq!(ed_f, ed_r);
    assert_ne!(td_f, ed_f, "DOMAIN observes Value::Tuple vs FcnDom::Enumerated");
    assert_eq!(eval_with(&fast, "TestDomRepr", tup_val, false).expect("hit tuple"), td_f);
    assert_eq!(eval_with(&fast, "TestDomRepr", enum_fcn_12, false).expect("hit enum"), ed_f);
    assert_eq!(fast.memo_stats(def_id(&fast, "DomRepr")), (4, 2));

    // FcnDom::Interval vs FcnDom::Enumerated on out-of-domain string key:
    // errors are not cached and both witnesses match reference oracle.
    let intv_fcn_23 = Value::Fcn(Arc::from([(Value::Int(2), Value::Int(2)), (Value::Int(3), Value::Int(3))]), tlx_value::FcnDom::Interval);
    let enum_fcn_23 =
        Value::Fcn(Arc::from([(Value::Int(2), Value::Int(2)), (Value::Int(3), Value::Int(3))]), tlx_value::FcnDom::Enumerated);
    let ie_f = eval_with(&fast, "TestBadApply", intv_fcn_23.clone(), false).expect_err("interval err");
    let ee_f = eval_with(&fast, "TestBadApply", enum_fcn_23.clone(), false).expect_err("enum err");
    let ie_r = eval_with(&reference, "TestBadApply", intv_fcn_23, false).expect_err("ref interval err");
    let ee_r = eval_with(&reference, "TestBadApply", enum_fcn_23, false).expect_err("ref enum err");
    assert_eq!(ie_f, ie_r);
    assert_eq!(ee_f, ee_r);
    assert_ne!(ie_f, ee_f, "FcnDom::Interval vs FcnDom::Enumerated produce distinct error messages");

    // KeepLazy = false vs KeepLazy = true must use distinct cache slots.
    let strict_v = eval_with(&fast, "TestMkFcn", Value::Int(5), false).expect("strict fcn");
    let lazy_v = eval_with(&fast, "TestMkFcn", Value::Int(5), true).expect("lazy fcn");
    assert!(matches!(strict_v, Value::Tuple(_)), "strict mode materializes [i \\in 1..3 |-> ...]");
    assert!(matches!(lazy_v, Value::LazyFcn(_)), "KeepLazy mode preserves LazyFcn");
    assert_eq!(eval_with(&fast, "TestMkFcn", Value::Int(5), false).expect("strict hit"), strict_v);
    let lazy_v2 = eval_with(&fast, "TestMkFcn", Value::Int(5), true).expect("lazy hit");
    let (Value::LazyFcn(lf1), Value::LazyFcn(lf2)) = (&lazy_v, &lazy_v2) else { panic!("expected LazyFcn") };
    assert!(Arc::ptr_eq(lf1, lf2), "KeepLazy cache hit must reuse LazyFcn");
    assert_eq!(fast.memo_stats(def_id(&fast, "MkFcn")), (4, 2));
}

#[test]
fn deferred_errors_and_strict_error_non_caching() {
    let body = r#"EXTENDS Integers, TLC, TLCExt
VARIABLE x

UnusedByName(a, err) == a
UseBoth(a, b) == a + b
StrictFail(a, b) == TLCNoOp(a) + b

Init == x = UnusedByName(1, 1 \div 0)
Next == x' = UnusedByName(x, 1 \div 0)
Inv == UnusedByName(x, 1 \div 0) = 1

CallDeferred == UnusedByName(x, 1 \div 0)
CallUseErr == UseBoth(x, 1 \div 0)
CallUseOk == UseBoth(x, 2)
CallStrictErr == StrictFail(1 \div 0, x)
"#;
    let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\n";
    let (v_fast, g_fast, d_fast, ip_fast) = bfs(body, cfg, false);
    let (v_ref, g_ref, d_ref, _ip_ref) = bfs(body, cfg, true);
    assert_eq!(v_fast, Outcome::Ok);
    assert_eq!((v_fast, g_fast, d_fast), (v_ref, g_ref, d_ref));

    // Deferred-error calls never populate TABLE.
    let d_unused = def_id(&ip_fast, "UnusedByName");
    assert_eq!(ip_fast.memo_stats(d_unused), (0, 0));

    // Failing body evaluations are never cached; subsequent valid calls succeed.
    let s0 = vec![Value::Int(1)];
    let cx = Ctx::state(&s0, 1);
    assert!(eval_op0(&ip_fast, "CallUseErr", &cx).is_err());
    assert!(eval_op0(&ip_fast, "CallUseErr", &cx).is_err());
    assert_eq!(eval_op0(&ip_fast, "CallUseOk", &cx).expect("ok"), Value::Int(3));
    assert_eq!(eval_op0(&ip_fast, "CallUseOk", &cx).expect("ok hit"), Value::Int(3));
    assert!(eval_op0(&ip_fast, "CallStrictErr", &cx).is_err());
    assert_eq!(eval_op0(&ip_fast, "CallDeferred", &cx).expect("deferred ok"), Value::Int(1));
}

#[test]
fn strict_effect_and_override_exclusions() {
    // 1. 0-ary constant holding a LazyFcn calling TLCSet must exclude callers
    //    from def_memo so TLCSet runs on every state.
    let eff_body = r#"EXTENDS Integers, TLC
VARIABLE x

C == [i \in Nat |-> TLCSet(1, i)]
ApplyC(k) == C[k]

Init == x = 0 /\ TLCSet(1, 0)
Next == x < 3 /\ ApplyC(x + 1) /\ x' = x + 1
Inv == TLCGet(1) = x
"#;
    let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";
    let (v_fast, g_fast, d_fast, ip_fast) = bfs(eff_body, cfg, false);
    let (v_ref, g_ref, d_ref, _) = bfs(eff_body, cfg, true);
    assert!(!ip_fast.is_memo_def(def_id(&ip_fast, "ApplyC")), "ApplyC reading effectful LazyFcn constant must not be def_memo");
    assert_eq!(v_fast, Outcome::Ok);
    assert_eq!((v_fast, g_fast, d_fast), (v_ref, g_ref, d_ref));

    // 2. .cfg builtin_override pointing to a state-dependent definition must
    //    exclude callers from def_memo and evaluate against live state.
    let ov_body = r#"EXTENDS Integers
VARIABLE x

StateNat == 0..x
InNat(k) == k \in Nat

Init == x = 1
Next == x < 3 /\ x' = x + 1
Inv == InNat(x) /\ ~InNat(x + 1)
"#;
    let ov_cfg = "CONSTANT Nat <- StateNat\nINIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";
    let (v_ov, g_ov, d_ov, ip_ov) = bfs(ov_body, ov_cfg, false);
    let (v_ov_ref, g_ov_ref, d_ov_ref, _) = bfs(ov_body, ov_cfg, true);
    assert!(!ip_ov.is_memo_def(def_id(&ip_ov, "InNat")), "InNat with state-dependent Nat override must not be def_memo");
    assert_eq!(v_ov, Outcome::Ok);
    assert_eq!((v_ov, g_ov, d_ov), (v_ov_ref, g_ov_ref, d_ov_ref));

    // 3. .cfg builtin_override pointing to an effectful definition must
    //    exclude callers from def_memo so side effects execute on every state.
    let eff_ov_body = r#"EXTENDS Integers, TLC
VARIABLE x

EffNat == IF TLCSet(1, TLCGet(1) + 1) THEN 0..5 ELSE {}
InEffNat(k) == k \in Nat

Init == x = 0 /\ TLCSet(1, 0)
Next == x < 3 /\ InEffNat(1) /\ x' = x + 1
Inv == TLCGet(1) = x
"#;
    let eff_ov_cfg = "CONSTANT Nat <- EffNat\nINIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";
    let (v_eo, g_eo, d_eo, ip_eo) = bfs(eff_ov_body, eff_ov_cfg, false);
    let (v_eo_ref, g_eo_ref, d_eo_ref, _) = bfs(eff_ov_body, eff_ov_cfg, true);
    assert!(!ip_eo.is_memo_def(def_id(&ip_eo, "InEffNat")), "InEffNat with effectful Nat override must not be def_memo");
    assert_eq!(v_eo, Outcome::Ok);
    assert_eq!((v_eo, g_eo, d_eo), (v_eo_ref, g_eo_ref, d_eo_ref));

    // 4. Action composition (\cdot) must not be classified as def_memo.
    let comp_body = r#"EXTENDS Integers
VARIABLE x
CompOp(a) == (a = 1) \cdot (a = 1)
"#;
    let (_dir, ip_comp) = load_interp("CompExcl", comp_body, "", false);
    assert!(!ip_comp.is_memo_def(def_id(&ip_comp, "CompOp")));
}

#[test]
fn cache_mem_shrink_evicts_non_const_memo_entries_immediately() {
    let _lock = CACHE_MEM_LOCK.write().unwrap_or_else(|e| e.into_inner());
    let _reset = ResetPressure;
    cache_mem::reset_pressure();
    let _ = cache_mem::shrink();
    cache_mem::reset_pressure();

    let body = r#"EXTENDS Integers, FiniteSets
VARIABLE n
Automorphisms(S) == {f \in [S -> S] : \A a, b \in S : f[a] = f[b] => a = b}
CallAuto == Automorphisms(1..n)
"#;
    let (_dir, ip) = load_interp("ShrinkMemo", body, "", false);
    let d_auto = def_id(&ip, "Automorphisms");
    let s0 = vec![Value::Int(3)];
    let cx = Ctx::state(&s0, 1);

    let a1 = eval_op0(&ip, "CallAuto", &cx).expect("first");
    let a2 = eval_op0(&ip, "CallAuto", &cx).expect("hit");
    let (Value::LazySet(p1), Value::LazySet(p2)) = (&a1, &a2) else { panic!("expected LazySet") };
    assert!(Arc::ptr_eq(p1, p2));
    assert!(ip.memo_entry_count() > 0);
    assert!(cache_mem::has_populated());

    assert!(cache_mem::shrink());
    let a3 = eval_op0(&ip, "CallAuto", &cx).expect("post-shrink");
    let Value::LazySet(p3) = &a3 else { panic!("expected LazySet") };
    assert!(!Arc::ptr_eq(p1, p3), "cache_mem::shrink must evict cached FilterSet immediately");
    assert_eq!(ip.memo_stats(d_auto), (3, 1));
}

#[test]
fn syntactic_perturbation_and_paranoid_bfs_invariance() {
    let _shared = CACHE_MEM_LOCK.read().unwrap_or_else(|e| e.into_inner());
    // Exercises 1-arg, 2-arg, 3-arg, 5-arg (> MEMO_INLINE), reordered params,
    // 0..(n-1) vs 1..n domains, wrapper indirection, and FilterSet/permutation
    // folds across full BFS in both normal and TLX_PARANOID=1 modes.
    let body = r#"EXTENDS Integers, Sequences, FiniteSets
VARIABLES seq, tag

Automorphisms(S) == {f \in [S -> S] : \A a, b \in S : f[a] = f[b] => a = b}
PermsOne(s) == { [i \in 1..Len(s) |-> s[p[i]]] : p \in Automorphisms(1..Len(s)) }
PermsZero(s) == { [i \in 0..(Len(s) - 1) |-> s[p[i] + 1]] : p \in Automorphisms(0..(Len(s) - 1)) }

Mix3(a, b, c) == {x + a : x \in {b, c}} \cup {b + c}
Mix3Perm(c, a, b) == {x + a : x \in {b, c}} \cup {b + c}
WrapMix(a, b, c, t) == IF t >= 0 THEN Mix3(a, b, c) ELSE {}
Sum5(a, b, c, d, e) == a + b + c + d + e

Init == seq \in {<<1, 2, 3>>, <<2, 1, 3>>} /\ tag \in {0, 1}
Next ==
    /\ tag < 2
    /\ \E p \in PermsOne(seq) :
        /\ seq' = p
        /\ tag' = tag + 1
Inv ==
    /\ seq \in PermsOne(<<1, 2, 3>>)
    /\ Cardinality(PermsOne(seq)) = Cardinality(PermsZero(seq))
    /\ WrapMix(seq[1], seq[2], seq[3], tag) = Mix3Perm(seq[3], seq[1], seq[2])
    /\ WrapMix(seq[1], seq[2], seq[3], 0) = Mix3Perm(seq[3], seq[1], seq[2])
    /\ Sum5(seq[1], seq[2], seq[3], 0, 1) = 7
"#;
    let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";
    let (v_fast, g_fast, d_fast, ip_fast) = bfs(body, cfg, false);
    let (v_ref, g_ref, d_ref, ip_ref) = bfs(body, cfg, true);
    assert_eq!(v_fast, Outcome::Ok);
    assert_eq!((v_fast, g_fast, d_fast), (v_ref, g_ref, d_ref));
    assert!(d_fast >= 10, "non-trivial state space expected, got {d_fast}");

    for name in ["Automorphisms", "PermsOne", "PermsZero", "Mix3", "Mix3Perm", "WrapMix", "Sum5"] {
        let df = def_id(&ip_fast, name);
        let dr = def_id(&ip_ref, name);
        let (lookups, hits) = ip_fast.memo_stats(df);
        assert!(hits > 0, "expected memo hits for {name}, got ({lookups}, {hits})");
        assert_eq!(ip_ref.memo_stats(dr), (0, 0), "paranoid mode must not memoize {name} in non-const contexts");
    }
}

#[test]
fn higher_order_callers_memoize_pure_folds_chains_and_predicates() {
    let _shared = CACHE_MEM_LOCK.read().unwrap_or_else(|e| e.into_inner());
    let body = r#"EXTENDS Integers, Sequences, FiniteSets, Functions
CONSTANT PureBinOp(_, _)
VARIABLES ops, step

AddPair(a, b) == a + b

\* Recursive LET set fold (Util!ReduceSet pattern).
ReduceSet(op(_, _), set, acc) ==
    LET f[s \in SUBSET set] ==
        IF s = {} THEN acc
        ELSE LET x == CHOOSE x \in s : TRUE
             IN op(x, f[s \ {x}])
    IN f[set]

\* Multi-level higher-order chain: OuterHO -> MidHO -> ReduceSet.
MidHO(op(_, _), s, base) == ReduceSet(op, s, base)
OuterHO(op(_, _), s, base) == MidHO(op, s, base)

\* Sequence fold (Util!ReduceSeq pattern).
ReduceSeq(op(_, _), seq, acc) ==
    LET f[i \in 0..Len(seq)] ==
        IF i = 0 THEN acc
        ELSE op(seq[i], f[i - 1])
    IN f[Len(seq)]

\* Predicate combinator (ClientCentric!satisfyIsolationLevel pattern).
CT_SI(init, tx) == init <= tx
SatisfyIsolation(init, txs, commitTest(_, _)) ==
    \A tx \in txs : commitTest(init, tx)

\* First-order constant-level callers of higher-order helpers.
FoldFunSum(f) == FoldFunction(LAMBDA a, b : a + b, 0, f)
IntersectSets(S) ==
    IF S = {} THEN {}
    ELSE LET first == CHOOSE x \in S : TRUE
         IN ReduceSet(\intersect, S \ {first}, first)
UnionSets(S) == ReduceSet(\cup, S, {})
ChainSum(S) == OuterHO(+, S, 0)
CfgOpSum(S) == ReduceSet(PureBinOp, S, 0)
SeqEffects(init, seq) == ReduceSeq(LAMBDA o, acc : acc + o, seq, init)
SnapshotIsolation(init, txs) == SatisfyIsolation(init, txs, CT_SI)

Init ==
    /\ ops \in {[k \in {1, 2} |-> v] : v \in {1, 2}}
    /\ step \in {0, 1}
Next ==
    /\ step < 2
    /\ ops' = [k \in {1, 2} |-> IF k = 1 THEN ops[2] ELSE ops[1]]
    /\ step' = step + 1
Inv ==
    /\ FoldFunSum(ops) = ops[1] + ops[2]
    /\ IntersectSets({{ops[1], 3}, {3, ops[1] + 1}}) = {3}
    /\ UnionSets({{ops[1]}, {ops[2]}}) = Range(ops)
    /\ ChainSum(Range(ops)) = CfgOpSum(Range(ops))
    /\ SeqEffects(0, <<ops[1], ops[2]>>) = FoldFunSum(ops)
    /\ SnapshotIsolation(1, Range(ops))
"#;
    let cfg = "CONSTANT PureBinOp <- AddPair\nINIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";
    let (v_fast, g_fast, d_fast, ip_fast) = bfs(body, cfg, false);
    let (v_ref, g_ref, d_ref, ip_ref) = bfs(body, cfg, true);
    assert_eq!(v_fast, Outcome::Ok);
    assert_eq!((v_fast, g_fast, d_fast), (v_ref, g_ref, d_ref));
    assert!(d_fast >= 4, "non-trivial state space expected, got {d_fast}");

    for ho in ["ReduceSet", "MidHO", "OuterHO", "ReduceSeq", "SatisfyIsolation"] {
        assert!(!ip_fast.is_memo_def(def_id(&ip_fast, ho)), "higher-order def {ho} must not be def_memo");
    }
    for pure in ["FoldFunSum", "IntersectSets", "UnionSets", "ChainSum", "CfgOpSum", "SeqEffects", "SnapshotIsolation"] {
        let df = def_id(&ip_fast, pure);
        let dr = def_id(&ip_ref, pure);
        assert!(ip_fast.is_memo_def(df), "first-order pure HO caller {pure} should be def_memo");
        let (lookups, hits) = ip_fast.memo_stats(df);
        assert!(hits > 0, "expected memo hits for {pure}, got ({lookups}, {hits})");
        assert_eq!(ip_ref.memo_stats(dr), (0, 0), "paranoid mode must bypass non-const memo for {pure}");
    }
}

#[test]
fn higher_order_effect_and_capture_exclusions() {
    // 1. Effectful LAMBDA, effectful named OpArg, transitive 0-ary def_const
    //    LazyFcn effect, multi-level HO chain, and LET capturing outer op(_)
    //    must all stay def_memo == false and preserve exact side-effect counts.
    let eff_body = r#"EXTENDS Integers, Functions, TLC
VARIABLES x

ApplyHO(op(_), v) == op(v)
ChainHO(op(_), v) == ApplyHO(op, v)
LetCaptureHO(op(_), v) ==
    LET Inner(u) == op(u)
    IN Inner(v)

Bump(u) == IF TLCSet(1, TLCGet(1) + 1) THEN u ELSE 0
LazyConst == [i \in Nat |-> IF TLCSet(2, TLCGet(2) + 1) THEN i ELSE 0]
ReadLazyConst(u) == LazyConst[u]

CallFoldEff(f) == FoldFunction(LAMBDA a, b : IF TLCSet(3, TLCGet(3) + 1) THEN a + b ELSE 0, 0, f)
CallNamedEff(v) == ChainHO(Bump, v)
CallLazyConstEff(v) == ApplyHO(ReadLazyConst, v)
CallLetCapEff(v) == LetCaptureHO(Bump, v)
CallStateLambda(v) == ApplyHO(LAMBDA u : u + x, v)

Init ==
    /\ x = 0
    /\ TLCSet(1, 0) /\ TLCSet(2, 0) /\ TLCSet(3, 0)
Next ==
    /\ x < 3
    /\ CallNamedEff(1) = 1
    /\ CallLetCapEff(1) = 1
    /\ CallLazyConstEff(1) = 1
    /\ CallFoldEff(<<1>>) = 1
    /\ CallStateLambda(1) = x + 1
    /\ x' = x + 1
Inv ==
    /\ TLCGet(1) = 2 * x
    /\ TLCGet(2) = x
    /\ TLCGet(3) = x
"#;
    let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";
    let (v_fast, g_fast, d_fast, ip_fast) = bfs(eff_body, cfg, false);
    let (v_ref, g_ref, d_ref, _) = bfs(eff_body, cfg, true);
    assert_eq!(v_fast, Outcome::Ok);
    assert_eq!((v_fast, g_fast, d_fast), (v_ref, g_ref, d_ref));

    for name in
        ["ApplyHO", "ChainHO", "LetCaptureHO", "CallFoldEff", "CallNamedEff", "CallLazyConstEff", "CallLetCapEff", "CallStateLambda"]
    {
        assert!(!ip_fast.is_memo_def(def_id(&ip_fast, name)), "{name} must not be def_memo");
    }
    // Every LET definition (including `Inner` capturing `op(_)` inside
    // `LetCaptureHO`) must have def_memo == false.
    let inner_ids: Vec<DefId> =
        ip_fast.prog.defs.iter().enumerate().filter(|(_, d)| &*d.name == "Inner").map(|(i, _)| DefId(i as u32)).collect();
    assert!(!inner_ids.is_empty(), "expected LET def Inner");
    for d in inner_ids {
        assert!(!ip_fast.is_memo_def(d), "LET def Inner capturing op(_) must not be def_memo");
    }

    // 2. .cfg CONSTANT Op <- EffectfulHelper, CONSTANT RandOp <- RandomElement,
    //    and .cfg builtin overrides on FoldFunction and Nat inside HO LAMBDA.
    let cfg_body = r#"EXTENDS Integers, Functions, TLC
CONSTANT CfgOp(_), RandOp(_)
VARIABLE x

ApplyHO(op(_), v) == op(v)
EffHelper(v) == IF TLCSet(1, TLCGet(1) + 1) THEN v ELSE 0
EffFold(op(_, _), base, fun) == IF TLCSet(2, TLCGet(2) + 1) THEN base ELSE base
EffNat == IF TLCSet(3, TLCGet(3) + 1) THEN 0..5 ELSE {}

CallCfgEff(v) == ApplyHO(CfgOp, v)
CallCfgRand(S) == ApplyHO(RandOp, S)
CallOverriddenFold(f) == FoldFunction(LAMBDA a, b : a + b, 0, f)
CallOverriddenNat(k) == ApplyHO(LAMBDA u : u \in Nat, k)

Init == x = 0 /\ TLCSet(1, 0) /\ TLCSet(2, 0) /\ TLCSet(3, 0)
Next ==
    /\ x < 3
    /\ CallCfgEff(1) = 1
    /\ CallCfgRand({1}) = 1
    /\ CallOverriddenFold(<<1>>) = 0
    /\ CallOverriddenNat(1)
    /\ x' = x + 1
Inv == TLCGet(1) = x /\ TLCGet(2) = x /\ TLCGet(3) = x
"#;
    let cfg_ov = "\
CONSTANT CfgOp <- EffHelper
CONSTANT RandOp <- RandomElement
CONSTANT FoldFunction <- EffFold
CONSTANT Nat <- EffNat
INIT Init
NEXT Next
INVARIANT Inv
CHECK_DEADLOCK FALSE
";
    let (v_cfg, g_cfg, d_cfg, ip_cfg) = bfs(cfg_body, cfg_ov, false);
    let (v_cfg_ref, g_cfg_ref, d_cfg_ref, _) = bfs(cfg_body, cfg_ov, true);
    assert_eq!(v_cfg, Outcome::Ok);
    assert_eq!((v_cfg, g_cfg, d_cfg), (v_cfg_ref, g_cfg_ref, d_cfg_ref));
    for name in ["CallCfgEff", "CallCfgRand", "CallOverriddenFold", "CallOverriddenNat"] {
        assert!(!ip_cfg.is_memo_def(def_id(&ip_cfg, name)), "{name} must not be def_memo");
    }
}

#[test]
fn higher_order_memo_preserves_by_name_for_effectful_actuals_and_memoizes_safe_actuals() {
    let _shared = CACHE_MEM_LOCK.read().unwrap_or_else(|e| e.into_inner());
    // 1. Exact TLC regression: `UseIf(x # 0, TLCSet(1, 99))` must not evaluate
    //    the unused effectful actual; TLC passes with 2 distinct states
    //    (x = 0 -> x = 1, register 1 untouched at 0). Safe actuals to the same
    //    operator in the same effectful spec must still memoize and hit.
    let probe_body = r#"EXTENDS Integers, TLC
VARIABLE x
ApplyHO(op(_), v) == op(v)
UseIf(b, a) == IF b THEN ApplyHO(LAMBDA y : y, a) ELSE TRUE
Init == x = 0
Next ==
    /\ x = 0
    /\ TLCSet(1, 0)
    /\ x' = IF UseIf(x # 0, TLCSet(1, 99)) THEN TLCGet(1) + 1 ELSE 2
Inv == x <= 1
SafeCall == UseIf(TRUE, x + 1)
UnusedErr == UseIf(FALSE, 1 \div 0)
UnusedEff == UseIf(FALSE, TLCSet(1, 99))
ReadReg == TLCGet(1)
"#;
    let probe_cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";
    let (v_fast, g_fast, d_fast, ip_fast) = bfs(probe_body, probe_cfg, false);
    let (v_ref, g_ref, d_ref, ip_ref) = bfs(probe_body, probe_cfg, true);
    assert_eq!(v_fast, Outcome::Ok, "TLC passes Probe with x = 0 -> x = 1");
    assert_eq!((g_fast, d_fast), (2, 2));
    assert_eq!((v_fast, g_fast, d_fast), (v_ref, g_ref, d_ref));

    let d_use_if = def_id(&ip_fast, "UseIf");
    assert!(ip_fast.is_memo_def(d_use_if), "UseIf should remain def_memo for safe actuals");
    assert!(ip_fast.is_action_level(d_use_if), "UseIf must preserve def_by_name for effectful actuals");
    assert_eq!(ip_ref.memo_stats(def_id(&ip_ref, "UseIf")), (0, 0));

    // Safe actuals to `UseIf` memoize and hit across states even when
    // `program_has_effects` is true, while unused erroring actuals defer cleanly.
    let s0 = vec![Value::Int(0)];
    let cx = Ctx::state(&s0, 1);
    assert_eq!(eval_op0(&ip_fast, "SafeCall", &cx).expect("safe 1"), Value::Int(1));
    assert_eq!(eval_op0(&ip_fast, "SafeCall", &cx).expect("safe 2"), Value::Int(1));
    assert_eq!(ip_fast.memo_stats(d_use_if), (2, 1));
    assert_eq!(eval_op0(&ip_fast, "UnusedErr", &cx).expect("unused err"), Value::Bool(true));

    // Probation fallthrough: after >= 1024 misses disable memoization for
    // `UseIf`, unused effectful actuals must still stay by-name and leave reg 1 at 0.
    for i in 1..=1030 {
        let si = vec![Value::Int(i)];
        assert_eq!(eval_op0(&ip_fast, "SafeCall", &Ctx::state(&si, 1)).expect("miss"), Value::Int(i + 1));
    }
    let reg_before = eval_op0(&ip_fast, "ReadReg", &cx).expect("reg before");
    assert_eq!(eval_op0(&ip_fast, "UnusedEff", &cx).expect("unused eff post-probation"), Value::Bool(true));
    assert_eq!(eval_op0(&ip_fast, "ReadReg", &cx).expect("reg after"), reg_before);

    // 2. Constant context (ASSUME), repeated-use effectful actual, def_const
    //    LazyFcn actual, and state-held LazyFcn actual must all preserve
    //    by-name semantics without spurious writes.
    let lazy_and_assume_body = r#"EXTENDS Integers, TLC
VARIABLE x
ApplyHO(op(_), v) == op(v)
UseIf(b, a) == IF b THEN ApplyHO(LAMBDA y : y, a) ELSE TRUE
UseTwice(a) == ApplyHO(LAMBDA y : y, a) /\ ApplyHO(LAMBDA y : y, a)
C == [i \in Nat |-> TLCSet(1, 99)]

ASSUME TLCSet(1, 0) /\ UseIf(FALSE, TLCSet(1, 99)) /\ TLCGet(1) = 0

Init == x = 0
Next ==
    /\ x = 0
    /\ TLCSet(1, 0)
    /\ TLCSet(2, 0)
    /\ UseIf(x # 0, C[1])
    /\ UseTwice(TLCSet(2, TLCGet(2) + 1))
    /\ x' = IF TLCGet(1) = 0 /\ TLCGet(2) = 2 THEN 1 ELSE 100
Inv == x <= 1
"#;
    let (v_la, g_la, d_la, ip_la) = bfs(lazy_and_assume_body, probe_cfg, false);
    let (v_la_ref, g_la_ref, d_la_ref, ip_la_ref) = bfs(lazy_and_assume_body, probe_cfg, true);
    InterpModel::new(ip_la.clone()).expect("model").check_assumes().expect("ASSUME must preserve by-name");
    InterpModel::new(ip_la_ref).expect("model").check_assumes().expect("paranoid ASSUME must preserve by-name");
    assert_eq!(v_la, Outcome::Ok, "def_const LazyFcn, ASSUME, and UseTwice must preserve by-name");
    assert_eq!((g_la, d_la), (2, 2));
    assert_eq!((v_la, g_la, d_la), (v_la_ref, g_la_ref, d_la_ref));
    assert!(ip_la.is_memo_def(def_id(&ip_la, "UseIf")));
    assert!(ip_la.is_memo_def(def_id(&ip_la, "UseTwice")));

    // State-held LazyFcn wrapping TLCSet(1, 99) passed as an unused actual
    // must bypass memoization and leave register 1 untouched.
    let state_lazy_body = r#"EXTENDS Integers, TLC
VARIABLES x, f
ApplyHO(op(_), v) == op(v)
UseIf(b, a) == IF b THEN ApplyHO(LAMBDA y : y, a) ELSE TRUE
MkEffLazy == [i \in Nat |-> TLCSet(1, 99)]
ResetReg == TLCSet(1, 0)
CallStateLazy == UseIf(x # 0, f[1])
ReadReg == TLCGet(1)
"#;
    let (_dir_sl, ip_sl) = load_interp("StateLazyActual", state_lazy_body, "", false);
    let eff_lazy = eval_op0(&ip_sl, "MkEffLazy", &Ctx::NONE).expect("lazy fcn");
    assert!(matches!(eff_lazy, Value::LazyFcn(_)));
    let s_lazy = vec![Value::Int(0), eff_lazy];
    let cx_sl = Ctx::state(&s_lazy, 1);
    assert_eq!(eval_op0(&ip_sl, "ResetReg", &cx_sl).expect("reset"), Value::Bool(true));
    assert_eq!(eval_op0(&ip_sl, "CallStateLazy", &cx_sl).expect("call"), Value::Bool(true));
    assert_eq!(eval_op0(&ip_sl, "ReadReg", &cx_sl).expect("reg"), Value::Int(0));
}

#[test]
fn higher_order_memo_guards_captured_let_and_ho_aliases() {
    let _shared = CACHE_MEM_LOCK.read().unwrap_or_else(|e| e.into_inner());
    // 1. Exact TLC regression (`Captured.tla`): a LET alias capturing an
    //    unevaluated effectful actual must bypass memoization at the inner
    //    `UseIf(b, payload)` call so TLC's verdict (Ok, 2 distinct states,
    //    x = 0 -> x = 1) is preserved.
    let captured_body = r#"EXTENDS Integers, TLC
VARIABLE x
ApplyHO(op(_), v) == op(v)
UseIf(b, a) == IF b THEN ApplyHO(LAMBDA y : y, a) ELSE TRUE
Guard(b, a) == LET payload == a IN UseIf(b, payload)
Init == x = 0
Next ==
    /\ x = 0
    /\ TLCSet(1, 0)
    /\ x' = IF Guard(x # 0, TLCSet(1, 99)) THEN TLCGet(1) + 1 ELSE 2
Inv == x <= 1
SafeGuard == Guard(TRUE, x + 1)
"#;
    let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";
    let (v_fast, g_fast, d_fast, ip_fast) = bfs(captured_body, cfg, false);
    let (v_ref, g_ref, d_ref, ip_ref) = bfs(captured_body, cfg, true);
    assert_eq!(v_fast, Outcome::Ok, "TLC passes Captured with x = 0 -> x = 1");
    assert_eq!((g_fast, d_fast), (2, 2));
    assert_eq!((v_fast, g_fast, d_fast), (v_ref, g_ref, d_ref));
    let d_guard = def_id(&ip_fast, "Guard");
    assert!(ip_fast.is_memo_def(d_guard));
    assert!(ip_fast.is_memo_def(def_id(&ip_fast, "UseIf")));
    assert_eq!(ip_ref.memo_stats(def_id(&ip_ref, "Guard")), (0, 0));

    // Safe actuals through `Guard` still memoize and hit across states.
    let s0 = vec![Value::Int(0)];
    let cx = Ctx::state(&s0, 1);
    assert_eq!(eval_op0(&ip_fast, "SafeGuard", &cx).expect("safe 1"), Value::Int(1));
    assert_eq!(eval_op0(&ip_fast, "SafeGuard", &cx).expect("safe 2"), Value::Int(1));
    assert_eq!(ip_fast.memo_stats(d_guard), (2, 1));

    // 2. Nested/parameterized LET aliases, LET OpArg passed to a HO helper,
    //    outer HO parameter captured by a LET, and ASSUME constant context.
    let nested_let_body = r#"EXTENDS Integers, TLC
VARIABLE x
ApplyHO(op(_), v) == op(v)
UseIf(b, a) == IF b THEN ApplyHO(LAMBDA y : y, a) ELSE TRUE
GuardNested(b, a) ==
    LET p1 == a
        F(u) == IF u = 1 THEN p1 ELSE 0
        p2 == ApplyHO(F, 1)
    IN UseIf(b, p2)
GuardHO(op(_), b) ==
    LET payload == op(1)
    IN UseIf(b, payload)

ASSUME TLCSet(1, 0) /\ GuardNested(FALSE, TLCSet(1, 99)) /\ TLCGet(1) = 0

Init == x = 0
Next ==
    /\ x = 0
    /\ TLCSet(1, 0)
    /\ GuardNested(x # 0, TLCSet(1, 99))
    /\ GuardHO(LAMBDA u : TLCSet(1, 99), x # 0)
    /\ x' = TLCGet(1) + 1
Inv == x <= 1
"#;
    let (v_nl, g_nl, d_nl, ip_nl) = bfs(nested_let_body, cfg, false);
    let (v_nl_ref, g_nl_ref, d_nl_ref, ip_nl_ref) = bfs(nested_let_body, cfg, true);
    InterpModel::new(ip_nl).expect("model").check_assumes().expect("ASSUME must preserve by-name through LET");
    InterpModel::new(ip_nl_ref).expect("model").check_assumes().expect("paranoid ASSUME must pass");
    assert_eq!(v_nl, Outcome::Ok);
    assert_eq!((g_nl, d_nl), (2, 2));
    assert_eq!((v_nl, g_nl, d_nl), (v_nl_ref, g_nl_ref, d_nl_ref));
}

#[test]
fn higher_order_memo_preserves_by_name_for_guarded_recursive_actuals() {
    let _shared = CACHE_MEM_LOCK.read().unwrap_or_else(|e| e.into_inner());
    // 1. Exact TLC regression (`Guarded.tla`): in an effect-free spec,
    //    `Count(n) == When(n > 0, Count(n - 1))` must not force `Count(-1)`
    //    when building a memo key for `When`. TLC and TLX_PARANOID=1 pass with
    //    2 generated states and 1 distinct state, while non-recursive calls to
    //    `Count` and `When` still memoize and hit.
    let guarded_body = r#"EXTENDS Integers
VARIABLE x
Apply(op(_), v) == op(v)
When(b, v) == IF b THEN Apply(LAMBDA y : y + 1, v) ELSE 0
RECURSIVE Count(_)
Count(n) == When(n > 0, Count(n - 1))
ASSUME Count(2) = 2
Init == x = 2
Next == x' = x
Inv == Count(x) = x
SafeWhen == When(TRUE, x)
"#;
    let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";
    let (v_fast, g_fast, d_fast, ip_fast) = bfs(guarded_body, cfg, false);
    let (v_ref, g_ref, d_ref, ip_ref) = bfs(guarded_body, cfg, true);
    InterpModel::new(ip_fast.clone()).expect("model").check_assumes().expect("ASSUME Count(2) = 2");
    InterpModel::new(ip_ref).expect("model").check_assumes().expect("paranoid ASSUME Count(2) = 2");
    assert_eq!(v_fast, Outcome::Ok, "TLC passes Guarded with Count(2) = 2");
    assert_eq!((g_fast, d_fast), (2, 1));
    assert_eq!((v_fast, g_fast, d_fast), (v_ref, g_ref, d_ref));

    let d_count = def_id(&ip_fast, "Count");
    let d_when = def_id(&ip_fast, "When");
    assert!(ip_fast.is_memo_def(d_count));
    assert!(ip_fast.is_memo_def(d_when));
    let s0 = vec![Value::Int(2)];
    let cx = Ctx::state(&s0, 1);
    assert_eq!(eval_op0(&ip_fast, "SafeWhen", &cx).expect("safe when 1"), Value::Int(3));
    assert_eq!(eval_op0(&ip_fast, "SafeWhen", &cx).expect("safe when 2"), Value::Int(3));
    assert_eq!(ip_fast.memo_stats(d_when), (2, 1));

    // 2. Guarded recursion routed through a LET alias and a recursive function
    //    must likewise bypass eager memo-key evaluation at the false branch.
    let let_rec_body = r#"EXTENDS Integers
VARIABLE x
Apply(op(_), v) == op(v)
When(b, v) == IF b THEN Apply(LAMBDA y : y + 1, v) ELSE 0
Guard(b, a) == LET payload == a IN When(b, payload)
RECURSIVE CountLet(_)
CountLet(n) == Guard(n > 0, CountLet(n - 1))
RecFn[n \in Int] == IF n <= 0 THEN 0 ELSE RecFn[n - 1] + 1
Init == x = 2
Next == x' = x
Inv == CountLet(x) = x /\ When(FALSE, RecFn[-1]) = 0
"#;
    let (v_lr, g_lr, d_lr, _) = bfs(let_rec_body, cfg, false);
    let (v_lr_ref, g_lr_ref, d_lr_ref, _) = bfs(let_rec_body, cfg, true);
    assert_eq!(v_lr, Outcome::Ok);
    assert_eq!((g_lr, d_lr), (2, 1));
    assert_eq!((v_lr, g_lr, d_lr), (v_lr_ref, g_lr_ref, d_lr_ref));
}

#[test]
fn higher_order_memo_skips_expensive_unused_actuals_and_keeps_range_memoized() {
    let _shared = CACHE_MEM_LOCK.read().unwrap_or_else(|e| e.into_inner());
    // 1. Exact TLC regression (`Quorum.tla`): `HasQuorum(votes)` searches
    //    `SUBSET (1..30)` (2^30 subsets) behind a false guard. Memo key
    //    construction must stay by-name so `HasQuorum` is evaluated 0 times
    //    and TLC's verdict (Ok, 2 generated, 1 distinct) completes immediately,
    //    while cheap actuals to `CheckIf` still memoize and hit.
    let quorum_body = r#"EXTENDS Naturals, FiniteSets
VARIABLE votes
Apply(op(_), v) == op(v)
CheckIf(ready, test) == IF ready THEN Apply(LAMBDA b : b, test) ELSE TRUE
HasQuorum(v) == \E q \in SUBSET (1..30) : Cardinality(q) > 15 /\ q \subseteq v
Guard(ready, test) == LET p == test IN CheckIf(ready, p)
Init == votes = {1}
Next == UNCHANGED votes
Inv ==
    /\ CheckIf(Cardinality(votes) > 15, HasQuorum(votes))
    /\ Guard(Cardinality(votes) > 15, HasQuorum(votes))
    /\ CheckIf(FALSE, {q \in SUBSET (1..30) : Cardinality(q) > 15} # {})
    /\ CheckIf(FALSE, (CHOOSE x \in 1..1000000 : x = 999999) = 0)
SafeCheck == CheckIf(Cardinality(votes) > 15, votes = {})
"#;
    let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";
    let (v_fast, g_fast, d_fast, ip_fast) = bfs(quorum_body, cfg, false);
    let (v_ref, g_ref, d_ref, ip_ref) = bfs(quorum_body, cfg, true);
    assert_eq!(v_fast, Outcome::Ok, "TLC passes Quorum without enumerating SUBSET (1..30)");
    assert_eq!((g_fast, d_fast), (2, 1));
    assert_eq!((v_fast, g_fast, d_fast), (v_ref, g_ref, d_ref));

    let d_check_if = def_id(&ip_fast, "CheckIf");
    let d_has_quorum = def_id(&ip_fast, "HasQuorum");
    assert!(ip_fast.is_memo_def(d_check_if));
    assert!(ip_fast.is_memo_def(d_has_quorum));
    // `HasQuorum` is itself `def_memo`: any eager evaluation would record a
    // lookup, so `(0, 0)` proves the skipped helper ran zero times.
    assert_eq!(ip_fast.memo_stats(d_has_quorum), (0, 0), "skipped HasQuorum helper must never be evaluated");
    assert_eq!(ip_ref.memo_stats(def_id(&ip_ref, "HasQuorum")), (0, 0));

    // Safe cheap actuals to `CheckIf` still memoize and hit across calls.
    let s0 = vec![Value::set_from(vec![Value::Int(1)]).expect("votes")];
    let cx = Ctx::state(&s0, 1);
    assert_eq!(eval_op0(&ip_fast, "SafeCheck", &cx).expect("safe 1"), Value::Bool(true));
    assert_eq!(eval_op0(&ip_fast, "SafeCheck", &cx).expect("safe 2"), Value::Bool(true));
    assert_eq!(ip_fast.memo_stats(d_check_if), (2, 1));

    // 2. Exact TLC regression (`Remaining20.tla`): a cached 0-ary `def_const`
    //    holding a symbolic `LazySet::Subset` (direct, nested in a tuple/record,
    //    forwarded via a value parameter, or stored in a state variable) or a
    //    large interval must not pass the cheap-actual shortcut and force set
    //    enumeration behind a false guard.
    let remaining_body = r#"EXTENDS Naturals, FiniteSets
VARIABLES ruledOut, box
Candidates == SUBSET (1..20)
NestedTuple == <<SUBSET (1..20)>>
NestedRec == [c |-> SUBSET (1..20)]
BigInterval == 1..1000000
Apply(op(_), v) == op(v)
CheckIf(ready, test) == IF ready THEN Apply(LAMBDA b : b, test) ELSE TRUE
Forward(s) == CheckIf(ruledOut # {}, Cardinality(s \ ruledOut) > 0)
Init == ruledOut = {} /\ box = <<SUBSET (1..20)>>
Next == UNCHANGED <<ruledOut, box>>
Inv ==
    /\ CheckIf(ruledOut # {}, Cardinality(Candidates \ ruledOut) > 0)
    /\ CheckIf(ruledOut # {}, Cardinality(NestedTuple[1] \ ruledOut) > 0)
    /\ CheckIf(ruledOut # {}, Cardinality(NestedRec.c \ ruledOut) > 0)
    /\ Forward(Candidates)
    /\ CheckIf(ruledOut # {}, Cardinality(box[1] \ ruledOut) > 0)
    /\ CheckIf(ruledOut # {}, Cardinality(BigInterval \ ruledOut) > 0)
    /\ CheckIf(ruledOut # {}, Cardinality((1..1000000) \ ruledOut) > 0)
"#;
    let (v_rem, g_rem, d_rem, ip_rem) = bfs(remaining_body, cfg, false);
    let (v_rem_ref, g_rem_ref, d_rem_ref, _) = bfs(remaining_body, cfg, true);
    assert_eq!(v_rem, Outcome::Ok, "TLC passes Remaining20 without enumerating Candidates \\ ruledOut");
    assert_eq!((g_rem, d_rem), (2, 1));
    assert_eq!((v_rem, g_rem, d_rem), (v_rem_ref, g_rem_ref, d_rem_ref));
    // Every `CheckIf` call in `Inv` passes a lazy/oversized set and must bypass
    // memo key construction (`(0, 0)` lookups/hits), proving none of the 2^20
    // powersets or 10^6 intervals were forced.
    assert_eq!(
        ip_rem.memo_stats(def_id(&ip_rem, "CheckIf")),
        (0, 0),
        "cached LazySet / large-interval actuals must bypass memo key construction"
    );

    // 3. Exact TLC regression (`StateAlias.tla`): a module-level state alias
    //    (`Candidates == pool.available`), chained alias, or parameterized
    //    state helper reading a large interval in `pool` must check the live
    //    state variable against `is_cheap_value` and bypass memo key
    //    construction on false guards just like inline `pool.available`.
    let state_alias_body = r#"EXTENDS Naturals, FiniteSets
VARIABLES pool, ruledOut
Candidates == pool.available
Alias2 == Candidates
StateDiff(r) == Alias2 \ r
Apply(op(_), v) == op(v)
CheckIf(ready, test) == IF ready THEN Apply(LAMBDA b : b, test) ELSE TRUE
Init == ruledOut = {2} /\ pool = [available |-> 1..1000000]
Next == /\ Cardinality(ruledOut) < 4
        /\ ruledOut' = ruledOut \cup {Cardinality(ruledOut) + 2}
        /\ UNCHANGED pool
Inv ==
    /\ CheckIf(Cardinality(ruledOut) >= 4, Cardinality(Candidates \ ruledOut) > 0)
    /\ CheckIf(Cardinality(ruledOut) >= 4, Cardinality(Alias2 \ ruledOut) > 0)
    /\ CheckIf(Cardinality(ruledOut) >= 4, Cardinality(StateDiff(ruledOut)) > 0)
"#;
    let (v_sa, g_sa, d_sa, ip_sa) = bfs(state_alias_body, cfg, false);
    let (v_sa_ref, g_sa_ref, d_sa_ref, _) = bfs(state_alias_body, cfg, true);
    assert_eq!(v_sa, Outcome::Ok, "TLC passes StateAlias without eager interval materialization");
    assert_eq!((g_sa, d_sa), (4, 4));
    assert_eq!((v_sa, g_sa, d_sa), (v_sa_ref, g_sa_ref, d_sa_ref));
    assert_eq!(
        ip_sa.memo_stats(def_id(&ip_sa, "CheckIf")),
        (0, 0),
        "module-level state aliases to oversized intervals must bypass memo key construction"
    );

    // 4. Verify a 0-ary `def_const` (`InitialState == [k \in {1, 2} |-> 0]`),
    //    `Range(ops)`, a small state alias (`SmallOps == ops`), and a top-level
    //    `1..n` interval all still memoize and hit across states.
    let snap_body = r#"EXTENDS Integers, Functions
VARIABLES ops, step
InitialState == [k \in {1, 2} |-> 0]
SmallOps == ops
Satisfy(init, txs, pred(_, _)) == \A tx \in txs : pred(init, tx)
CT(init, tx) == init[1] <= tx
SnapshotIsolation(init, txs) == Satisfy(init, txs, CT)
SumInterval(S) == Satisfy(InitialState, S, CT)
Init == ops \in {[k \in {1, 2} |-> v] : v \in {1, 2}} /\ step \in {0, 1}
Next == step < 2 /\ ops' = ops /\ step' = step + 1
Inv == SnapshotIsolation(InitialState, Range(SmallOps)) /\ SumInterval(1..ops[1])
"#;
    let (v_s, g_s, d_s, ip_s) = bfs(snap_body, cfg, false);
    let (v_sr, g_sr, d_sr, _) = bfs(snap_body, cfg, true);
    assert_eq!(v_s, Outcome::Ok);
    assert_eq!((v_s, g_s, d_s), (v_sr, g_sr, d_sr));
    let (lookups, hits) = ip_s.memo_stats(def_id(&ip_s, "SnapshotIsolation"));
    assert!(hits > 0, "SnapshotIsolation(InitialState, Range(ops)) must hit memo, got ({lookups}, {hits})");
    let (iv_lookups, iv_hits) = ip_s.memo_stats(def_id(&ip_s, "SumInterval"));
    assert!(iv_hits > 0, "top-level interval actual SumInterval(1..ops[1]) must hit memo, got ({iv_lookups}, {iv_hits})");
}
