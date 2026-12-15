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
