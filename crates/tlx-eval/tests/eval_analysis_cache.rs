//! Regression tests for `tlx-eval` call-graph analysis (`Let.defs`-complete
//! `def_recursive_fn` / `let_cacheable`), parameterized `INSTANCE` `TLCCache`
//! key disambiguation, and normal vs. paranoid evaluation parity.

use std::sync::Arc;

use tlx_eval::env::Env;
use tlx_eval::eval::Ctx;
use tlx_eval::Interp;
use tlx_sema::hir::{DefId, DefKind, Expr, ExprKind, OpRef};
use tlx_sema::Program;
use tlx_value::Value;

fn call_root(ip: &Arc<Interp>, name: &str) -> Value {
    let d = ip.root_def(name).unwrap_or_else(|| panic!("missing root def {name}"));
    let e = Expr::new(ExprKind::Apply { op: OpRef::Def(d), args: Vec::new() }, Default::default());
    ip.eval(&e, &Env::default(), &Ctx::NONE).unwrap_or_else(|err| panic!("{name} failed: {err}"))
}

fn find_let_def(ip: &Interp, name: &str) -> DefId {
    (0..ip.prog.defs.len())
        .map(|i| DefId(i as u32))
        .find(|&d| ip.prog.def_is_let(d) && &*ip.prog.defs[d.idx()].name == name)
        .unwrap_or_else(|| panic!("missing LET def {name}"))
}

/// Regression for `CODE-18`: a `LET`-defined recursive function whose
/// self-application lives inside an inner `LET` definition must be classified
/// as `def_recursive_fn` and `let_cacheable`, memoize linearly via
/// `RecursiveFcn`, and agree between normal and `paranoid` modes — including
/// syntactic perturbations with mutually referencing `LET` definitions.
#[test]
fn let_nested_recursive_fn_classified_cached_and_memoized() {
    let dir = tlx_testkit::TempDir::new("let-nested-rec-fn");
    let body = r#"EXTENDS Integers

InnerLetRec ==
    LET f[n \in 0..4] ==
        IF n = 0 THEN 1
        ELSE LET prev == f[n - 1]
             IN prev + prev
    IN f[4]

\* Deeper scaling probe: without `def_recursive_fn` + `let_cacheable`
\* memoization, evaluating `g[24]` would either stack-overflow in eager
\* `fn_construct` or blow up O(2^24).
InnerLetMemoScale ==
    LET g[n \in 0..24] ==
        IF n = 0 THEN 1
        ELSE LET step == g[n - 1]
             IN step + step
    IN g[24]

\* Syntactic perturbation: mutual recursion between a `LET` function and a
\* `RECURSIVE` helper operator inside the same `LET` block.
MutualLetRec ==
    LET RECURSIVE helper(_)
        h[n \in 0..6] == IF n = 0 THEN 1 ELSE helper(n)
        helper(k) == LET prev == h[k - 1] IN prev + prev
    IN h[6]
"#;
    let path = dir.write("LetNestedRec.tla", &tlx_testkit::module("LetNestedRec", body));

    for paranoid in [false, true] {
        let prog = Program::load(&path, &[]).expect("load");
        let mut ip = Interp::new(prog, Default::default()).expect("interp");
        Arc::get_mut(&mut ip).expect("unique").set_paranoid(paranoid);

        for fn_name in ["f", "g", "h"] {
            let d = find_let_def(&ip, fn_name);
            assert!(matches!(ip.prog.defs[d.idx()].kind, DefKind::Fn { .. }), "{fn_name} must be DefKind::Fn");
            assert!(ip.is_recursive(d), "{fn_name} must lie on a call-graph cycle");
            assert!(ip.is_recursive_fn(d), "{fn_name} must be classified as def_recursive_fn");
            assert!(ip.is_let_cacheable(d), "{fn_name} must be classified as let_cacheable");
        }

        assert_eq!(call_root(&ip, "InnerLetRec"), Value::Int(16), "paranoid={paranoid}");
        assert_eq!(call_root(&ip, "InnerLetMemoScale"), Value::Int(1 << 24), "paranoid={paranoid}");
        assert_eq!(call_root(&ip, "MutualLetRec"), Value::Int(64), "paranoid={paranoid}");
    }
}

/// Regression for `CODE-09` / `CODE-11`: `TLCCache(expr, closure)` inside two
/// parameterized `INSTANCE` expansions shares the same source `expr.span` in
/// module `M`, so `TlcCache` must disambiguate them via `Arc::as_ptr(&expr.kind)`
/// and return `1` and `2` respectively (in both call orders).
#[test]
fn tlc_cache_disambiguates_parameterized_instances_with_same_span() {
    let dir = tlx_testkit::TempDir::new("tlc-cache-instances");
    dir.write(
        "M.tla",
        &tlx_testkit::module(
            "M",
            r#"EXTENDS Integers, TLCExt
CONSTANT K
Cached == TLCCache(K, 0)
Derived == TLCCache(K + 10, {0})
"#,
        ),
    );
    let main_path = dir.write(
        "Main.tla",
        &tlx_testkit::module(
            "Main",
            r#"EXTENDS Integers
I1 == INSTANCE M WITH K <- 1
I2 == INSTANCE M WITH K <- 2
V1 == I1!Cached
V2 == I2!Cached
D1 == I1!Derived
D2 == I2!Derived
Pair == <<I1!Cached, I2!Cached, I1!Derived, I2!Derived>>
"#,
        ),
    );

    let prog = Program::load(&main_path, &[dir.path().to_path_buf()]).expect("load Main");
    let ip = Interp::new(prog, Default::default()).expect("interp");

    assert_eq!(call_root(&ip, "V1"), Value::Int(1));
    assert_eq!(call_root(&ip, "V2"), Value::Int(2));
    assert_eq!(call_root(&ip, "D1"), Value::Int(11));
    assert_eq!(call_root(&ip, "D2"), Value::Int(12));
    assert_eq!(call_root(&ip, "Pair"), Value::tuple(vec![Value::Int(1), Value::Int(2), Value::Int(11), Value::Int(12)]));

    // Reverse order on a fresh interpreter to confirm symmetry.
    let prog2 = Program::load(&main_path, &[dir.path().to_path_buf()]).expect("load Main 2");
    let ip2 = Interp::new(prog2, Default::default()).expect("interp 2");
    assert_eq!(call_root(&ip2, "V2"), Value::Int(2));
    assert_eq!(call_root(&ip2, "V1"), Value::Int(1));
    assert_eq!(call_root(&ip2, "D2"), Value::Int(12));
    assert_eq!(call_root(&ip2, "D1"), Value::Int(11));
}
