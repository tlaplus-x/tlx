//! Regression tests for guarded LET sinking, Apply(Union, Int) arm-shape
//! joining, empty-set (`Set { Never, 0 }`) lowering & EXCEPT record widening,
//! non-total empty-domain LET error preservation, and C/JIT Const(Bool) parity.

use std::sync::Arc;

use tlx_compile::enc::check;
use tlx_runtime::{explore, Model, Options, Outcome};
use tlx_testkit::spec::load;

fn assert_matches_interp(src: &str, cfg: &str, opts: Options) {
    let base = Arc::new(load(src, cfg));
    let want = explore(base.as_ref(), &opts);
    let (m, got) = check(base.clone(), &opts, 4).expect("compiled check");
    assert_eq!(got.outcome, want.outcome, "outcome mismatch");
    assert_eq!(got.stats.distinct, want.stats.distinct, "distinct mismatch");
    assert_eq!(got.stats.depth, want.stats.depth, "depth mismatch");
    if opts.workers <= 1 || matches!(want.outcome, Outcome::Ok) {
        assert_eq!(got.stats.generated, want.stats.generated, "generated mismatch");
        assert_eq!(got.stats.left, want.stats.left, "left mismatch");
    }
    if opts.workers <= 1 {
        let got_states: Vec<_> = got.trace.iter().map(|s| (s.action, m.state_values(&s.state))).collect();
        let want_states: Vec<_> = want.trace.iter().map(|s| (s.action, base.state_values(&s.state))).collect();
        assert_eq!(got_states, want_states, "trace mismatch");
    }
}

#[test]
fn sink_let_apply_union_and_empty_set_regressions() {
    // 1. Pure LET before a guard that prevents a CHOOSE failure when the guard is false.
    let let_src = r#"
---- MODULE SinkLetGuard ----
EXTENDS Integers
VARIABLES s, last
Init == s = {} /\ last = 0
Next ==
    \/ \E x \in 1..3 : s' = s \cup {x} /\ last' = last
    \/ LET mx == CHOOSE x \in s : \A y \in s : x >= y
       IN /\ s # {}
          /\ s' = s \ {mx}
          /\ last' = mx
Inv == last \in 0..3
====
"#;
    assert_matches_interp(
        let_src,
        "INIT Init\nNEXT Next\nINVARIANT Inv\n",
        Options { workers: 2, check_deadlock: false, ..Default::default() },
    );

    // 2. Apply(Union, Int) with differing Atom universes, empty Set { Never, 0 } quantifiers/maps/UNION,
    //    and record EXCEPT widening an empty-set field before a helper discards it.
    let union_empty_src = r#"
---- MODULE UnionAndEmptySet ----
EXTENDS Integers
VARIABLES refs, emptySet, rec
Helper(g) == IF g.rs # {} THEN [pc |-> "idle", rs |-> {}] ELSE [g EXCEPT !.pc = "done"]
Init == refs = {} /\ emptySet = {} /\ rec = [pc |-> "idle", rs |-> {}]
Next ==
    \/ (refs = {} /\ refs' = {<<1, "a">>, <<2, "hold", 0>>} /\ UNCHANGED <<emptySet, rec>>)
    \/ (refs # {} /\ \E r \in refs : r[2] \in {"a", "hold"} /\ rec' = Helper([rec EXCEPT !.rs = refs]) /\ UNCHANGED <<refs, emptySet>>)
    \/ (\E e \in emptySet : refs' = refs \cup {e[1]} /\ UNCHANGED <<emptySet, rec>>)
    \/ (refs # {} /\ refs' = refs \ UNION {{x} : x \in emptySet} /\ UNCHANGED <<emptySet, rec>>)
Inv ==
    /\ \A r \in refs : r[2] \in {"a", "hold"}
    /\ \A e \in emptySet : e[1] = 1
====
"#;
    assert_matches_interp(
        union_empty_src,
        "INIT Init\nNEXT Next\nINVARIANT Inv\n",
        Options { workers: 2, check_deadlock: false, ..Default::default() },
    );

    // 3. Non-total LET binding whose shape is Set { Never, 0 } must NOT be erased by empty-domain folding.
    let err_let_src = r#"
---- MODULE NonTotalEmptyLet ----
EXTENDS Integers
VARIABLES f, k
Init == f = [i \in {1} |-> {}] /\ k = 1
Next == k = 1 /\ k' = 2 /\ f' = f
Inv == LET S == f[k] IN (\A x \in S : x = 0) /\ (\A y \in S : y = 1)
====
"#;
    let err_cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\n";
    let base = Arc::new(load(err_let_src, err_cfg));
    let opts = Options { workers: 1, check_deadlock: false, ..Default::default() };
    let want = explore(base.as_ref(), &opts);
    let (_m, got) = check(base, &opts, 4).expect("compiled check");
    assert!(matches!(want.outcome, Outcome::Error(_)), "interpreter should error on out-of-domain f[k]");
    assert!(matches!(got.outcome, Outcome::Error(_)), "compiled check must preserve f[k] error, got {:?}", got.outcome);
}
