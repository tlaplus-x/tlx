//! Multi-backend (`exec`, `jit`, `cgen`) + `TLX_PARANOID=1` integration tests
//! for recursive `<= 63`-bit sub-word composite packing, nested `EXCEPT`,
//! `SymView`, and `SmallOrbitTable` (`|G| <= 256` vs `|G| > 256` boundary, factorized and explicit).

use std::sync::Arc;

use tlx_compile::enc::EncModel;
use tlx_compile::settings::Settings;
use tlx_layout::{FcnWitness, Layout, Shape};
use tlx_runtime::{explore, Options, Outcome};
use tlx_testkit::spec::load;
use tlx_value::{Sym, Value};

fn all_paranoid_backends() -> Vec<(&'static str, Settings)> {
    let ir = Settings::from_lookup(|k| match k {
        "TLX_NO_NATIVE" | "TLX_PARANOID" => Some("1".into()),
        _ => None,
    })
    .unwrap();
    let c = Settings::from_lookup(|k| match k {
        "TLX_JIT" => Some("0".into()),
        "TLX_NATIVE_SYNC" | "TLX_PARANOID" => Some("1".into()),
        _ => None,
    })
    .unwrap();
    #[cfg(feature = "jit")]
    {
        let jit = Settings::from_lookup(|k| match k {
            "TLX_JIT" => Some("only".into()),
            "TLX_PARANOID" => Some("1".into()),
            _ => None,
        })
        .unwrap();
        vec![("ir-paranoid", ir), ("c-paranoid", c), ("jit-paranoid", jit)]
    }
    #[cfg(not(feature = "jit"))]
    {
        vec![("ir-paranoid", ir), ("c-paranoid", c)]
    }
}

fn check_all_backends(src: &str, cfg: &str, layout: Arc<Layout>) -> (u64, u64, u32) {
    let base = Arc::new(load(src, cfg));
    let opts = Options { workers: 1, check_deadlock: false, ..Default::default() };
    let interp = explore(&*base, &opts);
    assert_eq!(interp.outcome, Outcome::Ok, "interpreter failed on spec");

    for (name, settings) in all_paranoid_backends() {
        let model = EncModel::new(base.clone(), layout.clone(), vec![], &settings);
        let got = explore(&model, &opts);
        assert_eq!(got.outcome, Outcome::Ok, "{name} failed");
        assert_eq!(
            (got.stats.distinct, got.stats.generated, got.stats.depth),
            (interp.stats.distinct, interp.stats.generated, interp.stats.depth),
            "{name} stats mismatch"
        );
    }
    (interp.stats.distinct, interp.stats.generated, interp.stats.depth)
}

fn mv(s: &str) -> Value {
    Value::ModelValue(Sym::new(s))
}

fn satom(mut vs: Vec<Value>) -> Shape {
    vs.sort();
    Shape::Atom(vs.into())
}

fn sfcn_w(mut dom: Vec<Value>, range: Shape, witness: FcnWitness) -> Shape {
    dom.sort();
    Shape::Fcn { dom: dom.into(), range: Box::new(range), witness, key_variants: Arc::from([]) }
}

fn sfcn(dom: Vec<Value>, range: Shape) -> Shape {
    sfcn_w(dom, range, FcnWitness::Enumerated)
}

fn srec(fields: &[(&str, Shape)]) -> Shape {
    let mut fs: Vec<(Sym, Shape)> = fields.iter().map(|(k, s)| (Sym::new(k), s.clone())).collect();
    fs.sort_by_key(|(k, _)| *k);
    Shape::Record(fs.into())
}

/// 3-level nested `EXCEPT` (`![a][b].flag`, `![a][b].cnt`, `![a] = @ \cup {x}`)
/// on 1-word sub-word packed composites across `0..1`, `1..2`, and model-value
/// domains plus reordered variable declarations.
#[test]
fn nested_subword_except_multi_backend_and_perturbations() {
    let make_spec = |vars_decl: &str, a_dom: &str, b_dom: &str| {
        format!(
            r#"---- MODULE SubwordNestedExcept ----
EXTENDS Naturals, FiniteSets
{vars_decl}
A == {a_dom}
B == {b_dom}
Init ==
    /\ grid = [a \in A |-> [b \in B |-> [flag |-> FALSE, cnt |-> 0]]]
    /\ seen = [a \in A |-> {{}}]
StepFlip ==
    \E a \in A, b \in B :
        /\ grid' = [grid EXCEPT ![a][b].flag = ~@, ![a][b].cnt = (@ + 1) % 3]
        /\ seen' = [seen EXCEPT ![a] = @ \cup {{b}}]
StepReset ==
    \E a \in A :
        /\ seen[a] # {{}}
        /\ seen' = [seen EXCEPT ![a] = {{}}]
        /\ UNCHANGED grid
Next == StepFlip \/ StepReset
Inv == \A a \in A : \A b \in B : grid[a][b].cnt \in 0..2 /\ seen[a] \subseteq B
====
"#
        )
    };
    let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";

    let leaf_rec = srec(&[("cnt", Shape::Int { lo: 0, hi: 2 }), ("flag", Shape::Bool)]); // 3 bits

    // Perturbation 1: 0..1 domains (Interval witness), order (grid, seen) -> 2*2*3 + 2*2 = 16 bits -> 1 word.
    let dom01 = vec![Value::Int(0), Value::Int(1)];
    let grid01 = sfcn_w(dom01.clone(), sfcn_w(dom01.clone(), leaf_rec.clone(), FcnWitness::Interval), FcnWitness::Interval);
    let seen01 = sfcn_w(
        dom01.clone(),
        Shape::Set { elem: Box::new(Shape::Int { lo: 0, hi: 1 }), max_card: 2, witness: tlx_layout::SetWitness::Enumerated },
        FcnWitness::Interval,
    );
    let l1 = Arc::new(Layout::new(vec![grid01, seen01]));
    assert_eq!(l1.words, 1, "expected 16-bit 3-level nested state in 1 word");
    let s1 = check_all_backends(&make_spec("VARIABLES grid, seen", "0..1", "0..1"), cfg, l1);

    // Perturbation 2: 1..2 domains (canonicalized as Tuple), swapped variable order (seen, grid) -> 1 word, identical counts.
    let grid12 = Shape::Tuple(vec![Shape::Tuple(vec![leaf_rec.clone(); 2].into()); 2].into());
    let seen12 = Shape::Tuple(
        vec![Shape::Set { elem: Box::new(Shape::Int { lo: 1, hi: 2 }), max_card: 2, witness: tlx_layout::SetWitness::Enumerated }; 2]
            .into(),
    );
    let l2 = Arc::new(Layout::new(vec![seen12, grid12]));
    assert_eq!(l2.words, 1);
    let s2 = check_all_backends(&make_spec("VARIABLES seen, grid", "1..2", "1..2"), cfg, l2);
    assert_eq!(s1, s2, "0..1 vs 1..2 and variable reorder must preserve state counts");

    // Perturbation 3: Model-value domains {a1, a2} x {b1, b2} -> 1 word, identical counts.
    let cfg_mv = "CONSTANTS a1 = a1 a2 = a2 b1 = b1 b2 = b2\nINIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";
    let src_mv = make_spec("CONSTANTS a1, a2, b1, b2\nVARIABLES grid, seen", "{a1, a2}", "{b1, b2}");
    let dom_a = vec![mv("a1"), mv("a2")];
    let dom_b = vec![mv("b1"), mv("b2")];
    let grid_mv = sfcn(dom_a.clone(), sfcn(dom_b.clone(), leaf_rec));
    let seen_mv = sfcn(dom_a, Shape::Set { elem: Box::new(satom(dom_b)), max_card: 2, witness: tlx_layout::SetWitness::Enumerated });
    let l3 = Arc::new(Layout::new(vec![grid_mv, seen_mv]));
    assert_eq!(l3.words, 1);
    let s3 = check_all_backends(&src_mv, cfg_mv, l3);
    assert_eq!(s1, s3, "model-value domain perturbation must preserve state counts");
    assert!(s1.0 > 50, "expected non-trivial reachable state graph, got {s1:?}");
}

/// `SYMMETRY` and `SYMMETRY + VIEW` (`SymView`, `WordOrder::Tlc`) on 1-word
/// sub-word packed nested composites across BOTH sides of the `|G| <= 256`
/// `SmallOrbitTable` boundary (`|G| = 24`, `|G| = 72`, `|G| = 256`, `|G| = 720`).
#[test]
fn small_factor_symmetry_and_sym_view_across_order_boundary() {
    // 1. KVS-style 3-factor group: |G| = 3! * 3! * 2! = 72 <= 256, packed into 1 state word!
    let kvs_src = r#"---- MODULE MiniKvsSubwordSym ----
EXTENDS Naturals, FiniteSets, TLC
CONSTANTS Tx, Key, Val, NoVal
VARIABLES active, written, store, snap

Sym == Permutations(Tx) \cup Permutations(Key) \cup Permutations(Val)
View == <<active, store>>

Init ==
    /\ active = {}
    /\ written = [t \in Tx |-> {}]
    /\ store = [k \in Key |-> NoVal]
    /\ snap = [t \in Tx |-> [k \in Key |-> NoVal]]

Start(t) ==
    /\ ~(t \in active)
    /\ Cardinality(active) < 2
    /\ active' = active \cup {t}
    /\ snap' = [snap EXCEPT ![t] = store]
    /\ UNCHANGED <<written, store>>

Write(t, k, v) ==
    /\ t \in active
    /\ Cardinality(written[t]) < 1
    /\ written' = [written EXCEPT ![t] = @ \cup {k}]
    /\ snap' = [snap EXCEPT ![t][k] = v]
    /\ UNCHANGED <<active, store>>

Commit(t) ==
    /\ t \in active
    /\ active' = active \ {t}
    /\ store' = [k \in Key |-> IF k \in written[t] THEN snap[t][k] ELSE store[k]]
    /\ written' = [written EXCEPT ![t] = {}]
    /\ snap' = [snap EXCEPT ![t] = [k \in Key |-> NoVal]]

Next ==
    \/ \E t \in Tx : Start(t)
    \/ \E t \in Tx, k \in Key, v \in Val : Write(t, k, v)
    \/ \E t \in Tx : Commit(t)
====
"#;
    let t_dom = vec![mv("t1"), mv("t2"), mv("t3")];
    let k_dom = vec![mv("k1"), mv("k2"), mv("k3")];
    let v_opt = satom(vec![mv("NoVal"), mv("v1"), mv("v2")]); // 2 bits
                                                              // Total bits: active (3) + written (3*3=9) + store (3*2=6) + snap (3*3*2=18) = 36 bits -> 1 word!
    let kvs_layout = Arc::new(Layout::new(vec![
        Shape::Set { elem: Box::new(satom(t_dom.clone())), max_card: 3, witness: tlx_layout::SetWitness::Enumerated },
        sfcn(t_dom.clone(), Shape::Set { elem: Box::new(satom(k_dom.clone())), max_card: 3, witness: tlx_layout::SetWitness::Enumerated }),
        sfcn(k_dom.clone(), v_opt.clone()),
        sfcn(t_dom, sfcn(k_dom, v_opt)),
    ]));
    assert_eq!(kvs_layout.words, 1, "MiniKvs 36-bit nested state must pack into 1 word");

    let cfg_sym = "CONSTANTS Tx = {t1, t2, t3} Key = {k1, k2, k3} Val = {v1, v2} NoVal = NoVal\nSYMMETRY Sym\nINIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n";
    let cfg_sym_view = format!("{cfg_sym}VIEW View\n");
    let s_sym = check_all_backends(kvs_src, cfg_sym, kvs_layout.clone());
    let s_sv = check_all_backends(kvs_src, &cfg_sym_view, kvs_layout);
    assert!(s_sym.0 > 10 && s_sv.0 >= 3 && s_sv.0 < s_sym.0, "sym={s_sym:?} sv={s_sv:?}");

    // 2. Exact boundary |G| = 256 (S_2^8) vs |G| = 720 (S_6 > 256) on packed sub-word functions.
    let s2_8_src = r#"---- MODULE Boundary256 ----
EXTENDS FiniteSets, TLC
CONSTANTS A1, A2, A3, A4, A5, A6, A7, A8
VARIABLES s1, s2, s3, s4, s5, s6, s7, s8
Sym == Permutations(A1) \cup Permutations(A2) \cup Permutations(A3) \cup Permutations(A4)
    \cup Permutations(A5) \cup Permutations(A6) \cup Permutations(A7) \cup Permutations(A8)
Init == s1 = {} /\ s2 = {} /\ s3 = {} /\ s4 = {} /\ s5 = {} /\ s6 = {} /\ s7 = {} /\ s8 = {}
Next ==
    \/ (\E x \in A1 : s1 = {} /\ s1' = {x} /\ UNCHANGED <<s2, s3, s4, s5, s6, s7, s8>>)
    \/ (\E x \in A2 : s1 # {} /\ s2 = {} /\ s2' = {x} /\ UNCHANGED <<s1, s3, s4, s5, s6, s7, s8>>)
    \/ (\E x \in A8 : s2 # {} /\ s8 = {} /\ s8' = {x} /\ UNCHANGED <<s1, s2, s3, s4, s5, s6, s7>>)
====
"#;
    let cfg_256 = "CONSTANTS A1={a1,a2} A2={b1,b2} A3={c1,c2} A4={d1,d2} A5={e1,e2} A6={f1,f2} A7={g1,g2} A8={h1,h2}\nSYMMETRY Sym\nINIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n";
    let pairs = [("a1", "a2"), ("b1", "b2"), ("c1", "c2"), ("d1", "d2"), ("e1", "e2"), ("f1", "f2"), ("g1", "g2"), ("h1", "h2")];
    let l256 = Arc::new(Layout::new(
        pairs
            .iter()
            .map(|(x, y)| Shape::Set {
                elem: Box::new(satom(vec![mv(x), mv(y)])),
                max_card: 2,
                witness: tlx_layout::SetWitness::Enumerated,
            })
            .collect(),
    ));
    assert_eq!(l256.words, 1, "8 x 2-bit sets pack into 1 word");
    let s256 = check_all_backends(s2_8_src, cfg_256, l256);
    assert_eq!(s256.0, 4, "S_2^8 symmetry collapses 4 orbit steps to 4 distinct states");

    // 3. Above boundary: |G| = 720 (S_6 > 256) with 1-word sub-word packed nested composite + SymView.
    let s6_src = r#"---- MODULE Boundary720 ----
EXTENDS Naturals, FiniteSets, TLC
CONSTANTS N
VARIABLES state, active
Sym == Permutations(N)
View == <<active, state>>
Init ==
    /\ state = [n \in N |-> [flag |-> FALSE, cnt |-> 0]]
    /\ active = {}
Step ==
    \E n \in N :
        /\ Cardinality(active) < 2
        /\ ~(n \in active)
        /\ active' = active \cup {n}
        /\ state' = [state EXCEPT ![n].flag = TRUE, ![n].cnt = 1]
StepInc ==
    \E n \in active :
        /\ state[n].cnt < 2
        /\ state' = [state EXCEPT ![n].cnt = @ + 1]
        /\ UNCHANGED active
Next == Step \/ StepInc
====
"#;
    let cfg_720 = "CONSTANTS N = {n1, n2, n3, n4, n5, n6}\nSYMMETRY Sym\nINIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n";
    let n_dom: Vec<Value> = (1..=6).map(|i| mv(&format!("n{i}"))).collect();
    let rec3 = srec(&[("cnt", Shape::Int { lo: 0, hi: 2 }), ("flag", Shape::Bool)]); // 3 bits
                                                                                     // state = 6 * 3 = 18 bits, active = 6 bits -> 24 bits -> 1 single state word!
    let l720 = Arc::new(Layout::new(vec![
        sfcn(n_dom.clone(), rec3),
        Shape::Set { elem: Box::new(satom(n_dom)), max_card: 6, witness: tlx_layout::SetWitness::Enumerated },
    ]));
    assert_eq!(l720.words, 1, "S_6 24-bit nested record-fcn + bitset must pack into 1 word");
    let s720 = check_all_backends(s6_src, cfg_720, l720.clone());
    let s720_sv = check_all_backends(s6_src, &format!("{cfg_720}VIEW View\n"), l720);
    assert_eq!(s720.0, s720_sv.0);
    assert!(s720.0 >= 5);
}

/// Multi-word plain state with `SmallOrbitTable` (`|G| = 24`, mixing 1 packed
/// word + a word-aligned `Map` + an invariant counter) across all paranoid backends.
#[test]
fn small_factor_multi_word_mixed_packed_and_map_parity() {
    let src = r#"---- MODULE SmallFactorMultiWord ----
EXTENDS Naturals, FiniteSets, TLC
CONSTANTS N
VARIABLES state, extra, step
Sym == Permutations(N)
Init ==
    /\ state = [n \in N |-> [ok |-> FALSE, v |-> 0]]
    /\ extra = [x \in {} |-> 0]
    /\ step = 0
Next ==
    /\ step < 3
    /\ \E n \in N :
        /\ ~(n \in DOMAIN extra)
        /\ state' = [state EXCEPT ![n].ok = TRUE, ![n].v = step + 1]
        /\ extra' = [x \in (DOMAIN extra \cup {n}) |-> IF x = n THEN step + 1 ELSE extra[x]]
        /\ step' = step + 1
====
"#;
    let cfg = "CONSTANTS N = {n1, n2, n3, n4}\nSYMMETRY Sym\nINIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n";
    let n_dom: Vec<Value> = (1..=4).map(|i| mv(&format!("n{i}"))).collect();
    let rec3 = srec(&[("ok", Shape::Bool), ("v", Shape::Int { lo: 0, hi: 3 })]); // 3 bits -> 4*3 = 12 bits
    let map_n = Shape::Map {
        key: Box::new(satom(n_dom.clone())),
        range: Box::new(Shape::Int { lo: 0, hi: 3 }),
        max_card: 4,
        witness: FcnWitness::Enumerated,
    }; // 2 words
    let l = Arc::new(Layout::new(vec![sfcn(n_dom, rec3), map_n, Shape::Int { lo: 0, hi: 3 }]));
    // state (12b) + step (2b) pack into 1 word, extra (Map) takes 2 words -> 3 words total.
    assert_eq!(l.words, 3);
    let s = check_all_backends(src, cfg, l);
    assert_eq!(s.0, 4, "S_4 symmetry collapses each step depth to 1 distinct state");
}

/// Singleton tail of a multi-word packed tuple (65 Booleans: 64 bits in word 0,
/// element 65 at bit 63 of word 1) must agree across constant read, dynamic read,
/// dynamic `EXCEPT` write, and `Tuple <-> Seq` round trips across all backends.
#[test]
fn singleton_tail_65_bool_dynamic_index_except_and_seq_round_trip() {
    let src = r#"---- MODULE SingletonTail65 ----
EXTENDS Naturals, Sequences
VARIABLES t, s, idx
Init ==
    /\ t = [i \in 1..65 |-> i = 65]
    /\ s = SubSeq(t, 1, 65)
    /\ idx = 65
FlipIdx ==
    \E i \in {1, 64, 65} :
        /\ t' = [t EXCEPT ![i] = ~@]
        /\ s' = Append(SubSeq(t', 1, 64), t'[65])
        /\ idx' = i
RoundTrip ==
    /\ t' = [i \in 1..65 |-> s[i]]
    /\ s' = SubSeq(t, 1, 65)
    /\ idx' = IF idx = 65 THEN 1 ELSE 65
Next == FlipIdx \/ RoundTrip
Inv ==
    /\ t[idx] = s[idx]
    /\ t[65] = s[65]
    /\ t[1] = s[1]
    /\ Len(s) = 65
====
"#;
    let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";
    let tup65 = Shape::Tuple(vec![Shape::Bool; 65].into());
    let seq65 = Shape::Seq { elem: Box::new(Shape::Bool), max_len: 65 };
    let idx = Shape::Int { lo: 1, hi: 65 };
    let layout = Arc::new(Layout::new(vec![tup65, seq65, idx]));
    // tup65 = 2 words, seq65 = 1 + 2 = 3 words, idx = 1 word -> 6 words.
    assert_eq!(layout.words, 6);
    let stats = check_all_backends(src, cfg, layout);
    assert!(stats.0 >= 8, "expected >= 8 reachable states, got {stats:?}");
}

/// Non-full explicit cyclic subgroup (`C_4` on 4 nodes, `|G| = 4 <= 256`) uses
/// `SmallOrbitTable` via `SymmetryEngine::Explicit` across IR, C, and JIT under `TLX_PARANOID=1`.
#[test]
fn explicit_cyclic_subgroup_small_orbit_parity() {
    let src = r#"---- MODULE ExplicitCyclicC4 ----
EXTENDS Naturals, TLC
CONSTANTS n1, n2, n3, n4
VARIABLES owner, active
Nodes == {n1, n2, n3, n4}
Rot == (n1 :> n2 @@ n2 :> n3 @@ n3 :> n4 @@ n4 :> n1)
Rot2 == (n1 :> n3 @@ n2 :> n4 @@ n3 :> n1 @@ n4 :> n2)
Rot3 == (n1 :> n4 @@ n2 :> n1 @@ n3 :> n2 @@ n4 :> n3)
Sym == {Rot, Rot2, Rot3}
Init ==
    /\ owner = [n \in Nodes |-> n]
    /\ active = {n1}
Next ==
    \E a, b \in Nodes :
        /\ a \in active
        /\ owner' = [owner EXCEPT ![b] = a]
        /\ active' = active \cup {b}
====
"#;
    let cfg = "CONSTANTS n1 = n1\n n2 = n2\n n3 = n3\n n4 = n4\nSYMMETRY Sym\nINIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n";
    let n_dom: Vec<Value> = (1..=4).map(|i| mv(&format!("n{i}"))).collect();
    let s_n = satom(n_dom.clone());
    let layout = Arc::new(Layout::new(vec![
        sfcn(n_dom, s_n.clone()),
        Shape::Set { elem: Box::new(s_n), max_card: 4, witness: tlx_layout::SetWitness::Enumerated },
    ]));
    // owner (4 * 2b = 8b) + active (4b) -> 1 packed word.
    assert_eq!(layout.words, 1);
    let stats = check_all_backends(src, cfg, layout);
    assert!(stats.0 >= 4, "expected >= 4 distinct C_4 orbits, got {stats:?}");
}
