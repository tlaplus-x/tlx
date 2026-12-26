//! Differential tests: the IR executor (`exec`) against the generated C
//! code, with the interpreter as the reference (see `tlx_testkit::diff`).
//!
//! Each case is a small spec whose actions, invariants and action
//! properties exercise some IR node kinds; every lowered function runs in
//! the three tiers on the reachable states, the steps between them and on
//! random states of the layout. `ir_node_coverage` checks that the cases
//! together exercise every IR node kind the lowering produces for them.
//!
//! Environment:
//! - `TLX_DIFF_VERBOSE=1`: print each case's tallies, node kinds and what
//!   is not native;
//! - `TLX_DIFF_STRICT=1`: also fail when the IR executor and native code
//!   disagree only on bailing out (see `DiffReport::asymmetries`);
//! - `TLX_SEED=n`: seed of the random states;
//! - `TLX_DIFF_DUMP=name`: print the IR of the functions called `name`.

use std::collections::BTreeSet;
use std::sync::Arc;

use tlx_layout::Shape;
use tlx_testkit::diff::{DiffReport, Harness};
use tlx_testkit::{module, note, seed, Rng};
use tlx_value::Value;

/// Reachable states checked per case.
const REACHABLE: usize = 400;
/// Random states checked per case.
const RANDOM: usize = 300;

struct Case {
    name: &'static str,
    body: &'static str,
    cfg: &'static str,
    /// Variable shapes (default: speculated from the reachable states).
    shapes: Option<fn() -> Vec<Shape>>,
    /// Functions allowed not to be native (default: all must be).
    not_native: &'static [&'static str],
}

const CFG: &str = "INIT Init\nNEXT Next\n";

fn verbose() -> bool {
    std::env::var_os("TLX_DIFF_VERBOSE").is_some()
}

/// Run `case`; returns its harness's IR node kinds.
fn run(case: &Case) -> BTreeSet<&'static str> {
    let src = module(case.name, case.body);
    let h = match case.shapes {
        Some(f) => Harness::with_shapes(&src, case.cfg, f()),
        None => Harness::new(&src, case.cfg),
    };
    let mut rep: DiffReport = h.run_reachable(REACHABLE);
    let s = seed(0x5eed ^ case.name.len() as u64);
    h.run_random(&mut Rng::new(s), RANDOM, &mut rep);
    let kinds = h.node_kinds();
    if let Ok(name) = std::env::var("TLX_DIFF_DUMP") {
        note(&h.dump(&name));
    }
    if verbose() {
        note(&format!(
            "== {} (seed {s})\nlayout: {:?}\nnotes: {:?}\nnot native: {:?}\nkinds: {kinds:?}\n{}",
            case.name,
            h.layout.vars,
            h.notes,
            h.not_native(),
            rep.render()
        ));
    }
    rep.assert_ok(case.name);
    let missing: Vec<String> = h.not_native().into_iter().filter(|n| !case.not_native.contains(&n.as_str())).collect();
    assert!(missing.is_empty(), "{}: not native: {missing:?} (notes: {:?})", case.name, h.notes);
    assert!(h.notes.is_empty(), "{}: not lowered: {:?}", case.name, h.notes);
    let (e, n) = rep.totals();
    assert!(e.agree > 0 && n.agree > 0, "{}: nothing compared\n{}", case.name, rep.render());
    kinds
}

fn atoms(names: &[&str]) -> Shape {
    let mut v: Vec<Value> = names.iter().map(|n| Value::str(n)).collect();
    v.sort();
    Shape::Atom(Arc::from(v))
}

// ---------------------------------------------------------------------------
// Cases

#[test]
fn records_with_set_fields_iterate_without_boxing() {
    let src = module(
        "RecordSetOrder",
        r#"EXTENDS Naturals, FiniteSets
VARIABLE r
Init == r = [generation |-> 1, members |-> {1, 4}]
Next == r' = CHOOSE c \in {r} \cup {[generation |-> 1, members |-> {2, 3}]}: TRUE
"#,
    );
    for hi in [1, 10000] {
        let elem = Shape::Record(Arc::from(vec![
            (tlx_value::intern::Sym::new("generation"), Shape::Int { lo: 0, hi }),
            (
                tlx_value::intern::Sym::new("members"),
                Shape::Set { elem: Box::new(Shape::Int { lo: 1, hi: 4 }), max_card: 4, witness: tlx_layout::SetWitness::Enumerated },
            ),
        ]));
        let h = Harness::with_shapes(&src, CFG, vec![elem]);
        let rep = h.run_reachable(20);
        rep.assert_ok("record set enumeration");
        let action = h.actions[0].as_ref().unwrap();
        assert_eq!(tlx_compile::coverage::Coverage::of_stmt(&action.body).boxed, 0, "record enumeration should keep its elements encoded");
    }
}

const SCALARS: Case = Case {
    name: "Scalars",
    body: r#"EXTENDS Naturals, Integers
VARIABLES x, b
Init == x = 0 /\ b = FALSE
Inc == x < 5 /\ x' = x + 1 /\ b' = ~b
Dec == \E d \in 1..2 : x - d >= -3 /\ x' = x - d /\ UNCHANGED b
Arith == x' = (IF b THEN (x * 3) % 7 ELSE -x \div 2) /\ b' = (x > 1 \/ b)
DivErr == x' = 10 \div (x - 2) /\ b' = b
Pow == x \in 0..3 /\ x' = 2^x - 1 /\ b' = (x = 2)
Partial == x = 3 /\ x' = 1
Next == Inc \/ Dec \/ Arith \/ DivErr \/ Pow \/ Partial
Inv1 == x >= -10
Inv2 == b => x # 100
Inv3 == 7 \div (x + 3) >= 0
TPos == [][x' # x \/ b' # b \/ x = x']_<<x, b>>
"#,
    cfg: "INIT Init\nNEXT Next\nINVARIANT Inv1 Inv2 Inv3\nPROPERTY TPos\n",
    shapes: None,
    not_native: &[],
};

const BITSETS: Case = Case {
    name: "Bitsets",
    body: r#"EXTENDS Naturals, FiniteSets
VARIABLES S, T
Init == S = {} /\ T = {1, 2}
Add == \E i \in 1..4 : i \notin S /\ S' = S \cup {i} /\ T' = T
Rem == \E i \in S : S' = S \ {i} /\ T' = T \cup {i}
Mix == S' = S \cap T /\ T' = (T \ S) \cup {Cardinality(S)}
Filt == S' = {i \in T : i > 1} /\ T' = {i + 1 : i \in S \cap 0..3}
Next == Add \/ Rem \/ Mix \/ Filt
Inv1 == Cardinality(S) <= 4
Inv2 == \A i \in S : i \in 0..5
Inv3 == (CHOOSE i \in 0..9 : i \notin S) >= 0
Inv4 == \E i \in T : i >= 0
Inv5 == S \subseteq 0..5 /\ (T = {} \/ 2 \in T \/ T # {2})
"#,
    cfg: "INIT Init\nNEXT Next\nINVARIANT Inv1 Inv2 Inv3 Inv4 Inv5\n",
    shapes: None,
    not_native: &[],
};

const RECORDS: Case = Case {
    name: "Records",
    body: r#"EXTENDS Naturals
VARIABLES r, p
Init == r = [a |-> 0, b |-> FALSE] /\ p = <<1, 2>>
Step == r' = [r EXCEPT !.a = (@ + 1) % 3, !.b = ~@] /\ p' = <<p[2], p[1]>>
Set1 == r.b /\ r' = [a |-> p[1], b |-> r.a = 0] /\ p' = [p EXCEPT ![1] = r.a + 1]
Next == Step \/ Set1
Inv1 == r.a \in 0..3
Inv2 == p[1] + p[2] <= 6
"#,
    cfg: "INIT Init\nNEXT Next\nINVARIANT Inv1 Inv2\n",
    shapes: None,
    not_native: &[],
};

const FUNCTIONS: Case = Case {
    name: "Functions",
    body: r#"EXTENDS Naturals
CONSTANTS P
VARIABLES f, g, who
Init == f = [i \in 1..3 |-> 0] /\ g = [q \in P |-> FALSE] /\ who \in P
Inc == \E i \in 1..3 : f[i] < 2 /\ f' = [f EXCEPT ![i] = @ + 1] /\ UNCHANGED <<g, who>>
Flip == \E q \in P : g' = [g EXCEPT ![q] = ~@] /\ who' = q /\ f' = f
Mine == g' = [g EXCEPT ![who] = TRUE] /\ f' = [f EXCEPT ![1] = IF g[who] THEN 1 ELSE 0] /\ who' = who
Outside == f' = [f EXCEPT ![f[1] + 3] = 1] /\ UNCHANGED <<g, who>>
IdxErr == f' = [f EXCEPT ![10 \div (f[2] - f[1])] = 0] /\ UNCHANGED <<g, who>>
IdxErr2 == f' = [f EXCEPT ![CHOOSE j \in 1..3 : f[j] = 2] = 0] /\ UNCHANGED <<g, who>>
IdxErr3 == \E i \in 1..3 : f' = [f EXCEPT ![i \div f[1]] = 0] /\ UNCHANGED <<g, who>>
Next == Inc \/ Flip \/ Mine \/ Outside \/ IdxErr \/ IdxErr2 \/ IdxErr3
Inv1 == \A i \in 1..3 : f[i] \in 0..2
Inv2 == g[who] \/ ~g[who]
Inv3 == f[f[1] + 1] >= 0
Inv4 == [f EXCEPT ![10 \div (f[2] - f[1])] = 0] # <<1, 1, 1>>
Inv5 == \A i \in 1..3 : [f EXCEPT ![CHOOSE j \in 1..3 : f[j] = i] = 0][1] <= 2
"#,
    cfg: "INIT Init\nNEXT Next\nCONSTANTS P = {p1, p2, p3}\nINVARIANT Inv1 Inv2 Inv3 Inv4 Inv5\n",
    shapes: None,
    not_native: &[],
};

const SEQUENCES: Case = Case {
    name: "SeqOps",
    body: r#"EXTENDS Naturals, Sequences
VARIABLE q
Init == q = <<>>
Push == Len(q) < 3 /\ \E v \in 1..2 : q' = Append(q, v)
Pop == Len(q) > 0 /\ q' = Tail(q)
Cat == Len(q) <= 1 /\ q' = q \o q
Sub == Len(q) >= 2 /\ q' = SubSeq(q, 2, Len(q))
Flt == q' = SelectSeq(q, LAMBDA e : e = 1)
HeadErr == q' = <<Head(q)>>
Next == Push \/ Pop \/ Cat \/ Sub \/ Flt \/ HeadErr
Inv1 == \A i \in 1..Len(q) : q[i] \in 1..2
Inv2 == Len(q) = 0 \/ q[Len(q)] >= 1
"#,
    cfg: "INIT Init\nNEXT Next\nINVARIANT Inv1 Inv2\n",
    shapes: None,
    not_native: &[],
};

const MAPS: Case = Case {
    name: "Maps",
    body: r#"EXTENDS Naturals, TLC
VARIABLE m
Init == m = [k \in {} |-> 0]
Put == \E k \in 1..3 : k \notin DOMAIN m /\ m' = m @@ (k :> 0)
Upd == \E k \in DOMAIN m : m' = [m EXCEPT ![k] = (@ + 1) % 2]
Del == \E k \in DOMAIN m : m' = [j \in DOMAIN m \ {k} |-> m[j]]
Next == Put \/ Upd \/ Del
Inv1 == \A k \in DOMAIN m : m[k] \in 0..1
Inv2 == 2 \in DOMAIN m => m[2] < 2
"#,
    cfg: "INIT Init\nNEXT Next\nINVARIANT Inv1 Inv2\n",
    shapes: None,
    not_native: &[],
};

const SORTED: Case = Case {
    name: "Sorted",
    body: r#"EXTENDS Naturals, FiniteSets
VARIABLE msgs
Init == msgs = {}
Send == \E s \in 1..3, v \in {0, 50, 99} : Cardinality(msgs) < 3 /\ msgs' = msgs \cup {[src |-> s, val |-> v, seq |-> <<s, v>>]}
Recv == \E m \in msgs : msgs' = msgs \ {m}
Keep == msgs' = {m \in msgs : m.val > 0}
Both == \E m \in msgs : msgs' = msgs \cap {m, [src |-> 1, val |-> 0, seq |-> <<1, 0>>]}
Next == Send \/ Recv \/ Keep \/ Both
Inv1 == \A m \in msgs : m.src \in 1..3
Inv2 == [src |-> 1, val |-> 0, seq |-> <<1, 0>>] \notin msgs \/ Cardinality(msgs) >= 1
"#,
    cfg: "INIT Init\nNEXT Next\nINVARIANT Inv1 Inv2\n",
    shapes: None,
    not_native: &[],
};

const UNIONS: Case = Case {
    name: "Unions",
    body: r#"EXTENDS Naturals
VARIABLES msg, n
Init == msg = [type |-> "req", src |-> 1] /\ n = 0
Req == \E s \in 1..2 : msg' = [type |-> "req", src |-> s] /\ n' = n
Ack == msg.type = "req" /\ msg' = [type |-> "ack", dst |-> msg.src + 3, ok |-> TRUE, src |-> msg.src + 5] /\ n' = (n + 1) % 3
Src == msg' = msg /\ n' = msg.src % 4
Fld == msg' = msg /\ n' = IF msg.type = "ack" THEN msg.dst % 3 ELSE msg.src % 3
NoFld == msg' = msg /\ n' = IF msg.ok THEN 1 ELSE 2
Next == Req \/ Ack \/ Fld \/ NoFld \/ Src
Inv1 == msg.type \in {"req", "ack"}
Inv2 == msg.type = "ack" => msg.dst > 3
"#,
    cfg: "INIT Init\nNEXT Next\nINVARIANT Inv1 Inv2\n",
    shapes: None,
    not_native: &[],
};

fn recode_shapes() -> Vec<Shape> {
    vec![
        atoms(&["a", "b"]),
        atoms(&["a", "b", "c"]),
        Shape::Set { elem: Box::new(atoms(&["a", "b", "c"])), max_card: 3, witness: tlx_layout::SetWitness::Enumerated },
    ]
}

const RECODE: Case = Case {
    name: "Recode",
    body: r#"VARIABLES x, y, s
Init == x = "a" /\ y = "c" /\ s = {}
Swap == x' = y /\ y' = x /\ s' = s
Copy == y' = x /\ x' = x /\ s' = s \cup {x}
Turn == x' = (IF x = "a" THEN "b" ELSE "a") /\ y' = y /\ s' = s \cup {y}
Next == Swap \/ Copy \/ Turn
Inv1 == x \in s \/ x \notin s
Inv2 == y # "d"
"#,
    cfg: CFG,
    shapes: Some(recode_shapes),
    not_native: &[],
};

const QUANTIFIERS: Case = Case {
    name: "Quantifiers",
    body: r#"EXTENDS Naturals, FiniteSets
VARIABLES x, S
Init == x = 0 /\ S = {1}
All == \A i \in S : i # 7
Grow == x < 3 /\ x' = x + 1 /\ S' = S \cup {x + 1}
Pick == S # {} /\ x' = (CHOOSE i \in S : \A j \in S : i >= j) /\ S' = S
Each == (\A i \in 1..2 : x' \in {x, x + i} /\ x' = x) /\ S' = S
Ch == x' = (CHOOSE i \in 0..3 : i > x) /\ S' = S
Rep == (\A i \in 1..2 : i > x \/ i < 3) /\ x' = x /\ S' = S
Next == Grow \/ Pick \/ Each \/ Ch \/ Rep
Inv1 == All
Inv2 == \E i \in S : i = x \/ i # x
Inv3 == LET m == CHOOSE i \in S : TRUE IN m \in S
"#,
    cfg: "INIT Init\nNEXT Next\nINVARIANT Inv1 Inv2 Inv3\n",
    shapes: None,
    not_native: &[],
};

const ENABLED: Case = Case {
    name: "Enabled",
    body: r#"EXTENDS Naturals
VARIABLES x, y
Init == x = 0 /\ y = 0
A == x < 2 /\ x' = x + 1 /\ y' = y
B == y < x /\ y' = y + 1 /\ x' = x
Next == A \/ B
Inv1 == ENABLED A \/ x = 2
Inv2 == (ENABLED B) = (y < x)
Inv3 == ENABLED Next
"#,
    cfg: "INIT Init\nNEXT Next\nINVARIANT Inv1 Inv2 Inv3\n",
    shapes: None,
    not_native: &[],
};

const PRODUCTS: Case = Case {
    name: "Products",
    body: r#"EXTENDS Naturals, FiniteSets
CONSTANTS P
VARIABLES S, x, who, h
Init == S = {} /\ x = 0 /\ who \in P /\ h = [k \in P \X {0, 1} |-> 0]
Add == S' = S \cup {<<x, x % 2>>} /\ x' = (x + 1) % 3 /\ UNCHANGED <<who, h>>
Del == \E t \in S : S' = S \ {t} /\ UNCHANGED <<x, who, h>>
Mark == h[<<who, x % 2>>] < 2 /\ h' = [h EXCEPT ![<<who, x % 2>>] = @ + 1] /\ UNCHANGED <<S, x, who>>
Move == \E q \in P : who' = q /\ UNCHANGED <<S, x, h>>
Next == Add \/ Del \/ Mark \/ Move
Inv1 == <<x, 0>> \in S \/ <<x, 1>> \in S \/ Cardinality(S) <= 6
Inv2 == h[<<who, 1>>] <= 2
"#,
    cfg: "INIT Init\nNEXT Next\nCONSTANTS P = {p1, p2}\nINVARIANT Inv1 Inv2\n",
    shapes: None,
    not_native: &[],
};

const UNION_SETS: Case = Case {
    name: "UnionSets",
    body: r#"EXTENDS Naturals
CONSTANTS P
VARIABLES S, z
Init == S = {} /\ z = 0
Put == S' = S \cup {z} /\ z' = z
Step == z' = (IF z \in P THEN 0 ELSE IF z < 2 THEN z + 1 ELSE CHOOSE p \in P : TRUE) /\ S' = S
Other == \E p \in P : z' = p /\ S' = S
Del == z \in S /\ S' = S \ {z} /\ z' = z
Next == Put \/ Step \/ Other \/ Del
Inv1 == z \in S \/ z \notin S
Inv2 == \A p \in P : p \in S => z # 7
"#,
    cfg: "INIT Init\nNEXT Next\nCONSTANTS P = {p1, p2}\nINVARIANT Inv1 Inv2\n",
    shapes: None,
    not_native: &[],
};

#[test]
fn union_sets() {
    run(&UNION_SETS);
}

const RECURSION: Case = Case {
    name: "Recursion",
    body: r#"EXTENDS Naturals, Sequences, FiniteSets
VARIABLES S, q
RECURSIVE SumSet(_)
SumSet(X) == IF X = {} THEN 0 ELSE LET x == CHOOSE x \in X : TRUE IN x + SumSet(X \ {x})
RECURSIVE Rev(_)
Rev(t) == IF t = <<>> THEN <<>> ELSE Append(Rev(Tail(t)), Head(t))
IsInjective(f) == \A a, b \in DOMAIN f : f[a] = f[b] => a = b
SetToSeq(X) == CHOOSE f \in [1..Cardinality(X) -> X] : IsInjective(f)
Init == S = {} /\ q = <<>>
Add == \E i \in 0..3 : i \notin S /\ S' = S \cup {i} /\ q' = q
Del == \E i \in S : S' = S \ {i} /\ q' = q
Snap == q' = SetToSeq(S) /\ S' = S
Flip == q' = Rev(q) /\ S' = S
Count == \E i \in 0..2 : (\/ i \in S \/ i + 1 \in S) /\ S' = S \ {i} /\ q' = q
Next == Add \/ Del \/ Snap \/ Flip \/ Count
Inv1 == SumSet(S) <= 6
Inv2 == Len(Rev(q)) = Len(q)
"#,
    cfg: "INIT Init\nNEXT Next\nINVARIANT Inv1 Inv2\n",
    shapes: None,
    not_native: &[],
};

#[test]
fn recursion() {
    run(&RECURSION);
}

/// `FoldFunction` / `FoldSeq` unrolled over functions, records, tuples and
/// sequences: an order-sensitive operator, integer and record
/// accumulators that leave the ranges of the elements (DyadicRationals
/// sums, products that overflow on random states).
const FOLDS: Case = Case {
    name: "FoldCases",
    body: r#"EXTENDS Naturals, Sequences, Functions, SequencesExt, DyadicRationals
VARIABLES w, s, r
Mix(x, acc) == acc * 7 + x
Init == w = [i \in {"a", "b", "c"} |-> Zero] /\ s = <<>> /\ r = [lo |-> 1, hi |-> 2]
Throw == \E k \in {"a", "b", "c"} : w[k].den < 8 /\ w' = [w EXCEPT ![k] = IF @ = Zero THEN Half(One) ELSE Add(@, Half(@))] /\ s' = s /\ r' = r
Push == \E k \in 1..3 : Len(s) < 3 /\ FoldFunction(Mix, 0, s) % 4 # k /\ s' = Append(s, k) /\ w' = w /\ r' = r
Pop == s # <<>> /\ FoldSeq(Mix, 1, s) % 3 # 0 /\ s' = Tail(s) /\ w' = w /\ r' = r
Swap == r' = [lo |-> r.hi, hi |-> (r.lo + Len(s)) % 4] /\ w' = w /\ s' = s
Next == Throw \/ Push \/ Pop \/ Swap
Inv1 == LET t == FoldFunction(Add, Zero, w) IN t.num <= 3 * t.den
Inv2 == FoldFunction(Mix, 0, r) # 23 /\ FoldFunction(LAMBDA x, a : a * x.den, 1, w) < 4096
"#,
    cfg: "INIT Init\nNEXT Next\nINVARIANT Inv1 Inv2\n",
    shapes: None,
    not_native: &[],
};

#[test]
fn folds() {
    run(&FOLDS);
}

/// A recursive operator following pointers that terminates on the
/// reachable states (a chain) and recurses forever on random states with
/// a cycle: every tier reports the runaway recursion as an error.
const POINTER_CYCLES: Case = Case {
    name: "PointerCycles",
    body: r#"EXTENDS Naturals
VARIABLES nxt
RECURSIVE Dist(_)
Dist(n) == IF n = 0 THEN 0 ELSE 1 + Dist(nxt[n])
Init == nxt = [n \in 1..3 |-> n - 1]
Swap == nxt' = [nxt EXCEPT ![3] = IF @ = 2 THEN 1 ELSE 2, ![2] = IF @ = 1 THEN 0 ELSE 1]
Next == Swap
Inv == Dist(3) <= 3
"#,
    cfg: "INIT Init\nNEXT Next\nINVARIANT Inv\n",
    shapes: None,
    not_native: &[],
};

#[test]
fn pointer_cycles() {
    run(&POINTER_CYCLES);
}

/// Recursive function definitions as compiled functions: module
/// level and in LETs, branching recursion, captured operator parameters,
/// a captured LAMBDA with its captured local, domain checks.
const RECURSIVE_FNS: Case = Case {
    name: "RecursiveFns",
    body: r#"EXTENDS Naturals, Sequences
VARIABLES x, s
Fact[n \in Nat] == IF n = 0 THEN 1 ELSE n * Fact[n - 1]
FibTo(m) == LET F[i \in 0..m] == IF i < 2 THEN i ELSE F[i - 1] + F[i - 2] IN F[m]
SumSeq(q) == LET F[i \in 0..Len(q)] == IF i = 0 THEN 0 ELSE q[i] + F[i - 1] IN F[Len(q)]
MapSeq(q, Op(_)) == LET G[i \in 0..Len(q)] == IF i = 0 THEN << >> ELSE Append(G[i - 1], Op(q[i])) IN G[Len(q)]
SumSet(S) == LET H[T \in SUBSET S] == IF T = {} THEN 0 ELSE LET e == CHOOSE e \in T : TRUE IN e + H[T \ {e}] IN H[S]
Short[n \in 0..5] == IF n = 0 THEN 0 ELSE 1 + Short[n - 1]
Init == x = 0 /\ s = << >>
Grow == x < 9 /\ x' = x + 1 /\ s' = IF Len(s) < 4 THEN Append(s, x % 3) ELSE s
Mix == Len(s) > 0 /\ \E k \in 1..2 :
         /\ x' = (FibTo(x) + Fact[x % 8] + k) % 10
         /\ s' = MapSeq(Tail(s), LAMBDA v : (v + k + SumSeq(s)) % 3)
Next == Grow \/ Mix
Inv1 == SumSeq(s) <= 2 * Len(s) /\ SumSet({v + x : v \in {1, 2, 3}}) = 6 + 3 * x
Inv2 == x > 7 \/ Short[x] = x
"#,
    cfg: "INIT Init\nNEXT Next\nINVARIANT Inv1 Inv2\n",
    shapes: None,
    not_native: &[],
};

#[test]
fn recursive_fns() {
    run(&RECURSIVE_FNS);
}

fn bound_set_shapes() -> Vec<Shape> {
    let int = |lo, hi| Shape::Int { lo, hi };
    let rec = |fs: Vec<(&str, Shape)>| {
        let mut fs: Vec<(tlx_value::Sym, Shape)> = fs.into_iter().map(|(k, s)| (tlx_value::Sym::new(k), s)).collect();
        fs.sort_by_key(|f| f.0);
        Shape::Record(Arc::from(fs))
    };
    let mut arms = vec![rec(vec![("type", atoms(&["p", "v"]))]), rec(vec![("type", atoms(&["p", "v"])), ("v", int(0, 3))])];
    arms.sort_by_cached_key(|a| a.kind_key());
    vec![
        Shape::Set { elem: Box::new(int(0, 7)), max_card: 8, witness: tlx_layout::SetWitness::Enumerated },
        Shape::Set { elem: Box::new(int(1, 3)), max_card: 3, witness: tlx_layout::SetWitness::Enumerated },
        Shape::Set { elem: Box::new(Shape::Union(Arc::from(arms))), max_card: 10, witness: tlx_layout::SetWitness::Enumerated },
    ]
}

/// Bitsets with exact element shapes, as type-invariant bounds give them
/// (integers of a smaller range copied into a larger one, set maps
/// and filters over union-of-record elements, a constant record outside
/// the elements).
const BOUND_SETS: Case = Case {
    name: "BoundSets",
    body: r#"EXTENDS Naturals
VARIABLES S, T, m
Init == S = {} /\ T = {1} /\ m = {}
Copy == S' = T /\ T' = T /\ m' = m
Grow == \E i \in 1..3 : T' = T \cup {i} /\ S' = S /\ m' = m
Send == m' = m \cup {[type |-> "v", v |-> i] : i \in T} /\ S' = S /\ T' = T
Ping == m' = m \cup {[type |-> "p"]} /\ S' = S /\ T' = T
Keep == m' = {x \in m : x.type = "v"} /\ S' = S /\ T' = T
Next == Copy \/ Grow \/ Send \/ Ping \/ Keep
Inv1 == [type |-> "q"] \notin m
Inv2 == [type |-> "v", v |-> 7] \notin m
"#,
    cfg: "INIT Init\nNEXT Next\nINVARIANT Inv1 Inv2\n",
    shapes: Some(bound_set_shapes),
    not_native: &[],
};

#[test]
fn bound_sets() {
    run(&BOUND_SETS);
}

/// Unions of tuple arms discriminated by length: `<<>>` or
/// `<<node, round>>` vertices, a bitset of them and of pairs of them
/// (nested ranks), SUBSET iteration, `v[2]` and `Len` on the union, an IF
/// yielding either kind, recursive operators over them.
const TUPLE_UNIONS: Case = Case {
    name: "TupleUnions",
    body: r#"EXTENDS Integers, FiniteSets, Sequences
VARIABLES vs, es, log
Round(v) == IF v = <<>> THEN 0 ELSE v[2]
LeaderVertex(r) == IF r > 0 THEN <<IF r % 2 = 1 THEN "a" ELSE "b", r>> ELSE <<>>
RECURSIVE Reach(_, _)
Reach(S, d) == IF S = {} \/ d = 0 THEN {} ELSE
    LET next == {c \in vs : \E v \in S : <<v, c>> \in es} IN next \cup Reach(next, d - 1)
RECURSIVE Order(_)
Order(S) == IF S = {} THEN <<>> ELSE
    LET e == CHOOSE e \in S : \A f \in S : Round(e) <= Round(f)
    IN Append(Order(S \ {e}), e)
Init == vs = {<<>>} /\ es = {} /\ log = <<>>
Add(n, r) ==
    /\ <<n, r>> \notin vs
    /\ \E parents \in SUBSET {v \in vs : Round(v) = r - 1} :
        /\ parents # {}
        /\ vs' = vs \cup {<<n, r>>}
        /\ es' = es \cup {<<<<n, r>>, p>> : p \in parents}
        /\ log' = IF LeaderVertex(r - 1) \in parents
                     THEN Order((parents \cup Reach(parents, 4)) \ {<<>>})
                     ELSE log
Next == \E n \in {"a", "b"}, r \in 1..3 : Add(n, r)
Inv1 == \A v \in vs \ {<<>>} : Len(v) = 2 /\ Round(v) \in Nat \ {0}
Inv2 == \A e \in es : e = <<e[1], e[2]>> /\ {e[1], e[2]} \subseteq vs
Inv3 == \A i \in DOMAIN log : log[i] # <<>>
"#,
    cfg: "INIT Init\nNEXT Next\nINVARIANT Inv1 Inv2 Inv3\n",
    shapes: None,
    not_native: &[],
};

#[test]
fn tuple_unions() {
    run(&TUPLE_UNIONS);
}

/// Bitsets of records with a set-valued field (ranked through the field's
/// bitset) and `SetToSeq` of a set mapped from a temp.
const SET_FIELDS: Case = Case {
    name: "SetFields",
    body: r#"EXTENDS Naturals, FiniteSets, Sequences
VARIABLES net, hold, log
Clients == {"c1", "c2"}
Res == {"r1", "r2"}
IsInjective(f) == \A a, b \in DOMAIN f : f[a] = f[b] => a = b
SetToSeq(S) == CHOOSE f \in [1..Cardinality(S) -> S] : IsInjective(f)
Init == net = {} /\ hold = [c \in Clients |-> {}] /\ log = <<>>
Send(c, S) == S # {} /\ hold[c] = {} /\ net' = net \cup {[clt |-> c, rsrc |-> S]} /\ UNCHANGED <<hold, log>>
Recv == \E m \in net : m.rsrc \subseteq Res /\ hold' = [hold EXCEPT ![m.clt] = @ \cup m.rsrc] /\ net' = net \ {m} /\ UNCHANGED log
Note == Len(log) < 2 /\ log' = log \o SetToSeq({m.clt : m \in {x \in net : x.rsrc # {}}}) /\ UNCHANGED <<net, hold>>
Free(c) == hold[c] # {} /\ hold' = [hold EXCEPT ![c] = {}] /\ UNCHANGED <<net, log>>
Next == (\E c \in Clients, S \in SUBSET Res : Send(c, S)) \/ Recv \/ Note \/ (\E c \in Clients : Free(c))
Inv1 == \A m \in net : m.rsrc # {} /\ m.clt \in Clients
Inv2 == [clt |-> "c1", rsrc |-> hold["c1"]] \in net => hold["c1"] = {}
Inv3 == \E m \in net \cup {[clt |-> "c2", rsrc |-> Res]} : m.rsrc = Res \/ m.clt = "c1"
Sent == [][\E c \in Clients, S \in SUBSET Res : net' = net \cup {[clt |-> c, rsrc |-> S]} \/ net' = net \/ net' \subseteq net]_<<net, hold, log>>
"#,
    cfg: "INIT Init\nNEXT Next\nINVARIANT Inv1 Inv2 Inv3\nPROPERTY Sent\n",
    shapes: None,
    // An action iterates in TLC's order, which the encoded order of such
    // records is not: boxed iteration (a host region in mixed mode).
    not_native: &["action Recv"],
};

/// A record kept up to date with `:>` and `@@` (a map over its field names
/// whose values have different kinds: integers and a tuple), read with
/// `r.f`, updated through a CASE and 0-ary definitions standing for
/// operator calls; a recursive operator with a scalar result built from a
/// set of integers of unknown bounds; `CHOOSE` over records with a
/// sequence field (encoded order is not TLC's: one witness is taken,
/// several fail over to the interpreter); a sequence of records copied
/// into a message whose record shape has other integer ranges.
const HETERO_RECORDS: Case = Case {
    name: "HeteroRecords",
    body: r#"EXTENDS Integers, Sequences, FiniteSets, TLC
VARIABLES rec, hist, inbox, acks
Minimum(S) == IF S = {} THEN -1 ELSE CHOOSE n \in S : \A m \in S : n <= m
RECURSIVE FirstIdx(_, _, _)
FirstIdx(h, v, cur) == IF cur > Len(h) THEN cur
                       ELSE IF h[cur].val = v THEN Minimum({cur, FirstIdx(h, v, cur + 1)})
                       ELSE FirstIdx(h, v, cur + 1)
Inc(k) == k :> rec[k] + 1
Get(k) == k :> rec[k]
IncN == Inc("n")
Upd(tag) == rec' = (CASE tag = "push" -> IncN @@ Get("m") [] OTHER -> Get("n") @@ Inc("m")) @@ ("pc" :> <<tag, Len(hist)>>) @@ rec
Init == /\ rec = [n |-> 0, m |-> 0, pc |-> <<"init", 0>>]
        /\ hist = <<>> /\ inbox = <<>> /\ acks = {}
Push == /\ rec.n < 3 /\ \E v \in 1..2 : hist' = Append(hist, [val |-> v, ep |-> rec.n])
        /\ Upd("push") /\ UNCHANGED <<inbox, acks>>
Send == /\ Len(inbox) < 2 /\ rec.m < 3 /\ inbox' = Append(inbox, [kind |-> "h", hist |-> hist])
        /\ Upd("send") /\ UNCHANGED <<hist, acks>>
Ack == /\ hist # <<>> /\ rec.m < 3 /\ Cardinality(acks) < 3
       /\ \E v \in 1..2 : LET i == FirstIdx(hist, v, 1)
                          IN /\ i <= Len(hist)
                             /\ acks' = acks \cup {[id |-> v, at |-> hist[i].ep, h |-> SubSeq(hist, 1, i)]}
       /\ Upd("ack") /\ UNCHANGED <<hist, inbox>>
Pick == /\ acks # {}
        /\ LET a == CHOOSE a \in acks : a.id = 1 IN rec' = ("m" :> Len(a.h)) @@ rec
        /\ UNCHANGED <<hist, inbox, acks>>
Next == Push \/ Send \/ Ack \/ Pick
Inv1 == rec.n + rec.m <= 6 /\ rec.pc[1] \in {"init", "push", "send", "ack"}
Inv2 == \A a \in acks : a.at <= 3 /\ FirstIdx(hist, a.id, 1) >= 1
"#,
    cfg: "INIT Init\nNEXT Next\nINVARIANT Inv1 Inv2\n",
    shapes: None,
    not_native: &[],
};

#[test]
fn hetero_records() {
    run(&HETERO_RECORDS);
}

/// Existential binder narrowing: the compiled tier pushes a leading element
/// guard into a powerset bound (`SUBSET {e \in base : P(e)}`) and lowers a
/// necessary cardinality lower bound into the subsets enumeration. The diff
/// harness compares every successor, error and bailout with the interpreter.
const EXISTS_NARROW: Case = Case {
    name: "ExistsNarrow",
    body: r#"EXTENDS Naturals, FiniteSets
VARIABLES x, base
Init == x = {} /\ base = {1, 2, 3, 4, 5, 6, 7}
IsQuorum(Q) == Cardinality(Q) >= 3
IsEmptySet(Q) == Q = {}
Delivery ==
  \E E \in SUBSET base :
    /\ \A b \in E : b > 2
    /\ x' = E
    /\ base' = base
CardLower ==
  \E E \in SUBSET base :
    /\ Cardinality(E) >= 3
    /\ x' = E
    /\ base' = base
CardAndFilter ==
  \E E \in SUBSET base :
    /\ Cardinality(E) >= 2
    /\ \A b \in E : b > 2
    /\ x' = E
    /\ base' = base
CardUpper ==
  \E E \in SUBSET base :
    /\ Cardinality(E) <= 4
    /\ \A b \in E : b > 2
    /\ x' = E
    /\ base' = base
ImageLower ==
  \E E \in SUBSET base :
    /\ Cardinality({b : b \in E}) >= 3
    /\ x' = E
    /\ base' = base
QuorumHelper ==
  \E E \in SUBSET base :
    /\ IsQuorum({b : b \in E})
    /\ x' = E
    /\ base' = base
CardImage ==
  \E E \in SUBSET base :
    /\ Cardinality({0 : b \in E}) = 1
    /\ x' = E
    /\ base' = base
OverUniverse ==
  \E E \in SUBSET base :
    /\ Cardinality(E) >= 9
    /\ x' = E
    /\ base' = base
EmptyEq ==
  \E E \in SUBSET base :
    /\ E = {}
    /\ x' = E
    /\ base' = base
EmptyEqRev ==
  \E E \in SUBSET base :
    /\ {} = E
    /\ x' = E
    /\ base' = base
EmptySubset ==
  \E E \in SUBSET base :
    /\ E \subseteq {}
    /\ x' = E
    /\ base' = base
EmptyHelper ==
  \E E \in SUBSET base :
    /\ IsEmptySet(E)
    /\ x' = E
    /\ base' = base
NonEmptyNeq ==
  \E E \in SUBSET base :
    /\ E # {}
    /\ \A b \in E : b > 2
    /\ x' = E
    /\ base' = base
NonEmptyNotEq ==
  \E E \in SUBSET base :
    /\ ~({} = E)
    /\ x' = E
    /\ base' = base
NonEmptyNotSub ==
  \E E \in SUBSET base :
    /\ ~(E \subseteq {})
    /\ x' = E
    /\ base' = base
EmptyContra ==
  \E E \in SUBSET base :
    /\ E = {}
    /\ E # {}
    /\ x' = E
    /\ base' = base
EmptySubsetContra ==
  \E E \in SUBSET base :
    /\ E \subseteq {}
    /\ E # {}
    /\ x' = E
    /\ base' = base
Plain ==
  \E E \in SUBSET base :
    /\ base = base
    /\ \A b \in E : b > 2
    /\ x' = E
    /\ base' = base
Next ==
  \/ Delivery \/ CardLower \/ CardAndFilter \/ CardUpper \/ ImageLower
  \/ QuorumHelper \/ CardImage \/ OverUniverse
  \/ EmptyEq \/ EmptyEqRev \/ EmptySubset \/ EmptyHelper
  \/ NonEmptyNeq \/ NonEmptyNotEq \/ NonEmptyNotSub \/ EmptyContra \/ EmptySubsetContra
  \/ Plain
"#,
    cfg: CFG,
    shapes: None,
    not_native: &[],
};

/// A guard before the existential keeps it out of action splitting, so the
/// runtime/lowering paths must elide the unused `sndr` binder there: TLC would
/// run the body once per sender with identical successors.
const GUARDED_ELIDE: Case = Case {
    name: "GuardedElide",
    body: r#"EXTENDS Integers, FiniteSets
CONSTANT Proc, Msg
VARIABLES pc, bcastMsg, rcvdMsg
Init == pc = "RUN" /\ bcastMsg = {1, 3, 5} /\ rcvdMsg = {}
Receive ==
  pc # "STOP"
  /\ \E sndr \in Proc, msg \in Msg :
    /\ msg \in bcastMsg
    /\ msg \notin rcvdMsg
    /\ rcvdMsg' = rcvdMsg \cup {msg}
    /\ bcastMsg' = bcastMsg
    /\ pc' = pc
Next == Receive
"#,
    cfg: "CONSTANT Proc = {1, 2, 3, 4}\nCONSTANT Msg = {1, 2, 3, 4, 5, 6}\nINIT Init\nNEXT Next\n",
    shapes: None,
    not_native: &[],
};

const ALL: &[&Case] = &[
    &HETERO_RECORDS,
    &SCALARS,
    &BITSETS,
    &RECORDS,
    &FUNCTIONS,
    &SEQUENCES,
    &MAPS,
    &SORTED,
    &UNIONS,
    &RECODE,
    &QUANTIFIERS,
    &ENABLED,
    &PRODUCTS,
    &UNION_SETS,
    &RECURSION,
    &RECURSIVE_FNS,
    &BOUND_SETS,
    &TUPLE_UNIONS,
    &SET_FIELDS,
    &EXISTS_NARROW,
    &GUARDED_ELIDE,
];

#[test]
fn set_fields() {
    run(&SET_FIELDS);
}

#[test]
fn exists_narrow() {
    run(&EXISTS_NARROW);
}

#[test]
fn guarded_elide() {
    run(&GUARDED_ELIDE);
}

/// The narrowing must actually fire: `Delivery` enumerates subsets of the
/// filtered base, `CardLower` starts at cardinality 3, `CardAndFilter` does
/// both, and an unrecognized leading conjunct (`Plain`) leaves the powerset
/// alone.
#[test]
fn exists_binders_narrow_the_subsets_enumeration() {
    use tlx_compile::ir::{ExprKind, Stmt};
    fn sets(s: &Stmt, out: &mut Vec<ExprKind>) {
        match s {
            Stmt::Branches(bs) => bs.iter().for_each(|b| sets(b, out)),
            Stmt::Guard { cond, then } => {
                out.push(cond.kind.as_ref().clone());
                sets(then, out);
            }
            Stmt::If { cond, then, els } => {
                out.push(cond.kind.as_ref().clone());
                sets(then, out);
                sets(els, out);
            }
            Stmt::Then { first, paths } => {
                sets(first, out);
                paths.iter().for_each(|p| sets(&p.rest, out));
            }
            Stmt::Let { value, body, .. } => {
                out.push(value.kind.as_ref().clone());
                sets(body, out);
            }
            Stmt::ForEach { set, body, .. } => {
                out.push(set.kind.as_ref().clone());
                sets(body, out);
            }
            Stmt::Assign { value, body, .. } => {
                out.push(value.kind.as_ref().clone());
                sets(body, out);
            }
            Stmt::Repeat { set, body, rest, .. } => {
                out.push(set.kind.as_ref().clone());
                sets(body, out);
                sets(rest, out);
            }
            Stmt::Compose { first, second, paths, .. } => {
                sets(first, out);
                sets(second, out);
                paths.iter().for_each(|p| sets(&p.rest, out));
            }
            Stmt::Stop | Stmt::Emit | Stmt::Error(_) | Stmt::Count(_) => {}
        }
    }
    fn subsets(s: &Stmt) -> Vec<(u32, u32, bool)> {
        let mut kinds = Vec::new();
        sets(s, &mut kinds);
        kinds
            .into_iter()
            .filter_map(|k| match k {
                ExprKind::Subsets { set, min_card, max_card } => Some((min_card, max_card, matches!(&*set.kind, ExprKind::Filter { .. }))),
                _ => None,
            })
            .collect()
    }
    let src = module(EXISTS_NARROW.name, EXISTS_NARROW.body);
    let h = Harness::new(&src, CFG);
    let mut found = std::collections::BTreeMap::new();
    for (i, a) in h.actions.iter().enumerate() {
        if let Some(a) = a {
            found.insert(h.base.actions()[i].name.to_string(), subsets(&a.body));
        }
    }
    eprintln!("LAYOUT {:?}", h.layout.vars);
    assert_eq!(found["Delivery"], [(0, u32::MAX, true)], "element guard pushed into the SUBSET base: {found:?}");
    assert_eq!(found["CardLower"], [(3, u32::MAX, false)], "cardinality lower bound only: {found:?}");
    assert_eq!(found["CardAndFilter"], [(2, u32::MAX, true)], "both narrowings: {found:?}");
    assert_eq!(found["CardUpper"], [(0, 4, true)], "cardinality upper bound with the element guard: {found:?}");
    assert_eq!(found["ImageLower"], [(3, u32::MAX, false)], "image cardinality bound: {found:?}");
    assert_eq!(found["QuorumHelper"], [(3, u32::MAX, false)], "image bound through a helper: {found:?}");
    // An image's `= k` transfers only `|E| >= k`: all nonempty subsets pass.
    assert_eq!(found["CardImage"], [(1, u32::MAX, false)], "non-injective image keeps the upper sizes: {found:?}");
    // A lower bound above the element universe is a valid, empty range.
    assert_eq!(found["OverUniverse"], [(9, u32::MAX, false)], "quorum above the universe: {found:?}");
    assert_eq!(found["EmptyEq"], [], "E = {{}} witness-pins without Subsets loop: {found:?}");
    assert_eq!(found["EmptyEqRev"], [], "{{}} = E witness-pins without Subsets loop: {found:?}");
    assert_eq!(found["EmptySubset"], [(0, 0, false)], "E \\subseteq {{}} narrows max_card to 0: {found:?}");
    assert_eq!(found["EmptyHelper"], [], "helper IsEmptySet(E) witness-pins without Subsets loop: {found:?}");
    assert_eq!(found["NonEmptyNeq"], [(1, u32::MAX, true)], "E # {{}} narrows min_card to 1 and lets filter push: {found:?}");
    assert_eq!(found["NonEmptyNotEq"], [(1, u32::MAX, false)], "~({{}} = E) narrows min_card to 1: {found:?}");
    assert_eq!(found["NonEmptyNotSub"], [(1, u32::MAX, false)], "~(E \\subseteq {{}}) narrows min_card to 1: {found:?}");
    assert_eq!(found["EmptyContra"], [], "E = {{}} witness-pins even before E # {{}}: {found:?}");
    assert_eq!(found["EmptySubsetContra"], [(0, u32::MAX, false)], "contradictory subset/nonempty leaves bound unchanged: {found:?}");
    assert_eq!(found["Plain"], [(0, u32::MAX, false)], "the unrecognized leading conjunct must keep the powerset: {found:?}");
}

#[test]
fn products() {
    run(&PRODUCTS);
}

#[test]
fn scalars() {
    run(&SCALARS);
}

#[test]
fn bitsets() {
    run(&BITSETS);
}

#[test]
fn records() {
    run(&RECORDS);
}

#[test]
fn functions() {
    run(&FUNCTIONS);
}

#[test]
fn sequences() {
    run(&SEQUENCES);
}

#[test]
fn maps() {
    run(&MAPS);
}

#[test]
fn sorted_arrays() {
    run(&SORTED);
}

#[test]
fn unions() {
    run(&UNIONS);
}

#[test]
fn recode() {
    run(&RECODE);
}

#[test]
fn quantifiers() {
    run(&QUANTIFIERS);
}

#[test]
fn enabled() {
    run(&ENABLED);
}

/// The cases together exercise the IR node kinds of the encoded tier.
#[test]
fn ir_node_coverage() {
    let mut kinds = BTreeSet::new();
    for c in ALL {
        let src = module(c.name, c.body);
        let h = match c.shapes {
            Some(f) => Harness::with_shapes(&src, c.cfg, f()),
            None => Harness::new(&src, c.cfg),
        };
        kinds.extend(h.node_kinds());
    }
    let required = [
        "Assign",
        "Branches",
        "Emit",
        "ForEach",
        "Guard",
        "Repeat",
        "Count",
        "Error",
        "Const",
        "ConstWords",
        "Var",
        "Temp",
        "Not",
        "And",
        "Or",
        "If",
        "IntBin",
        "IntCmp",
        "Eq",
        "Exists",
        "Forall",
        "Choose",
        "Slice",
        "Index",
        "ExceptAt",
        "ExceptIndex",
        "BitMember",
        "BitSetOp",
        "BitCard",
        "Rank",
        "Concat",
        "BitSet",
        "SeqLen",
        "SeqIndex",
        "SeqTail",
        "SeqAppend",
        "SeqSub",
        "SeqFilter",
        "SeqConcat",
        "SortedOp",
        "SortedMember",
        "SortedInsert",
        "UnionField",
        "UnionFieldInt",
        "IntRange",
        "Filter",
        "MapSet",
        "RankFlat",
        "Recode",
        "RankUnion",
        "Lookup",
        "Fail",
        "NextVar",
        "Neg",
        "MapGet",
        "MapPut",
        "MapBuild",
        "MapMerge",
        "Enabled",
        "Call",
        "Collect",
    ];
    let missing: Vec<&str> = required.iter().copied().filter(|k| !kinds.contains(k)).collect();
    if verbose() {
        note(&format!("IR node kinds exercised: {kinds:?}"));
    }
    assert!(missing.is_empty(), "IR node kinds not exercised by any case: {missing:?}\nexercised: {kinds:?}");
}

/// Model-checking each case gives the same result (outcome, error message,
/// state counts, depth, trace length) in the interpreter and
/// `-compile` (`tlx_testkit::spec::assert_modes_agree`).
#[test]
fn tiers_agree() {
    for c in ALL {
        // (Fixed shapes are a harness concern; the tiers speculate their own.)
        let s = tlx_testkit::spec::assert_modes_agree(&module(c.name, c.body), c.cfg);
        if verbose() {
            note(&format!("{}: {s:?}", c.name));
        }
    }
}

// ---------------------------------------------------------------------------
// Hand-written IR: node forms the lowering does not produce today

/// `[f EXCEPT ![arg] = v]` whose index expression fails: TLC and the
/// interpreter report the error, generated C bails out (`TLX_ERR`), and the
/// IR executor must fail too rather than treat the failure as "not in the
/// domain" and return `f` unchanged (former divergence D1,
/// from the 2026-10 code-health review). The lowering currently
/// binds failing index expressions in a `Let` first, so only hand-written IR
/// reaches it.
#[test]
fn except_index_error_in_index() {
    use tlx_compile::ir::{ActionFn, Expr, ExprKind, IndexMap, IntOp, SlotLayout, Stmt, Ty};
    let src = module(
        "ExceptIndexErr",
        "EXTENDS Integers\nVARIABLE f\nInit == f = <<0, 0, 0>>\nBad == f' = [f EXCEPT ![1 \\div (f[1] - f[1])] = 1]\nNext == Bad\n",
    );
    let elem = Shape::Int { lo: 0, hi: 2 };
    let shapes = vec![Shape::Tuple(Arc::from(vec![elem.clone(), elem.clone(), elem.clone()]))];
    let h = Harness::with_ir(&src, CFG, shapes, &mut |t, actions| {
        let f = t.var_sid[0];
        let e = t.id(&elem);
        let lit = |i: i64| Expr::new(Ty::Int, ExprKind::Const(Value::Int(i)));
        let arg = Expr::new(Ty::Int, ExprKind::IntBin(IntOp::DivFloor, lit(1), lit(0)));
        let value = Expr::new(Ty::Enc(e), ExprKind::ConstWords(Arc::from(vec![1u64])));
        let except = ExprKind::ExceptIndex {
            base: Expr::new(Ty::Enc(f), ExprKind::Var(0)),
            arg,
            map: IndexMap::IntRange { lo: 1, n: 3 },
            slot: SlotLayout::of_fixed(&elem, 3),
            value,
        };
        let body = Stmt::Assign { var: 0, value: Expr::new(Ty::Enc(f), except), body: Box::new(Stmt::Emit) };
        actions[0] = Some(ActionFn { name: "Bad".into(), params: Vec::new(), temps: Vec::new(), body });
    });
    assert!(h.not_native().is_empty(), "{:?}", h.not_native());
    let rep = h.run_reachable(10);
    if verbose() {
        note(&rep.render());
    }
    rep.assert_ok("ExceptIndex with a failing index");
}

/// Empty maps decode as tuples: a non-integer EXCEPT key is a type error,
/// while absent keys in nonempty maps (and integer keys in empty maps) are ignored.
#[test]
fn empty_map_except_checks_key_type() {
    let src = module(
        "EmptyMapExcept",
        r#"EXTENDS Naturals, TLC
VARIABLE rec
Init == rec = <<>>
Bad == rec' = [rec EXCEPT !["m"] = 2]
Missing == rec' = [rec EXCEPT !["missing"] = 1 \div 0]
Next == Bad \/ Missing
"#,
    );
    let key = atoms(&["m", "missing"]);
    let h = Harness::with_shapes(
        &src,
        CFG,
        vec![Shape::Map {
            key: Box::new(key),
            range: Box::new(Shape::Int { lo: 0, hi: 2 }),
            max_card: 2,
            witness: tlx_layout::FcnWitness::Dynamic,
        }],
    );
    assert!(h.not_native().is_empty(), "{:?}", h.not_native());
    assert!(h.node_kinds().contains("MapPut"));
    let mut rep = h.run_reachable(10);
    h.run_random(&mut Rng::new(123), 100, &mut rep);
    rep.assert_ok("empty map EXCEPT key types");
}

#[test]
fn empty_map_integer_except_ignores_missing_key() {
    let src = module(
        "EmptyMapIntExcept",
        r#"EXTENDS Naturals
VARIABLE rec
Init == rec = <<>>
Next == rec' = [rec EXCEPT ![1] = 1 \div 0]
"#,
    );
    let h = Harness::with_shapes(
        &src,
        CFG,
        vec![Shape::Map {
            key: Box::new(Shape::Int { lo: 1, hi: 2 }),
            range: Box::new(Shape::Int { lo: 0, hi: 2 }),
            max_card: 2,
            witness: tlx_layout::FcnWitness::Interval,
        }],
    );
    assert!(h.not_native().is_empty(), "{:?}", h.not_native());
    h.run_reachable(10).assert_ok("integer EXCEPT key on an empty map");
}

#[test]
fn sorted_map_ops_merge_bias_and_except_semantics() {
    let src = module(
        "SortedMapSemantics",
        r#"EXTENDS Naturals, Sequences, FiniteSets, TLC
VARIABLES m, n
K(i) == [id |-> i * 1000, log |-> IF i = 0 THEN <<>> ELSE <<i>>]
Init == m = [k \in {} |-> 0] /\ n = 0
\* Right-side singleton merge must NOT overwrite existing key, and must still evaluate RHS on hit.
MergeRight == n < 3 /\ m' = m @@ (K(n) :> 1) /\ n' = n + 1
MergeRightHit == K(0) \in DOMAIN m /\ m' = m @@ (K(0) :> 9) /\ n' = n
MergeRightErr == K(0) \in DOMAIN m /\ m' = m @@ (K(0) :> (1 \div 0)) /\ n' = n
\* Left-side singleton merge DOES overwrite existing key.
MergeLeftHit == K(0) \in DOMAIN m /\ m' = (K(0) :> 2) @@ m /\ n' = n
\* Absent key on EXCEPT skips value evaluation (1 \div 0 must not fire).
ExceptAbsent == m' = [m EXCEPT ![K(4)] = 1 \div 0] /\ n' = n
ExceptPresent == \E k \in DOMAIN m : m[k] < 3 /\ m' = [m EXCEPT ![k] = @ + 1] /\ n' = n
MergeGeneral == n < 3 /\ m' = m @@ [k \in {K(n), K(0)} |-> 3] /\ n' = n + 1
Rebuild == \E k \in DOMAIN m : m' = [j \in DOMAIN m \ {k} |-> m[j]] /\ n' = n
Next == MergeRight \/ MergeRightHit \/ MergeRightErr \/ MergeLeftHit \/ ExceptAbsent \/ ExceptPresent \/ MergeGeneral \/ Rebuild
Inv == Cardinality(DOMAIN m) <= 4 /\ (DOMAIN m # {} => \E k \in DOMAIN m : m[k] \in 0..3)
"#,
    );
    let h = Harness::new(&src, "INIT Init\nNEXT Next\nINVARIANT Inv\n");
    assert!(h.not_native().is_empty(), "{:?}", h.not_native());
    assert!(h.node_kinds().contains("SortedMapPut"));
    assert!(h.node_kinds().contains("SortedMapMerge"));
    assert!(h.node_kinds().contains("SortedMapBuild"));
    assert!(h.node_kinds().contains("SortedMapDom"));
    assert!(h.node_kinds().contains("SortedMapKeys"));
    let mut rep = h.run_reachable(100);
    h.run_random(&mut Rng::new(77), 150, &mut rep);
    rep.assert_ok("sorted map semantics");
}

#[test]
fn sorted_map_empty_dynamic_witness_except() {
    let src = module(
        "SortedMapDynWitness",
        r#"EXTENDS Naturals, Sequences, TLC
VARIABLE m
K(i) == [id |-> i * 1000, log |-> IF i = 0 THEN <<>> ELSE <<i>>]
Init == m = <<>>
Bad == m' = [m EXCEPT ![K(0)] = 1]
Missing == m' = [m EXCEPT ![K(1)] = 1 \div 0]
Fill == m' = (K(0) :> 1)
Next == Bad \/ Missing \/ Fill
"#,
    );
    let key = Shape::Record(
        vec![
            (tlx_value::Sym::new("id"), Shape::Int { lo: 0, hi: 5000 }),
            (tlx_value::Sym::new("log"), Shape::Seq { elem: Box::new(Shape::Int { lo: 0, hi: 5 }), max_len: 2 }),
        ]
        .into(),
    );
    let h = Harness::with_shapes(
        &src,
        CFG,
        vec![Shape::Map {
            key: Box::new(key),
            range: Box::new(Shape::Int { lo: 0, hi: 2 }),
            max_card: 3,
            witness: tlx_layout::FcnWitness::Dynamic,
        }],
    );
    assert!(h.not_native().is_empty(), "{:?}", h.not_native());
    assert!(h.node_kinds().contains("SortedMapPut"));
    let mut rep = h.run_reachable(20);
    h.run_random(&mut Rng::new(321), 100, &mut rep);
    rep.assert_ok("sorted map dynamic witness EXCEPT");
}

#[test]
fn sorted_map_non_order_safe_key_choose_order() {
    let src = module(
        "SortedMapOrderedKeys",
        r#"EXTENDS Naturals, TLC
VARIABLES m, chosen
\* Key contains a bitset (not order_safe) + large Int (>4096 universe -> sorted map).
K(s, i) == [s |-> s, id |-> i * 1000]
Init == m = (K({2}, 1) :> 1) @@ (K({1, 2}, 0) :> 2) @@ (K({1}, 2) :> 3) /\ chosen = 0
Pick == chosen' = m[CHOOSE k \in DOMAIN m : TRUE] /\ UNCHANGED m
Drop == \E k \in DOMAIN m : m' = [j \in DOMAIN m \ {k} |-> m[j]] /\ chosen' = chosen
Next == Pick \/ Drop
"#,
    );
    let mut fields = vec![
        (tlx_value::Sym::new("id"), Shape::Int { lo: 0, hi: 5000 }),
        (
            tlx_value::Sym::new("s"),
            Shape::Set { elem: Box::new(Shape::Int { lo: 1, hi: 2 }), max_card: 2, witness: tlx_layout::SetWitness::Enumerated },
        ),
    ];
    fields.sort_by_key(|f| f.0);
    let map_shape = Shape::Map {
        key: Box::new(Shape::Record(fields.into())),
        range: Box::new(Shape::Int { lo: 0, hi: 3 }),
        max_card: 4,
        witness: tlx_layout::FcnWitness::Enumerated,
    };
    let h = Harness::with_shapes(&src, CFG, vec![map_shape, Shape::Int { lo: 0, hi: 3 }]);
    assert!(h.not_native().is_empty(), "{:?}", h.not_native());
    assert!(h.node_kinds().contains("SortedMapKeys"));
    h.run_reachable(30).assert_ok("sorted map ordered CHOOSE iteration");
}

#[test]
fn sorted_map_witness_distinct_const_keys() {
    let src = module(
        "SortedMapWitnessKeys",
        r#"EXTENDS Naturals, Sequences, TLC
VARIABLE m
K1 == CHOOSE f \in {1 :> 1} : TRUE
Init == m = [k \in {} |-> 0]
Next == \/ m' = (<<1>> :> 10) @@ (<<1, 2>> :> 20)
        \/ m' = [m EXCEPT ![K1] = 99]
        \/ m' = [m EXCEPT ![[i \in {1} |-> 1]] = 77]
Inv == (DOMAIN m = {}) \/ (([i \in {1} |-> 1] \in DOMAIN m) /\ (K1 \in DOMAIN m) /\ m[K1] >= 10 /\ m[[i \in {1} |-> 1]] >= 10)
"#,
    );
    let map_shape = Shape::Map {
        key: Box::new(Shape::Seq { elem: Box::new(Shape::Int { lo: 1, hi: 2 }), max_len: 2 }),
        range: Box::new(Shape::Int { lo: 0, hi: 100 }),
        max_card: 3,
        witness: tlx_layout::FcnWitness::Enumerated,
    };
    let h = Harness::with_shapes(&src, "INIT Init\nNEXT Next\nINVARIANT Inv\n", vec![map_shape]);
    assert!(h.not_native().is_empty(), "{:?}", h.not_native());
    assert!(h.node_kinds().contains("SortedMapMember"));
    assert!(h.node_kinds().contains("SortedMapGet"));
    assert!(h.node_kinds().contains("SortedMapPut"));
    h.run_reachable(20).assert_ok("sorted map witness-distinct constant keys");
}

#[test]
fn sorted_map_keys_with_bitset_universe_and_ordered_set() {
    // Key has bitset_universe(&key) == Some(4) while failing dense_map_dims
    // (!map_key_ok due to Set field). Exercise SortedMapKeys and OrderedSet on
    // the exact same key shape in both lowering orders so shared order_plans
    // caching cannot poison either consumer.
    for (name, actions) in [
        (
            "SortedMapFirst",
            r#"PickMap == DOMAIN m # {} /\ chosen' = (CHOOSE k \in DOMAIN m : TRUE) /\ UNCHANGED <<m, s>>
PickSet == s # {} /\ chosen' = (CHOOSE k \in s : TRUE) /\ UNCHANGED <<m, s>>
Next == Fill \/ PickMap \/ PickSet"#,
        ),
        (
            "OrderedSetFirst",
            r#"PickSet == s # {} /\ chosen' = (CHOOSE k \in s : TRUE) /\ UNCHANGED <<m, s>>
PickMap == DOMAIN m # {} /\ chosen' = (CHOOSE k \in DOMAIN m : TRUE) /\ UNCHANGED <<m, s>>
Next == Fill \/ PickSet \/ PickMap"#,
        ),
    ] {
        let src = module(
            name,
            &format!(
                r#"EXTENDS Naturals, TLC
VARIABLES m, s, chosen
K(x) == [s |-> x]
Init == m = [k \in {{}} |-> 0] /\ s = {{K({{1}}), K({{2}}), K({{1, 2}})}} /\ chosen = K({{1}})
Fill == m' = (K({{2}}) :> 1) @@ (K({{1, 2}}) :> 2) @@ (K({{1}}) :> 3) /\ UNCHANGED <<s, chosen>>
{actions}
"#
            ),
        );
        let key = Shape::Record(
            vec![(
                tlx_value::Sym::new("s"),
                Shape::Set { elem: Box::new(Shape::Int { lo: 1, hi: 2 }), max_card: 2, witness: tlx_layout::SetWitness::Enumerated },
            )]
            .into(),
        );
        assert!(tlx_layout::layout::bitset_universe(&key).is_some());
        let map_shape = Shape::Map {
            key: Box::new(key.clone()),
            range: Box::new(Shape::Int { lo: 0, hi: 3 }),
            max_card: 4,
            witness: tlx_layout::FcnWitness::Enumerated,
        };
        let set_shape = Shape::Set { elem: Box::new(key.clone()), max_card: 4, witness: tlx_layout::SetWitness::Enumerated };
        let h = Harness::with_shapes(&src, CFG, vec![map_shape, set_shape, key]);
        assert!(h.not_native().is_empty(), "{name}: {:?}", h.not_native());
        assert!(h.node_kinds().contains("SortedMapKeys"), "{name}");
        assert!(h.node_kinds().contains("OrderedSet"), "{name}");
        h.run_reachable(20).assert_ok(name);
    }
}

#[test]
fn sorted_map_dynamic_witness_boundary_typed_eq() {
    // At dims.words() == MAX_MAP_WORDS (4096 = 32 bitset + 2032 * 2 tuple words),
    // FcnWitness::Dynamic adds 1 word (4097 > 4096 -> SortedMap), whereas
    // stripping witness to Enumerated (4096 <= 4096) flips to DenseMap.
    let src = module(
        "SortedMapBoundaryEq",
        r#"EXTENDS Naturals, TLC
VARIABLES m, n
T(x) == <<x, x + 1, x + 2>>
Init == m = <<>> /\ n = [k \in {} |-> T(0)]
Next == \/ m' = (1 :> T(0)) /\ n' = [k \in 1..1 |-> T(0)]
        \/ m' = (1 :> T(0)) @@ (2 :> T(1)) /\ n' = (1 :> T(0)) @@ (2 :> T(1))
Inv == (m = n) \/ (m # n)
"#,
    );
    let big_int = Shape::Int { lo: 0, hi: 1_000_000_000 };
    let range = Shape::Tuple(vec![big_int.clone(), big_int.clone(), big_int].into());
    assert_eq!(tlx_layout::layout::words(&range), 2);
    let dyn_map = Shape::Map {
        key: Box::new(Shape::Int { lo: 1, hi: 2032 }),
        range: Box::new(range),
        max_card: 2,
        witness: tlx_layout::FcnWitness::Dynamic,
    };
    assert!(matches!(tlx_layout::layout::MapRepr::of(&dyn_map), Some(tlx_layout::layout::MapRepr::Sorted(_))));
    let h = Harness::with_shapes(&src, "INIT Init\nNEXT Next\nINVARIANT Inv\n", vec![dyn_map.clone(), dyn_map]);
    h.run_reachable(10).assert_ok("sorted map dynamic witness boundary typed_eq");
}

#[test]
fn dyn_scalar_convert_and_eq_exec_vs_native() {
    let src = module(
        "DynScalarExecVsNative",
        r#"EXTENDS Integers
VARIABLES d, out
Init == d = 0 /\ out = 0
ToBool == d = TRUE /\ out' = (IF d THEN 1 ELSE 0) /\ d' = FALSE
ToInt == d = 0 /\ out' = d + 1 /\ d' = 5
ToStr == d = 5 /\ out' = 2 /\ d' = "str"
FromStr == d = "str" /\ out' = 3 /\ d' = TRUE
Next == ToBool \/ ToInt \/ ToStr \/ FromStr
InvGuard == (d = TRUE) => (d /\ TRUE)
InvAdd == (d = 5) => (d + 1 = 6)
InvRev == (5 = d) <=> (d = 5)
"#,
    );
    let h = Harness::with_shapes(
        &src,
        "INIT Init\nNEXT Next\nINVARIANTS InvGuard InvAdd InvRev\n",
        vec![Shape::Dyn, Shape::Int { lo: 0, hi: 10 }],
    );
    assert!(!h.node_kinds().contains("RefOp"), "unexpected RefOp: {:?}", h.node_kinds());
    assert!(h.node_kinds().contains("Convert"), "missing Convert: {:?}", h.node_kinds());
    let mut rep = h.run_reachable(30);
    for d in [Value::Int(0), Value::Int(5), Value::Bool(true), Value::Bool(false), Value::str("str")] {
        h.check_state(&[d, Value::Int(1)], &mut rep);
    }
    rep.assert_ok("dyn scalar exec vs native");
    let (exec, native) = rep.totals();
    assert!(exec.agree > 0 && native.agree > 0, "{}", rep.render());
    assert_eq!(exec.wrong + native.wrong, 0, "{}", rep.render());
}

#[test]
fn table_driven_dispatch_40_exec_vs_native() {
    use std::fmt::Write as _;
    use tlx_compile::enc::EncModel;
    use tlx_layout::Layout;
    use tlx_runtime::{explore, Options, Outcome};

    let n = 40usize;
    let mut body = String::from("EXTENDS Integers, Sequences, TLC\nVARIABLES x, y, b\nInit == x = 0 /\\ y = 0 /\\ b = FALSE\n");
    for i in 0..n {
        let parity = if i % 2 == 0 { "TRUE" } else { "FALSE" };
        if i == 19 {
            writeln!(body, "A{i} == x < 2 /\\ x' = x + 1 /\\ y' = Len(ToString(x)) + {i} /\\ b' = {parity}").unwrap();
        } else {
            writeln!(body, "A{i} == x < 2 /\\ x' = x + 1 /\\ y' = {i} /\\ b' = {parity}").unwrap();
        }
        writeln!(body, "Inv{i} == y # {}", i + 100).unwrap();
        writeln!(body, "AP{i} == [][y' >= 0 /\\ y' # {}]_<<x, y, b>>", i + 100).unwrap();
    }
    let disj = (0..n).map(|i| format!("A{i}")).collect::<Vec<_>>().join(" \\/ ");
    writeln!(body, "Next == {disj}").unwrap();
    let mut cfg = String::from("INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n");
    for i in 0..n {
        writeln!(cfg, "INVARIANT Inv{i}\nPROPERTY AP{i}").unwrap();
    }
    let src = module("TableDispatch40", &body);
    let shapes = vec![Shape::Int { lo: 0, hi: 2 }, Shape::Int { lo: 0, hi: 40 }, Shape::Bool];
    let h = Harness::with_shapes(&src, &cfg, shapes.clone());
    assert_eq!(h.not_native(), vec!["action A19".to_string()]);
    let rep = h.run_reachable(60);
    rep.assert_ok("table-driven dispatch >32 exec vs native");
    let (exec, native) = rep.totals();
    assert!(exec.agree > 0 && native.agree > 0, "{}", rep.render());

    // Paranoid EncModel parity across closure, C, and JIT on the sparse 40-action model.
    let base = Arc::new(tlx_testkit::spec::load(&src, &cfg));
    let layout = Arc::new(Layout::new(shapes));
    let opts = Options { workers: 1, check_deadlock: false, ..Default::default() };
    let interp = explore(&*base, &opts);
    assert_eq!(interp.outcome, Outcome::Ok);
    for (label, settings) in crate::support::backends(true) {
        let model = EncModel::new(base.clone(), layout.clone(), vec![], &settings);
        let got = explore(&model, &opts);
        assert_eq!(got.outcome, Outcome::Ok, "{label} sparse 40-action paranoid");
        assert_eq!(got.stats.distinct, interp.stats.distinct, "{label} distinct mismatch");
    }
}

#[test]
fn action_template_40000_single_template_exact_action_ids() {
    crate::action_templates::assert_40000_single_template_exact_action_ids();
}

#[test]
fn div_naturals_and_integers_32bit_boundary_matrix_all_backends() {
    use tlx_layout::Layout;
    use tlx_runtime::{Model, Outcome};

    let vals: [i64; 10] = [i32::MIN as i64, i32::MIN as i64 + 1, -7, -2, -1, 0, 1, 2, 7, i32::MAX as i64];
    let int32 = Shape::Int { lo: i32::MIN as i64, hi: i32::MAX as i64 };

    // 1. Naturals!\div (`IntOp::DivNat`) across all 10x10 32-bit boundary pairs,
    // including `(-2147483648) \div (-1) = -2147483648` and subsequent `+ 0`
    // (which would overflow if a backend returned `+2147483648`).
    let nat_src = module(
        "DivNatBoundary",
        r#"EXTENDS Naturals
VARIABLES a, b, q
Min32 == (0 - 2147483647) - 1
Init == a = Min32 /\ b = 0 - 1 /\ q = 0
DivStep == q' = a \div b /\ UNCHANGED <<a, b>>
DivAddZero == q' = (a \div b) + 0 /\ UNCHANGED <<a, b>>
Next == DivStep \/ DivAddZero
InvMinWrap == (a = Min32 /\ b = 0 - 1) => ((a \div b) = Min32 /\ ((a \div b) + 0) = Min32)
InvNonZero == b # 0 => ((a \div b) + 0) = (a \div b)
"#,
    );
    let nat_cfg = "INIT Init\nNEXT Next\nINVARIANTS InvMinWrap InvNonZero\n";
    let nat_shapes = vec![int32.clone(), int32.clone(), int32.clone()];
    let nat_h = Harness::with_shapes(&nat_src, nat_cfg, nat_shapes.clone());
    assert!(!nat_h.base.ip.div_is_floor(), "EXTENDS Naturals must use DivNat, not DivFloor");
    assert!(nat_h.not_native().is_empty(), "DivNat not native: {:?}", nat_h.not_native());
    assert!(nat_h.c_src.contains("if (!tlx_divn("), "expected generated C action/invariant to call tlx_divn:\n{}", nat_h.dump("DivStep"));

    let mut nat_rep = nat_h.run_reachable(20);
    for &a in &vals {
        for &b in &vals {
            nat_h.check_state(&[Value::Int(a), Value::Int(b), Value::Int(0)], &mut nat_rep);
        }
    }
    nat_rep.assert_ok("Naturals!\\div 32-bit boundary matrix (exec vs C)");
    let (ne, nn) = nat_rep.totals();
    assert!(ne.agree > 0 && nn.agree > 0 && ne.both_fail > 0 && nn.both_fail > 0, "{}", nat_rep.render());

    // Direct C vs JIT comparison across every single 10x10 pair on actions and invariants.
    #[cfg(feature = "jit")]
    {
        let verified =
            tlx_compile::verify::Program::new(&nat_h.typing, nat_h.init.as_ref(), &nat_h.actions, &nat_h.invariants, &nat_h.aprops)
                .expect("verified DivNat IR");
        let jit = tlx_compile::jit::library(&verified, None, None, nat_h.base.action_names(), nat_h.base.invariant_names())
            .expect("JIT DivNat library");
        let c_lib = nat_h.lib.as_ref().expect("C DivNat library");
        for &a in &vals {
            for &b in &vals {
                let s = nat_h.encode(&[Value::Int(a), Value::Int(b), Value::Int(0)]).expect("enc");
                let expected = tlx_value::arith::div_naturals(a, b);
                for act in 0..2u32 {
                    let (mut co, mut jo) = (Vec::new(), Vec::new());
                    let cr = c_lib.next_flat(&s, act, &mut co);
                    let jr = jit.lib.next_flat(&s, act, &mut jo);
                    assert_eq!((cr.rc, cr.states, &co), (jr.rc, jr.states, &jo), "DivNat act {act} on ({a}, {b})");
                    match expected {
                        Ok(q) => {
                            assert_eq!(
                                cr.rc,
                                tlx_native::native::OK,
                                "DivNat act {act} ({a}, {b}) rc\nIR:\n{}\nC:\n{}",
                                nat_h.dump("DivStep"),
                                nat_h.c_src
                            );
                            assert_eq!(cr.states, 1);
                            assert_eq!(nat_h.layout.decode_var(2, &co), Value::Int(q), "DivNat act {act} ({a}, {b}) value");
                        }
                        Err(_) => {
                            assert_eq!(cr.rc, tlx_native::native::ERR, "DivNat act {act} ({a}, {b}) should err");
                        }
                    }
                }
                for inv in 0..2u32 {
                    let cr = c_lib.invariant_raw(&s, inv);
                    let jr = jit.lib.invariant_raw(&s, inv);
                    assert_eq!(cr, jr, "DivNat inv {inv} on ({a}, {b})");
                    assert_eq!(cr, 1, "DivNat inv {inv} on ({a}, {b}) should hold");
                }
            }
        }
    }

    let nat_layout = Arc::new(Layout::new(nat_shapes));
    let nat_explore = crate::support::assert_explore_all_backends_and_paranoid(&nat_src, nat_cfg, &nat_layout, "DivNat MIN / -1");
    assert_eq!(nat_explore.outcome, Outcome::Ok);

    // 2. Integers!\div (`IntOp::DivFloor`) across the same 10x10 matrix:
    // `i32::MIN \div -1` MUST error (overflow), matching `arith::div_floor`.
    let int_src = module(
        "DivFloorBoundary",
        r#"EXTENDS Integers
VARIABLES a, b, q
Min32 == (0 - 2147483647) - 1
Init == a = -7 /\ b = 2 /\ q = 0
DivStep == q' = a \div b /\ UNCHANGED <<a, b>>
Next == DivStep
InvCheck == (b # 0 /\ ~(a = Min32 /\ b = -1)) => ((a \div b) + 0) = (a \div b)
"#,
    );
    let int_cfg = "INIT Init\nNEXT Next\nINVARIANT InvCheck\n";
    let int_shapes = vec![int32.clone(), int32.clone(), int32];
    let int_h = Harness::with_shapes(&int_src, int_cfg, int_shapes.clone());
    assert!(int_h.base.ip.div_is_floor(), "EXTENDS Integers must use DivFloor");
    assert!(int_h.not_native().is_empty(), "DivFloor not native: {:?}", int_h.not_native());
    assert!(int_h.c_src.contains("if (!tlx_divf("), "expected generated C to call tlx_divf");

    let mut int_rep = int_h.run_reachable(20);
    for &a in &vals {
        for &b in &vals {
            int_h.check_state(&[Value::Int(a), Value::Int(b), Value::Int(0)], &mut int_rep);
        }
    }
    int_rep.assert_ok("Integers!\\div 32-bit boundary matrix (exec vs C)");
    let (ie, inat) = int_rep.totals();
    assert!(ie.agree > 0 && inat.agree > 0 && ie.both_fail > 0 && inat.both_fail > 0, "{}", int_rep.render());

    #[cfg(feature = "jit")]
    {
        let verified =
            tlx_compile::verify::Program::new(&int_h.typing, int_h.init.as_ref(), &int_h.actions, &int_h.invariants, &int_h.aprops)
                .expect("verified DivFloor IR");
        let jit = tlx_compile::jit::library(&verified, None, None, int_h.base.action_names(), int_h.base.invariant_names())
            .expect("JIT DivFloor library");
        let c_lib = int_h.lib.as_ref().expect("C DivFloor library");
        for &a in &vals {
            for &b in &vals {
                let s = int_h.encode(&[Value::Int(a), Value::Int(b), Value::Int(0)]).expect("enc");
                let (mut co, mut jo) = (Vec::new(), Vec::new());
                let cr = c_lib.next_flat(&s, 0, &mut co);
                let jr = jit.lib.next_flat(&s, 0, &mut jo);
                assert_eq!((cr.rc, cr.states, &co), (jr.rc, jr.states, &jo), "DivFloor on ({a}, {b})");
                match tlx_value::arith::div_floor(a, b) {
                    Ok(q) => {
                        assert_eq!(cr.rc, tlx_native::native::OK, "DivFloor ({a}, {b}) rc");
                        assert_eq!(int_h.layout.decode_var(2, &co), Value::Int(q), "DivFloor ({a}, {b}) value");
                    }
                    Err(_) => {
                        assert_eq!(cr.rc, tlx_native::native::ERR, "DivFloor ({a}, {b}) should err");
                    }
                }
            }
        }
    }

    let int_layout = Arc::new(Layout::new(int_shapes));
    let int_explore = crate::support::assert_explore_all_backends_and_paranoid(&int_src, int_cfg, &int_layout, "DivFloor boundary");
    assert_eq!(int_explore.outcome, Outcome::Ok);
}

#[test]
fn except_at_base_before_value_order_small_and_wide() {
    use tlx_layout::Layout;
    use tlx_runtime::Outcome;

    // Cover <= 4-word (packed bitfields and 2-word records), > 4-word (6-word),
    // and > MAX_SSA_WORDS (18-word) records, including stale-read chained EXCEPTs
    // that force `Plan::Copy` fallback into `cgen/expr/sequences.rs` and
    // `jit/expr/sequences.rs` `ExceptAt` emission.
    let src = module(
        "ExceptAtOrder",
        r#"EXTENDS Integers
VARIABLES mode, small, packed, medium, wide
W(n) == <<n, 0>>
Init ==
  /\ mode = 0
  /\ small = [a |-> W(1), b |-> W(2)]
  /\ packed = [flag |-> FALSE, tag |-> 0]
  /\ medium = [f1 |-> W(1), f2 |-> W(2), f3 |-> W(3), f4 |-> W(4), f5 |-> W(5), f6 |-> W(6)]
  /\ wide = [
       w01 |-> W(1), w02 |-> W(2), w03 |-> W(3), w04 |-> W(4), w05 |-> W(5), w06 |-> W(6),
       w07 |-> W(7), w08 |-> W(8), w09 |-> W(9), w10 |-> W(10), w11 |-> W(11), w12 |-> W(12),
       w13 |-> W(13), w14 |-> W(14), w15 |-> W(15), w16 |-> W(16), w17 |-> W(17), w18 |-> W(18)
     ]

Step ==
  /\ mode < 2
  /\ mode' = mode + 1
  /\ small' = [small EXCEPT !.a = W(@[1] + 1), !.b = W(@[1] + 1)]
  /\ packed' = [packed EXCEPT !.flag = ~@, !.tag = (@ + 1) % 3]
  /\ medium' = [medium EXCEPT !.f1 = W(@[1] + 1), !.f6 = W(@[1] + 1)]
  /\ wide' = [wide EXCEPT !.w01 = W(@[1] + 1), !.w18 = W(@[1] + 1)]

\* Stale-read chained EXCEPT forces `inplace::plan` to fall back to `Plan::Copy`
\* for the outer `ExceptAt`, directly hitting `cgen/expr/sequences.rs` and
\* `jit/expr/sequences.rs` `ExceptAt`.
StaleSmall ==
  /\ mode = 0
  /\ mode' = 1
  /\ small' = LET t == [small EXCEPT !.a = W(5)] IN [[t EXCEPT !.b = W(9)] EXCEPT !.a = t.b]
  /\ UNCHANGED <<packed, medium, wide>>

StalePacked ==
  /\ mode = 0
  /\ mode' = 1
  /\ packed' = LET t == [packed EXCEPT !.flag = TRUE] IN [[t EXCEPT !.tag = 2] EXCEPT !.flag = (t.tag = 0)]
  /\ UNCHANGED <<small, medium, wide>>

StaleMedium ==
  /\ mode = 0
  /\ mode' = 1
  /\ medium' = LET t == [medium EXCEPT !.f1 = W(10)] IN [[t EXCEPT !.f2 = W(20)] EXCEPT !.f3 = t.f2]
  /\ UNCHANGED <<small, packed, wide>>

StaleWide ==
  /\ mode = 0
  /\ mode' = 1
  /\ wide' = LET t == [wide EXCEPT !.w01 = W(40)] IN [[t EXCEPT !.w02 = W(50)] EXCEPT !.w03 = t.w02]
  /\ UNCHANGED <<small, packed, medium>>

\* Base fails vs value fails on <= 4-word and > MAX_SSA_WORDS ExceptAt.
BaseFailSmall ==
  /\ mode = 1
  /\ small' = [(IF (1 \div 0) = 0 THEN small ELSE small) EXCEPT !.a = W(7)]
  /\ UNCHANGED <<mode, packed, medium, wide>>

ValFailSmall ==
  /\ mode = 1
  /\ small' = [small EXCEPT !.a = W(1 \div 0)]
  /\ UNCHANGED <<mode, packed, medium, wide>>

BaseFailWide ==
  /\ mode = 1
  /\ wide' = [(IF (1 \div 0) = 0 THEN wide ELSE wide) EXCEPT !.w01 = W(7)]
  /\ UNCHANGED <<mode, small, packed, medium>>

ValFailWide ==
  /\ mode = 1
  /\ wide' = [wide EXCEPT !.w01 = W(1 \div 0)]
  /\ UNCHANGED <<mode, small, packed, medium>>

Next == Step \/ StaleSmall \/ StalePacked \/ StaleMedium \/ StaleWide \/ BaseFailSmall \/ ValFailSmall \/ BaseFailWide \/ ValFailWide

Inv ==
  /\ [small EXCEPT !.a = small.a] = small
  /\ [packed EXCEPT !.flag = packed.flag] = packed
  /\ [medium EXCEPT !.f1 = medium.f1] = medium
  /\ [wide EXCEPT !.w01 = wide.w01] = wide
"#,
    );
    let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\n";
    let int32 = Shape::Int { lo: i32::MIN as i64, hi: i32::MAX as i64 };
    // A 2-element tuple of 32-bit ints occupies exactly 64 bits (1 full word,
    // non-subword-packable) and lowers 100% natively in all backends.
    let word_field = Shape::Tuple(Arc::from(vec![int32.clone(), int32]));
    assert_eq!(tlx_layout::layout::words(&word_field), 1);
    let rec_from = |mut fs: Vec<(tlx_value::Sym, Shape)>| {
        fs.sort_by_key(|f| f.0);
        Shape::Record(Arc::from(fs))
    };
    let rec = |names: &[&str], field_shape: Shape| rec_from(names.iter().map(|n| (tlx_value::Sym::new(n), field_shape.clone())).collect());
    let small_shape = rec(&["a", "b"], word_field.clone());
    let packed_shape =
        rec_from(vec![(tlx_value::Sym::new("flag"), Shape::Bool), (tlx_value::Sym::new("tag"), Shape::Int { lo: 0, hi: 3 })]);
    let medium_shape = rec(&["f1", "f2", "f3", "f4", "f5", "f6"], word_field.clone());
    let wide_shape = rec(
        &["w01", "w02", "w03", "w04", "w05", "w06", "w07", "w08", "w09", "w10", "w11", "w12", "w13", "w14", "w15", "w16", "w17", "w18"],
        word_field,
    );
    assert!(tlx_layout::layout::words(&small_shape) <= 4);
    assert_eq!(tlx_layout::layout::words(&packed_shape), 1);
    assert!(tlx_layout::layout::words(&medium_shape) > 4);
    assert!(tlx_layout::layout::words(&wide_shape) > 16);

    let shapes = vec![Shape::Int { lo: 0, hi: 2 }, small_shape, packed_shape, medium_shape, wide_shape];
    let h = Harness::with_shapes(&src, cfg, shapes.clone());
    assert!(h.not_native().is_empty(), "ExceptAtOrder not native: {:?}", h.not_native());

    // Verify generated C never evaluates `ExceptAt` value before base.
    let c_src = &h.c_src;
    assert!(!c_src.contains("({ const uint64_t *v_ = "), "generated C must not evaluate ExceptAt value before base:\n{c_src}");

    let rep = h.run_reachable(50);
    rep.assert_ok("ExceptAt small/packed/medium/wide");
    let (e, n) = rep.totals();
    assert!(e.agree > 0 && n.agree > 0 && e.both_fail > 0 && n.both_fail > 0, "{}", rep.render());

    // Explore non-erroring subset across interp, exec, C, JIT, and TLX_PARANOID=1.
    let ok_src = src.replace(
        "Next == Step \\/ StaleSmall \\/ StalePacked \\/ StaleMedium \\/ StaleWide \\/ BaseFailSmall \\/ ValFailSmall \\/ BaseFailWide \\/ ValFailWide",
        "Next == Step \\/ StaleSmall \\/ StalePacked \\/ StaleMedium \\/ StaleWide",
    );
    let layout = Arc::new(Layout::new(shapes));
    let res = crate::support::assert_explore_all_backends_and_paranoid(&ok_src, cfg, &layout, "ExceptAtOrder");
    assert_eq!(res.outcome, Outcome::Ok);
}
