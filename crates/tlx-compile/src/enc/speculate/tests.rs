use super::*;

/// Whether the search of the module with body `body` (with `Init`,
/// `Next`, and the cfg lines `cfg`) may create strings, its liveness
/// atoms included: the pre-run is faithful.
fn creates_strings(body: &str, cfg: &str) -> bool {
    let src = tlx_testkit::module("S", &format!("EXTENDS Naturals, Sequences, SequencesExt, TLC\n{body}"));
    let m = tlx_testkit::spec::load(&src, &format!("INIT Init\nNEXT Next\n{cfg}"));
    let strings = model_strings(&m);
    search_makes_strings(&m, &strings) || live_makes_strings(&m, &strings)
}

#[test]
fn sequence_operators_on_sequences_create_no_strings() {
    // A queue of records with string fields.
    let queue = "VARIABLE q\nInit == q = <<[t |-> \"a\", v |-> 1]>>\nNext == (q /= <<>> /\\ q' = Tail(q)) \\/ (Len(q) < 3 /\\ q' = q \\o <<[t |-> \"b\", v |-> 2]>>) \\/ (q /= <<>> /\\ q' = SubSeq(q, 1, Len(q) - 1) \\o <<>>)";
    assert!(!creates_strings(queue, ""));
    // A sequence of strings.
    assert!(!creates_strings("VARIABLE q\nInit == q = <<\"ab\", \"c\">>\nNext == q /= <<>> /\\ q' = Tail(q)", ""));
    // A function of sequences, EXCEPT and @.
    assert!(!creates_strings(
        "VARIABLE f\nInit == f = [i \\in 1..2 |-> <<\"a\">>]\nNext == \\E i \\in 1..2 : f[i] /= <<>> /\\ f' = [f EXCEPT ![i] = Tail(@)]",
        ""
    ));
    // A recursive operator on a sequence.
    assert!(!creates_strings("VARIABLE q, n\nRECURSIVE Sum(_)\nSum(s) == IF s = <<>> THEN 0 ELSE Head(s) + Sum(Tail(s))\nInit == q = <<1, 2>> /\\ n = 0\nNext == n' = Sum(q) /\\ UNCHANGED q", ""));
    // An operator argument applied to a sequence.
    assert!(!creates_strings(
        "VARIABLE q\nApp(F(_), s) == F(s)\nInit == q = <<1, 2>>\nNext == q /= <<>> /\\ q' = App(LAMBDA s : Tail(s), q)",
        ""
    ));
    // An action instance's parameter.
    assert!(!creates_strings("VARIABLE q\nA(p) == q' = Tail(p)\nInit == q = <<1>>\nNext == \\E s \\in {<<1, 2>>, <<3>>} : A(s)", ""));
    // An invariant and a liveness property.
    assert!(!creates_strings(
        "VARIABLE q\nInit == q = <<1, 2>>\nNext == UNCHANGED q\nInv == q = <<>> \\/ Len(Tail(q)) >= 0\nLive == <>(Tail(q) = <<2>>)",
        "INVARIANT Inv\nPROPERTY Live\n"
    ));
}

#[test]
fn replace_all_sub_seqs_creates_strings_only_for_strings() {
    // Three strings: the result is a new string (as `\o` of strings).
    assert!(creates_strings("VARIABLE x\nInit == x = \"banana\"\nNext == x' = ReplaceAllSubSeqs(\"x\", \"a\", x)", ""));
    // A constant application also creates a string.
    assert!(creates_strings("VARIABLE q\nInit == q = <<1>>\nNext == q' = ReplaceAllSubSeqs(\"x\", \"a\", \"banana\")", ""));
    // Sequences of elements: the result reuses them, no string is created.
    assert!(!creates_strings("VARIABLE q\nInit == q = <<1, 2>>\nNext == q' = ReplaceAllSubSeqs(<<1>>, <<2>>, q)", ""));
    // Also when the elements themselves are strings.
    assert!(!creates_strings("VARIABLE q\nInit == q = <<\"ab\", \"cd\">>\nNext == q' = ReplaceAllSubSeqs(<<\"x\">>, <<\"ab\">>, q)", ""));
}

#[test]
fn sequence_operators_on_strings_create_strings() {
    // A string variable.
    assert!(creates_strings("VARIABLE x\nInit == x = \"abc\"\nNext == x /= \"\" /\\ x' = Tail(x)", ""));
    // A sequence variable that later holds a string.
    assert!(creates_strings(
        "VARIABLE x, y\nInit == x = <<1>> /\\ y = 0\nNext == (x' = \"ab\" /\\ UNCHANGED y) \\/ (y' = Len(x \\o x) /\\ UNCHANGED x)",
        ""
    ));
    // Assigned through a parameter passed by name.
    assert!(creates_strings(
        "VARIABLE x, y\nSet(v, e) == v' = e\nInit == x = <<1>> /\\ y = <<>>\nNext == Set(x, \"ab\") /\\ y' = SubSeq(x, 1, 1)",
        ""
    ));
    // An element of a sequence.
    assert!(creates_strings("VARIABLE q\nInit == q = <<\"ab\">>\nNext == q' = <<Tail(Head(q))>>", ""));
    // An action instance's parameter.
    assert!(creates_strings("VARIABLE x\nA(p) == x' = Tail(p)\nInit == x = \"\"\nNext == \\E s \\in {\"ab\", \"cd\"} : A(s)", ""));
    // A record field set by EXCEPT.
    assert!(creates_strings("VARIABLE r\nInit == r = [f |-> <<1>>]\nNext == r' = [r EXCEPT !.f = \"ab\"] \\/ r' = [f |-> Tail(r.f)]", ""));
    // A recursive operator on a string.
    assert!(creates_strings("VARIABLE x, n\nRECURSIVE L(_)\nL(s) == IF s = \"\" THEN 0 ELSE 1 + L(Tail(s))\nInit == x = \"ab\" /\\ n = 0\nNext == n' = L(x) /\\ UNCHANGED x", ""));
    // Assigned in the initial predicate through a parameter.
    assert!(creates_strings("VARIABLE x\nSet(v) == v = \"ab\"\nInit == Set(x)\nNext == x /= \"\" /\\ x' = Tail(x)", ""));
    // Assigned by a recursive operator through a primed argument.
    assert!(creates_strings("VARIABLE x, y\nRECURSIVE R(_, _)\nR(m, n) == IF n = 0 THEN m = \"ab\" ELSE R(m, n - 1)\nInit == x = <<1>> /\\ y = <<>>\nNext == R(x', 1) /\\ y' = Tail(x)", ""));
    // A recursive operator applied to a string by its recursion.
    assert!(creates_strings("VARIABLE x, n\nRECURSIVE L(_, _)\nL(s, k) == IF k = 0 THEN Len(Tail(s)) ELSE L(\"ab\", k - 1)\nInit == x = <<1, 2>> /\\ n = 0\nNext == n' = L(x, 1) /\\ UNCHANGED x", ""));
    // An operator argument applied to a string.
    assert!(creates_strings(
        "VARIABLE x\nApp(F(_), s) == F(s)\nInit == x = \"ab\"\nNext == x /= \"\" /\\ x' = App(LAMBDA s : Tail(s), x)",
        ""
    ));
    // A primed variable assigned a string under ENABLED in an invariant.
    assert!(creates_strings(
        "VARIABLE x\nInit == x = <<1>>\nNext == UNCHANGED x\nInv == ENABLED (x' = \"ab\" /\\ Tail(x') = \"b\")",
        "INVARIANT Inv\n"
    ));
    // A liveness atom.
    assert!(creates_strings("VARIABLE x\nInit == x = \"ab\"\nNext == UNCHANGED x\nLive == <>(Tail(x) = \"b\")", "PROPERTY Live\n"));
    // A string constant.
    assert!(creates_strings("CONSTANT C\nVARIABLE x\nInit == x = C\nNext == x /= \"\" /\\ x' = Tail(x)", "CONSTANT C = \"abc\"\n"));
    // Other builtins creating strings.
    assert!(creates_strings("VARIABLE x\nInit == x = 1\nNext == x' = x /\\ ToString(x) /= \"\"", ""));
}

fn load(body: &str, cfg: &str) -> InterpModel {
    let src = tlx_testkit::module("S", &format!("EXTENDS Naturals, Sequences, TLC\n{body}"));
    tlx_testkit::spec::load(&src, &format!("INIT Init\nNEXT Next\n{cfg}"))
}

#[test]
fn syntactic_analysis_sees_arguments_passed_by_name() {
    // The action instance's body sees `Tail(q)` only through its
    // parameter.
    let m = load("VARIABLE q\nA(p) == q' = p\nInit == q = \"ab\"\nNext == \\E s \\in {1} : A(Tail(q))", "");
    let a = &m.actions()[0];
    assert!(StringMakers::new(&m.ip).expr_in(&a.expr, &a.env));
    let m = load("VARIABLE q\nA(p) == q' = p\nInit == q = \"ab\"\nNext == \\E s \\in {1} : A(q)", "");
    let a = &m.actions()[0];
    assert!(!StringMakers::new(&m.ip).expr_in(&a.expr, &a.env));
}

#[test]
fn sequence_definitions_are_materialization_candidates() {
    let names =
        |m: &InterpModel| -> Vec<String> { materialize_candidates(m).iter().map(|d| m.ip.prog.defs[d.idx()].name.to_string()).collect() };
    // `Tail` and `\o` of a queue of numbers create no strings.
    let m = load("VARIABLE q\nRest == Tail(q)\nBoth == q \\o q\nInit == q = <<1, 2>>\nNext == q /= <<>> /\\ q' = Tail(q)\nInv == Len(Rest) < 5 /\\ Len(Both) < 9", "INVARIANT Inv\n");
    let cands = names(&m);
    assert!(cands.contains(&"Rest".to_string()) && cands.contains(&"Both".to_string()), "{cands:?}");
    // Of a string they do.
    let m = load(
        "VARIABLE q\nRest == Tail(q)\nInit == q = \"ab\"\nNext == q /= \"\" /\\ q' = Tail(q)\nInv == Len(Rest) < 5",
        "INVARIANT Inv\n",
    );
    let cands = names(&m);
    assert!(!cands.contains(&"Rest".to_string()), "{cands:?}");
}

#[test]
fn settle_rule_is_a_function_of_cpu_time_and_state_counts() {
    let ms = Duration::from_millis;
    // The last miss at state 3000, 20 ms of CPU time in; 2000 states settle,
    // a quarter of it is 500.
    let (settle, last, found) = (2000, 3000, ms(20));
    // Never before a quarter of `settle` states fit, however long it took.
    assert!(!settle_rule(settle, last + 499, last, found, ms(100_000)));
    // By count: three times the states before the miss.
    assert!(settle_rule(settle, 3 * last, last, found, found));
    // By time: 50 ms of CPU time fitting, and twice the time to find it.
    assert!(!settle_rule(settle, last + 500, last, found, found + ms(49)));
    assert!(settle_rule(settle, last + 500, last, found, found + ms(50)));
    assert!(!settle_rule(settle, last + 500, last, ms(100), ms(299)));
    assert!(settle_rule(settle, last + 500, last, ms(100), ms(300)));
    assert!(!settle_rule(0, last + 5000, last, found, ms(1000)));
    // A loaded machine stretches the wall clock by a factor f without doing
    // more work: the 500 states that took 20 ms of CPU time after the miss
    // read as 20 * f ms of wall time. On wall times the rule settles under
    // load (f = 3: 60 ms) and not on an idle machine (20 ms); on the CPU
    // times it reads, every run gives the idle machine's answer.
    let cpu_fit = ms(20);
    for f in [1u32, 2, 3, 8] {
        let by_wall = settle_rule(settle, last + 500, last, found, found + cpu_fit * f);
        assert_eq!(by_wall, f >= 3, "wall time, load factor {f}");
        assert!(!settle_rule(settle, last + 500, last, found, found + cpu_fit), "CPU time, load factor {f}");
    }
}

/// Nearby observed maxima (612 vs 625) produce identical finalized shapes and
/// materialized definitions on both 1-worker and multi-worker pre-runs via
/// geometric headroom rounding, without rolling back observations.
#[test]
fn nearby_prerun_counts_produce_identical_shapes_for_one_and_many_workers() {
    let body =
        "VARIABLES n, q\nRest == Tail(q)\nInit == n = 0 /\\ q = <<0>>\nNext == n' = n + 1 /\\ q' = Append(q, n')\nInv == Len(Rest) < 1000";
    let m = load(body, "INVARIANT Inv\n");
    let h = hints(&m);
    let defs = materialize_candidates(&m);
    assert!(!defs.is_empty(), "`Rest` is not a materialization candidate");
    let layout: &Layouts = &|p: Prerun| (p.shapes, Vec::new());
    let run = |states: usize, workers: usize| {
        let budget = PrerunBudget { states, time: Duration::from_secs(60), walk_depth: 0, settle: 0, workers };
        prerun_shapes(&m, budget, &h, &defs, layout, None).unwrap().unwrap()
    };
    let s1_612 = run(613, 1);
    let s1_625 = run(626, 1);
    let s4_612 = run(613, 4);
    let s4_625 = run(626, 4);
    assert_eq!(s1_612.states, 613);
    assert_eq!(s1_625.states, 626);
    assert_eq!(s1_612.shapes, s1_625.shapes);
    assert_eq!(s1_612.defs, s1_625.defs);
    assert_eq!(s1_612.shapes, s4_612.shapes);
    assert_eq!(s4_612.shapes, s4_625.shapes);
    assert_eq!(s4_612.defs, s4_625.defs);
}

/// A new `Union` record arm discovered late in a pre-run (after state 512 and
/// right before a wall-clock deadline stop) is never discarded.
#[test]
fn clock_stopped_prerun_retains_late_union_record_arm() {
    let src = tlx_testkit::module(
        "LateArm",
        r#"EXTENDS Naturals, FiniteSets
VARIABLES n, msg
Init == n = 0 /\ msg = [early |-> 0]
Next ==
  /\ n' = n + 1
  /\ msg' = IF n' = 550 THEN [late |-> 1] ELSE [early |-> n']
  /\ (n' <= 550 \/ Cardinality({x \in 1..500000 : x > 0}) > 0)
"#,
    );
    let m = tlx_testkit::spec::load(&src, "INIT Init\nNEXT Next\n");
    let h = hints(&m);
    let layout: &Layouts = &|p: Prerun| (p.shapes, Vec::new());
    let late = rec(&[("late", Value::Int(1))]);
    for workers in [1, 4] {
        let budget = PrerunBudget { states: 700, time: Duration::from_millis(120), walk_depth: 0, settle: 0, workers };
        let pre = prerun_shapes(&m, budget, &h, &[], layout, None).unwrap().unwrap();
        assert!(pre.states >= 551, "workers={workers}: pre-run stopped at {} states before state 550", pre.states);
        assert!(
            pre.shapes[1].contains(&late),
            "workers={workers}: late Union arm discarded after {} states: {:?}",
            pre.states,
            pre.shapes[1]
        );
    }
}

/// A record value with the given fields (sorted, the canonical order).
fn rec(fields: &[(&str, Value)]) -> Value {
    let mut fs: Vec<(tlx_value::Sym, Value)> = fields.iter().map(|(k, v)| (tlx_value::Sym::new(k), v.clone())).collect();
    fs.sort_by(|a, b| a.0.cmp(&b.0));
    Value::Record(fs.into())
}

/// `msgs' = msgs \cup {<closed record>}` in three disjuncts: the union arms
/// are static, but a bounded pre-run that expands one of them may never
/// reach the others.
#[test]
fn closed_union_arms_are_seeded_into_the_variable_shape() {
    let src = tlx_testkit::module(
        "Seed",
        r#"EXTENDS Naturals, FiniteSets
VARIABLES msgs, n
Init == msgs = {} /\ n = 0
Join == msgs' = msgs \cup {[method |-> "join", from |-> 0]} /\ n' = n + 1
Commit == msgs' = msgs \cup {[method |-> "commit", to |-> 0]} /\ n' = n
Publish == msgs' = msgs \cup {[method |-> "publish", id |-> 0]} /\ n' = n
Next == Join \/ Commit \/ Publish
"#,
    );
    let m = tlx_testkit::spec::load(&src, "INIT Init\nNEXT Next\n");
    let h = hints(&m);
    let seed = h.seed.iter().find(|(v, _)| *v == 0).map(|(_, s)| s).expect("msgs is not seeded");
    let arms = [
        rec(&[("from", Value::Int(0)), ("method", Value::str("join"))]),
        rec(&[("method", Value::str("commit")), ("to", Value::Int(0))]),
        rec(&[("id", Value::Int(0)), ("method", Value::str("publish"))]),
    ];
    for arm in &arms {
        let one = Value::set_from(vec![arm.clone()]).unwrap();
        assert!(seed.contains(&one), "the seed misses {arm}: {seed:?}");
    }
    // A pre-run that only saw the empty message set still finalizes a shape
    // holding every arm, so a deeper state's first record is no layout miss.
    let mut obs = Observer::new(2);
    obs.observe(&[Value::empty_set(), Value::Int(0)]);
    let shapes = obs.finalize(&h);
    for pair in arms.windows(2) {
        let both = Value::set_from(pair.to_vec()).unwrap();
        assert!(shapes[0].contains(&both), "the first layout misses {pair:?}: {:?}", shapes[0]);
    }
    for arm in &arms {
        assert!(shapes[0].contains(&Value::set_from(vec![arm.clone()]).unwrap()), "the first layout misses {arm}: {:?}", shapes[0]);
    }
}

/// A seed term may name a constant definition that computes strings
/// (`ToString`). Such a definition is evaluated by the startup constant pass
/// in TLC's order before any hint is computed, so joining its value into a
/// shape interns nothing ahead of `Init`; the seed reads the cached value.
/// The `!StringMakers::applied` guard in `seed_def` keeps that true if such a
/// definition ever stops being evaluated at startup.
#[test]
fn seed_terms_create_no_strings_ahead_of_init() {
    let src = tlx_testkit::module(
        "SeedStrings",
        r#"EXTENDS Naturals, FiniteSets, TLC
VARIABLES msgs, vals, n
InitMsgs == {[id |-> ToString(1)]}
Vals == {[method |-> "join"]}
Init == msgs = {} /\ vals = {} /\ n = 0
Add == msgs' = msgs \cup InitMsgs /\ vals' = vals \cup Vals /\ n' = n + 1
Next == Add
"#,
    );
    let m = tlx_testkit::spec::load(&src, "INIT Init\nNEXT Next\n");
    let d = m.ip.prog.defs.iter().position(|d| &*d.name == "InitMsgs").map(|i| tlx_sema::hir::DefId(i as u32)).expect("InitMsgs");
    assert!(m.ip.const_def_evaluated(d), "a string-making constant definition was not evaluated at startup");
    assert!(!StringMakers::typed(&m.ip).applied(d), "evaluating the seed would create new strings");
    // Computing the hints only reads that cached value; the literal constant
    // set next to it is seeded like any other.
    let h = hints(&m);
    assert!(h.seed.iter().any(|(v, _)| *v == 0), "the cached constant set was not seeded: {:?}", h.seed);
    let one = Value::set_from(vec![rec(&[("method", Value::str("join"))])]).unwrap();
    assert!(h.seed.iter().any(|(v, s)| *v == 1 && s.contains(&one)), "a plain literal constant set was not seeded: {:?}", h.seed);
}

/// `union_seeds` follows non-recursive helper actions (with closed parameter
/// substitution), `IF`/`CASE`/`LET` branches, and existential binders, while
/// ignoring pure guards (`x \in msgs \cup Ghost`, unprimed `msgs = ...`,
/// quantifier bounds, `IF` conditions).
#[test]
fn union_seeds_follow_helpers_and_ignore_guards() {
    let src = tlx_testkit::module(
        "SeedHelpers",
        r#"EXTENDS Naturals, FiniteSets
VARIABLES msgs, n
SendAck == msgs' = msgs \cup {[type |-> "ack"]}
SendParam(m) == msgs' = msgs \cup {m}
RECURSIVE SendRec(_)
SendRec(k) == IF k = 0 THEN msgs' = msgs \cup {[type |-> "rec", r |-> 1]} ELSE SendRec(k - 1)
Init == msgs = {} /\ n = 0
Next ==
  \/ (n < 2 /\ SendAck /\ n' = n + 1)
  \/ (n < 2 /\ SendParam([type |-> "param", p |-> 1]) /\ n' = n + 1)
  \/ (n < 2 /\ SendRec(1) /\ n' = n + 1)
  \/ (n < 2 /\ \E k \in {1, 2} : LET m == [type |-> "let", l |-> k] IN msgs' = msgs \cup {m} /\ n' = n + 1)
  \/ (IF [type |-> "ghost_cond", g |-> 1] \in msgs \cup {[type |-> "ghost_cond", g |-> 1]}
      THEN msgs' = msgs \cup {[type |-> "then", t |-> 1]} /\ n' = n + 1
      ELSE UNCHANGED <<msgs, n>>)
  \/ ([type |-> "ghost_guard", gg |-> 1] \in msgs \cup {[type |-> "ghost_guard", gg |-> 1]} /\ UNCHANGED <<msgs, n>>)
  \/ (msgs = msgs \cup {[type |-> "ghost_unprimed", gu |-> 1]} /\ UNCHANGED <<msgs, n>>)
  \/ (\E x \in msgs \cup {[type |-> "ghost_bound", gb |-> 1]} : UNCHANGED <<msgs, n>>)
"#,
    );
    let m = tlx_testkit::spec::load(&src, "INIT Init\nNEXT Next\n");
    let h = hints(&m);
    let seed = h.seed.iter().find(|(v, _)| *v == 0).map(|(_, s)| s).expect("msgs is not seeded");
    let expected = [
        rec(&[("type", Value::str("ack"))]),
        rec(&[("p", Value::Int(1)), ("type", Value::str("param"))]),
        rec(&[("r", Value::Int(1)), ("type", Value::str("rec"))]),
        rec(&[("l", Value::Int(1)), ("type", Value::str("let"))]),
        rec(&[("t", Value::Int(1)), ("type", Value::str("then"))]),
    ];
    for arm in &expected {
        let one = Value::set_from(vec![arm.clone()]).unwrap();
        assert!(seed.contains(&one), "helper arm missing from seed: {arm}: {seed:?}");
    }
    let ghosts = [
        rec(&[("g", Value::Int(1)), ("type", Value::str("ghost_cond"))]),
        rec(&[("gg", Value::Int(1)), ("type", Value::str("ghost_guard"))]),
        rec(&[("gu", Value::Int(1)), ("type", Value::str("ghost_unprimed"))]),
        rec(&[("gb", Value::Int(1)), ("type", Value::str("ghost_bound"))]),
    ];
    for ghost in &ghosts {
        let one = Value::set_from(vec![ghost.clone()]).unwrap();
        assert!(!seed.contains(&one), "guard polluted msgs seed with {ghost}: {seed:?}");
    }
}

#[test]
fn prerun_caps_duplicate_subset_transitions_and_explores_deeper_levels() {
    let layout: &Layouts = &|p: Prerun| (p.shapes, Vec::new());

    // Variant 4 shape: 2^27 duplicate transitions to x = FALSE must not spin
    // until PrerunBudget::time (30s) expires.
    let m1 = load("VARIABLE x\nInit == x = TRUE\nNext == \\E s \\in SUBSET (IF x THEN 1..27 ELSE {}) : x' = FALSE", "");
    let h1 = hints(&m1);
    let t0 = Instant::now();
    let budget = PrerunBudget { states: 1_000, time: Duration::from_secs(30), walk_depth: 0, settle: 0, workers: 1 };
    let pre1 = prerun_shapes(&m1, budget, &h1, &[], layout, None).unwrap().unwrap();
    assert!(t0.elapsed() < Duration::from_secs(5), "prerun spun on duplicate subset transitions: {:?}", t0.elapsed());
    assert_eq!(pre1.states, 2);

    // Duplicate capping on level 0 must still allow level 1 to expand and
    // observe deeper shapes (`y = 1`).
    let m2 = load(
        "VARIABLES x, y\n\
         Init == x = 0 /\\ y = 0\n\
         Next == (x = 0 /\\ \\E s \\in SUBSET (1..27) : x' = 1 /\\ y' = 0) \\/ (x = 1 /\\ x' = 2 /\\ y' = 1)",
        "",
    );
    let h2 = hints(&m2);
    let t1 = Instant::now();
    let pre2 = prerun_shapes(&m2, budget, &h2, &[], layout, None).unwrap().unwrap();
    assert!(t1.elapsed() < Duration::from_secs(5), "2-level duplicate-capped prerun spun: {:?}", t1.elapsed());
    assert_eq!(pre2.states, 3);
    assert!(pre2.shapes[1].contains(&Value::Int(1)), "deeper level shape missed: {:?}", pre2.shapes);

    // Duplicate-emitting Init must also stop promptly.
    let m3 = load("VARIABLE x\nInit == \\E s \\in SUBSET (1..27) : x = FALSE\nNext == x' = x", "");
    let h3 = hints(&m3);
    let t2 = Instant::now();
    let pre3 = prerun_shapes(&m3, budget, &h3, &[], layout, None).unwrap().unwrap();
    assert!(t2.elapsed() < Duration::from_secs(5), "duplicate Init prerun spun: {:?}", t2.elapsed());
    assert_eq!(pre3.states, 1);
}
