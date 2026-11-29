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
    assert_eq!(settle_rule(settle, last + 499, last, found, ms(100_000)), Settle::No);
    // By count: three times the states before the miss.
    assert_eq!(settle_rule(settle, 3 * last, last, found, found), Settle::States);
    // By time: 50 ms of CPU time fitting, and twice the time to find it.
    assert_eq!(settle_rule(settle, last + 500, last, found, found + ms(49)), Settle::No);
    assert_eq!(settle_rule(settle, last + 500, last, found, found + ms(50)), Settle::Clock);
    assert_eq!(settle_rule(settle, last + 500, last, ms(100), ms(299)), Settle::No);
    assert_eq!(settle_rule(settle, last + 500, last, ms(100), ms(300)), Settle::Clock);
    assert_eq!(settle_rule(0, last + 5000, last, found, ms(1000)), Settle::No);
    // A loaded machine stretches the wall clock by a factor f without doing
    // more work: the 500 states that took 20 ms of CPU time after the miss
    // read as 20 * f ms of wall time. On wall times the rule settles under
    // load (f = 3: 60 ms) and not on an idle machine (20 ms); on the CPU
    // times it reads, every run gives the idle machine's answer.
    let cpu_fit = ms(20);
    for f in [1u32, 2, 3, 8] {
        let by_wall = settle_rule(settle, last + 500, last, found, found + cpu_fit * f).settled();
        assert_eq!(by_wall, f >= 3, "wall time, load factor {f}");
        assert_eq!(settle_rule(settle, last + 500, last, found, found + cpu_fit), Settle::No, "CPU time, load factor {f}");
    }
}

/// A model whose state grows continuously with the number of states
/// observed, as the model that motivated deterministic checkpoints: a
/// sequence (`q`) whose length grows by one per state and a materialized
/// definition (`Rest`, `Tail(q)`) whose length does too.
const GROWING: &str = "VARIABLE q\nRest == Tail(q)\nInit == q = <<1>>\nNext == q' = q \\o <<1>>\nInv == Len(Rest) < 100";
const GROWING_CFG: &str = "INVARIANT Inv\n";

/// A chooser over `m` with `settle` (see `PrerunBudget::settle`) whose
/// layout is the variables' own finalized shapes.
fn chooser<'a>(m: &'a InterpModel, hints: &'a Hints, defs: &'a [DefId], layout: &'a Layouts<'a>, settle: usize) -> Chooser<'a> {
    Chooser {
        defs,
        hints,
        layout,
        bounds: type_bounds(m),
        settle,
        start_cpu: process_cpu(),
        observed: AtomicUsize::new(0),
        last_miss: AtomicUsize::new(0),
        last_miss_at: AtomicU64::new(0),
        clock_stopped: AtomicBool::new(false),
    }
}

/// The result of a sequential pre-run of `body` (with `cfg`) that observed
/// `at` states, `inits` of them initial. `clock`: a clock, not a
/// deterministic bound, ended it (with `settled`: the layout settled on CPU
/// time first); `settle`: the state count that would settle it.
fn simulate(body: &str, cfg: &str, at: usize, inits: usize, clock: bool, settled: bool, settle: usize) -> Prerun {
    let m = load(body, cfg);
    let hints = hints(&m);
    let defs = materialize_candidates(&m);
    let layout: &Layouts = &|p: Prerun| (p.shapes, Vec::new());
    let chooser = chooser(&m, &hints, &defs, layout, settle);
    let mut obs = Observed::new(Watch::new(&m, &defs), true);
    obs.inits = inits;
    for i in 0..at {
        let q = Value::Tuple((0..=i as i64).map(Value::Int).collect());
        obs.state(&chooser, &[q]);
    }
    if clock {
        chooser.clock_stopped.store(true, Ordering::Relaxed);
    }
    let settled = settled && clock;
    let states = obs.quantize(&chooser, at, settled);
    result(&obs.watch, &hints, &chooser.bounds, states, settled)
}

#[test]
fn checkpoints_are_geometric_state_counts() {
    let want = [1, 2, 4, 8, 16, 32, 48, 64, 96, 128, 192, 256, 384, 512, 768, 1024, 1536, 2048, 3072, 4096, 6144, 8192];
    for n in 0..=10_000 {
        assert_eq!(milestone(n), want.contains(&n), "milestone({n})");
    }
    // (Few enough that taking one costs a shape clone at about 30 states.)
    assert!(want.len() < 30, "{} checkpoints under 10,000 states", want.len());
}

#[test]
fn a_clock_stop_is_recorded_and_a_bound_is_not() {
    let m = load(GROWING, GROWING_CFG);
    let hints = hints(&m);
    let defs = materialize_candidates(&m);
    let layout: &Layouts = &|p: Prerun| (p.shapes, Vec::new());
    let chooser = chooser(&m, &hints, &defs, layout, 2000);
    let deadline = Instant::now() + Duration::from_secs(3600);
    // The state budget: deterministic.
    assert_eq!(chooser.stop_reason(20_000, 20_000, deadline), Some(Stop::Bound));
    assert!(!chooser.clock_stopped());
    // The settle rule by count (three times the states before the last miss):
    // deterministic too.
    chooser.observed.store(3000, Ordering::Relaxed);
    chooser.last_miss.store(1000, Ordering::Relaxed);
    assert_eq!(chooser.stop_reason(3000, 20_000, deadline), Some(Stop::Bound));
    assert!(!chooser.clock_stopped());
    // Under both budgets: no stop.
    chooser.observed.store(10, Ordering::Relaxed);
    chooser.last_miss.store(0, Ordering::Relaxed);
    assert_eq!(chooser.stop_reason(10, 20_000, deadline), None);
    // The wall deadline: a clock.
    assert_eq!(chooser.stop_reason(10, 20_000, Instant::now()), Some(Stop::Clock));
    assert!(chooser.clock_stopped());
}

#[test]
fn the_settle_time_branch_is_a_clock_stop() {
    let m = load(GROWING, GROWING_CFG);
    let hints = hints(&m);
    let defs = materialize_candidates(&m);
    let layout: &Layouts = &|p: Prerun| (p.shapes, Vec::new());
    // A pre-run that has spent a second of CPU time, observed 2000 states,
    // 1000 of them before the last miss: the settle rule stops it on CPU
    // time, which is a clock. (The CPU time is passed explicitly: the test
    // process may have used less than `SETTLE_TIME` since it started.)
    let chooser = chooser(&m, &hints, &defs, layout, 2000);
    chooser.observed.store(2000, Ordering::Relaxed);
    chooser.last_miss.store(1000, Ordering::Relaxed);
    let cpu = Duration::from_secs(1);
    // (Not after 10 ms: the time branch needs `SETTLE_TIME` since the miss.)
    assert_eq!(chooser.settle_at(Duration::from_millis(10)), Settle::No);
    assert_eq!(chooser.settle_at(cpu), Settle::Clock);
    assert_eq!(chooser.stop_reason_at(2000, 20_000, Instant::now() + Duration::from_secs(60), cpu), Some(Stop::Clock));
    assert!(chooser.clock_stopped());
}

#[test]
fn clock_stopped_preruns_report_the_same_checkpoint_shapes() {
    // Two sequential pre-runs stopped by the wall deadline at different
    // state counts of the same milestone bucket ([192, 255]): the same
    // shapes, definitions and state count, from the checkpoint at 192.
    let first = simulate(GROWING, GROWING_CFG, 214, 1, true, false, 2000);
    let second = simulate(GROWING, GROWING_CFG, 240, 1, true, false, 2000);
    assert_eq!(first.states, 192, "not the checkpoint at 192");
    assert_eq!(second.states, 192, "not the checkpoint at 192");
    assert_eq!(first.shapes, second.shapes);
    assert_eq!(first.bounded, second.bounded);
    assert_eq!(first.defs, second.defs);
    assert!(!first.settled && !second.settled);
    // The same with the settle rule's CPU-time branch, in the bucket
    // [512, 767]: a settled pre-run reports a checkpoint past the state that
    // settled the layout (the last miss here is at 473, 25 states before the
    // 100-state settle point).
    let a = simulate(GROWING, GROWING_CFG, 620, 1, true, true, 100);
    let b = simulate(GROWING, GROWING_CFG, 700, 1, true, true, 100);
    assert_eq!(a.states, 512, "not the checkpoint at 512");
    assert_eq!(b.states, 512, "not the checkpoint at 512");
    assert_eq!(a.shapes, b.shapes);
    assert_eq!(a.bounded, b.bounded);
    assert_eq!(a.defs, b.defs);
    assert!(a.settled && b.settled);
    let deadline = simulate(GROWING, GROWING_CFG, 620, 1, true, false, 100);
    assert_eq!(deadline.states, 512);
    assert_eq!(deadline.shapes, a.shapes);
    assert!(!deadline.settled);
    // (What is quantized is the observed prefix, not the exact state count:
    // the shapes at 214 and at its checkpoint differ from the tail's.)
    let tail = simulate(GROWING, GROWING_CFG, 214, 1, false, false, 2000);
    assert_eq!(tail.states, 214);
    assert_ne!(tail.shapes, first.shapes);
}

#[test]
fn deterministic_and_unsuitable_stops_keep_their_exact_observations() {
    // The state space is exhausted (no clock): every state observed counts.
    let full = simulate(GROWING, GROWING_CFG, 300, 1, false, false, 2000);
    assert_eq!(full.states, 300);
    // (A clock stop at the same count reports the checkpoint at 256.)
    let clock = simulate(GROWING, GROWING_CFG, 300, 1, true, false, 2000);
    assert_eq!(clock.states, 256);
    assert_ne!(full.shapes, clock.shapes);
    // A checkpoint that does not hold every initial state is not used.
    let partial = simulate(GROWING, GROWING_CFG, 214, 200, true, false, 2000);
    assert_eq!(partial.states, 214);
    assert_eq!(partial.shapes, simulate(GROWING, GROWING_CFG, 214, 200, false, false, 2000).shapes);
    // A settled pre-run reports a checkpoint only past the state that
    // settled the layout: with the default count (2000), 256 states are not
    // 500 past the last miss, so the checkpoint at 256 is not used.
    let early = simulate(GROWING, GROWING_CFG, 260, 1, true, true, 2000);
    assert_eq!(early.states, 260);
    assert_eq!(early.shapes, simulate(GROWING, GROWING_CFG, 260, 1, false, false, 2000).shapes);
}

#[test]
fn a_checkpoint_restores_the_definitions_observed_with_the_variables() {
    // `Rest`'s shape is a materialized definition's, observed alongside the
    // variables: restoring a checkpoint drops its later observations too.
    let m = load(GROWING, GROWING_CFG);
    let hints = hints(&m);
    let defs = materialize_candidates(&m);
    assert!(!defs.is_empty(), "`Rest` is not a materialization candidate");
    let layout: &Layouts = &|p: Prerun| (p.shapes, Vec::new());
    let chooser = chooser(&m, &hints, &defs, layout, 2000);
    let mut obs = Observed::new(Watch::new(&m, &defs), true);
    for i in 0..300 {
        let q = Value::Tuple((0..=i as i64).map(Value::Int).collect());
        obs.state(&chooser, &[q]);
    }
    let tail = result(&obs.watch, &hints, &chooser.bounds, 300, false);
    // (The checkpoint at 256 was taken with `Rest`'s shape at 255 elements.)
    chooser.clock_stopped.store(true, Ordering::Relaxed);
    let at = obs.quantize(&chooser, 300, false);
    assert_eq!(at, 256);
    let checkpointed = result(&obs.watch, &hints, &chooser.bounds, at, false);
    assert_eq!(checkpointed.defs, simulate(GROWING, GROWING_CFG, 256, 0, false, false, 2000).defs);
    assert_ne!(checkpointed.defs, tail.defs);
}

/// An unbounded state space of cheap states: the pre-run's time budget, not
/// the state space, ends it.
fn unbounded(body: &str) -> InterpModel {
    let src = tlx_testkit::module("S", &format!("EXTENDS Naturals, TLC\n{body}"));
    tlx_testkit::spec::load(&src, "INIT Init\nNEXT Next\n")
}

/// A sequential pre-run of `m` stopped by its (short) time budget reports a
/// deterministic checkpoint, not whatever state count the scheduler left:
/// only about 30 counts out of thousands are milestones.
fn assert_clock_stopped_at_a_checkpoint(m: &InterpModel) {
    let hints = hints(m);
    let layout: &Layouts = &|p: Prerun| (p.shapes, Vec::new());
    let budget = PrerunBudget { states: 1 << 30, time: Duration::from_millis(50), walk_depth: 0, settle: 0, workers: 1 };
    let pre = prerun_shapes(m, budget, &hints, &[], layout, None).unwrap().unwrap();
    assert!(pre.states >= 2, "the pre-run observed {} states", pre.states);
    assert!(milestone(pre.states), "not a checkpoint: {} states", pre.states);
}

#[test]
fn a_clock_stopped_prerun_reports_a_checkpoint() {
    // The sequential BFS of a pre-run that generates no strings.
    let m = unbounded("VARIABLE n\nInit == n = 0\nNext == n' = n + 1");
    assert_clock_stopped_at_a_checkpoint(&m);
    // The faithful pre-run (the search itself: `ToString` creates strings).
    let m = unbounded("VARIABLES n, s\nInit == n = 0 /\\ s = \"a\"\nNext == n' = n + 1 /\\ s' = ToString(n')");
    assert_clock_stopped_at_a_checkpoint(&m);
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
