use super::*;
use tlx_front::cfg::Config;
use tlx_sema::Program;

fn interp() -> Arc<Interp> {
    let dir = tlx_testkit::TempDir::new("interp-run-state");
    let path = dir.write("RunState.tla", &tlx_testkit::module("RunState", "EXTENDS Integers, TLC\n"));
    Interp::new(Program::load(&path, &[]).unwrap(), Config::default()).unwrap()
}

/// A record as `Value::record` builds it (the fields it reports).
fn rec(fields: Vec<(&str, Value)>) -> Value {
    Value::record(fields.into_iter().map(|(k, v)| (tlx_value::Sym::new(k), v)).collect())
}

/// `TLCGet("stats")` of a finished search: the field names, order and
/// values are TLC's statistics contract, so the moved `stats_record`
/// and `sim_stats_record` must keep them exactly.
#[test]
fn stats_records_are_unchanged() {
    let search = RunStats { distinct: 1, generated: 2, queue: 3, diameter: 4, duration_secs: 5, initial: 6, ..Default::default() };
    let mut expected = vec![
        ("distinct", Value::Int(1)),
        ("generated", Value::Int(2)),
        ("queue", Value::Int(3)),
        ("diameter", Value::Int(4)),
        ("duration", Value::Int(5)),
        ("worker", Value::Int(0)),
        ("initial", Value::Int(6)),
    ];
    assert_eq!(Interp::stats_record(&search), rec(expected.clone()));
    expected.push(("traces", Value::Int(9)));
    assert_eq!(Interp::stats_record(&RunStats { traces: Some(9), ..search }), rec(expected));

    let empty = Value::record(Vec::new());
    let sim = RunStats {
        distinct: 1,
        generated: 2,
        queue: 3,
        diameter: 4,
        duration_secs: 5,
        initial: 6,
        traces: Some(9),
        level_mean: 8,
        level_variance: -7,
    };
    assert_eq!(
        Interp::sim_stats_record(&sim),
        rec(vec![
            ("traces", Value::Int(9)),
            ("duration", Value::Int(5)),
            ("generated", Value::Int(2)),
            ("behavior", rec(vec![("id", Value::Int(9)), ("actions", empty.clone())])),
            ("worker", Value::Int(0)),
            ("distinct", Value::Int(-1)),
            ("distinctvalues", Value::Int(-1)),
            ("retries", Value::Int(-1)),
            ("actions", empty),
            ("levelmean", Value::Int(8)),
            ("levelvariance", Value::Int(-7)),
        ])
    );
}

/// `set_final_stats` is what `TLCGet("stats")` reads after the search; a
/// simulation records both the search and the simulation record.
#[test]
fn final_stats_round_trip() {
    let ip = interp();
    assert_eq!(ip.final_stats(), None);
    assert_eq!(ip.final_sim_stats(), None);
    let search = RunStats { distinct: 11, ..Default::default() };
    ip.set_final_stats(search);
    assert_eq!(ip.final_stats(), Some(Interp::stats_record(&search)));
    assert_eq!(ip.final_sim_stats(), None);
    let sim = RunStats { traces: Some(3), level_mean: 2, level_variance: 1, ..Default::default() };
    ip.set_final_stats(sim);
    assert_eq!(ip.final_stats(), Some(Interp::stats_record(&sim)));
    assert_eq!(ip.final_sim_stats(), Some(Interp::sim_stats_record(&sim)));
}

/// Register checkpoint snapshots: the byte form and its replay into a new
/// run's start registers are the checkpoint contract, and the main
/// thread's snapshot is also what this thread sees as its registers.
#[test]
fn checkpoint_register_snapshots_round_trip() {
    let ip = interp();
    ip.set_register(0, Value::Int(7));
    ip.set_register(1, Value::TRUE);
    let expected = Registers::from_iter([(0, Value::Int(7)), (1, Value::TRUE)]);
    let bytes = write_registers(&expected).unwrap();
    assert_eq!(ip.main_registers_snapshot().unwrap(), bytes);
    assert_eq!(ip.registers_snapshot().unwrap(), bytes);
    let recovered = interp();
    recovered.resume_registers(&ip.main_registers_snapshot().unwrap(), &[ip.registers_snapshot().unwrap()]).unwrap();
    assert_eq!(recovered.run.effects.take_resume_registers(0), Some(expected));
}

/// `save_registers`/`restore_registers` around a compiled tier's pre-run.
#[test]
fn saved_main_registers_restore() {
    let ip = interp();
    ip.set_register(0, Value::Int(7));
    let saved = ip.save_registers();
    ip.set_register(0, Value::Int(9));
    assert_eq!(ip.get_register(0), Some(Value::Int(9)));
    ip.restore_registers(&saved);
    assert_eq!(ip.get_register(0), Some(Value::Int(7)));
}

const POW_DEF: &str = "\
RECURSIVE Pow(_)
Pow(S) == IF S = {} THEN {{}}
      ELSE LET e == CHOOSE y \\in S : TRUE
               P == Pow(S \\ {e})
           IN P \\cup {T \\cup {e} : T \\in P}
";

fn interp_with(name: &str, body: &str) -> Arc<Interp> {
    let dir = tlx_testkit::TempDir::new(name);
    let path = dir.write(&format!("{name}.tla"), &tlx_testkit::module(name, body));
    Interp::new(Program::load(&path, &[]).unwrap(), Config::default()).unwrap()
}

fn call_expr(ip: &Interp, name: &str) -> tlx_sema::hir::Expr {
    let d = ip.root_def(name).expect(name);
    tlx_sema::hir::Expr::new(
        tlx_sema::hir::ExprKind::Apply { op: tlx_sema::hir::OpRef::Def(d), args: Vec::new() },
        ip.prog.defs[d.idx()].span,
    )
}

/// `EvalFuelGuard` restores thread-local fuel on normal exit, exhaustion,
/// nested scoping (charging spent steps to the outer scope), and panic
/// unwinding (`CODE-12`).
#[test]
fn eval_fuel_guard_nesting_and_unwind_restore() {
    let ip = interp();
    assert!(!eval_fuel_active());
    assert_eq!(eval_fuel_remaining(), None);

    // Nested scope charges spent steps back to outer without exhausting it
    // when the inner cap is strictly smaller than outer remaining fuel.
    ip.with_eval_fuel(100, || {
        assert_eq!(eval_fuel_remaining(), Some(100));
        let inner_err = ip.with_eval_fuel(3, || {
            assert_eq!(eval_fuel_remaining(), Some(3));
            assert!(tick_eval_fuel().is_ok());
            assert!(tick_eval_fuel().is_ok());
            assert!(tick_eval_fuel().is_ok());
            tick_eval_fuel().unwrap_err()
        });
        assert!(inner_err.is_fuel_exhausted());
        assert!(!eval_fuel_exhausted());
        assert_eq!(eval_fuel_remaining(), Some(97));

        // Inner scope with cap >= outer remaining exhausts outer too.
        let outer_err = ip.with_eval_fuel(200, || {
            for _ in 0..97 {
                assert!(tick_eval_fuel().is_ok());
            }
            tick_eval_fuel().unwrap_err()
        });
        assert!(outer_err.is_fuel_exhausted());
        assert!(eval_fuel_exhausted());
        assert_eq!(eval_fuel_remaining(), Some(0));
        // Already-exhausted outer scope cannot be re-armed by an inner scope.
        let still_err = ip.with_eval_fuel(50, tick_eval_fuel).unwrap_err();
        assert!(still_err.is_fuel_exhausted());
    });
    assert!(!eval_fuel_active());
    assert_eq!(eval_fuel_remaining(), None);

    // Panic unwinding restores fuel cleanly.
    let panicked = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
        ip.with_eval_fuel(50, || {
            tick_eval_fuel().unwrap();
            panic!("simulated unwind");
        });
    }));
    assert!(panicked.is_err());
    assert!(!eval_fuel_active());
    assert_eq!(eval_fuel_remaining(), None);
}

/// Fuel exhaustion must never poison `const_cache`, `const_lazy_cache`,
/// `ThunkMemo`, or `LambdaFcn` memos: a subsequent unbudgeted evaluation
/// succeeds cleanly and caches the true value.
#[test]
fn fuel_exhaustion_never_poisons_caches_or_thunks() {
    let body = format!(
        "\
EXTENDS Integers, FiniteSets
{POW_DEF}
Big == Pow(1..8)
UseSecond(a, b) == IF b = 0 THEN a ELSE b
LazyFn == [k \\in {{1, 2}} |-> Cardinality(Pow(1..8)) + k]
RunThunk == UseSecond(Pow(1..8), 0)
RunLazyFn == LazyFn[1]
"
    );
    let ip = interp_with("FuelCacheHygiene", &body);
    let big_def = ip.root_def("Big").unwrap();
    let big_call = call_expr(&ip, "Big");
    let thunk_call = call_expr(&ip, "RunThunk");
    let lazy_call = call_expr(&ip, "RunLazyFn");

    // 1. 0-ary const_cache is not poisoned by a fuel-exhausted probe.
    let err = ip.eval_pure_bounded(&big_call, &Env::default(), 50).unwrap_err();
    assert!(err.is_fuel_exhausted(), "expected fuel exhaustion, got: {err}");
    assert!(!ip.const_def_evaluated(big_def), "const_cache must not be populated on fuel exhaustion");

    // 2. Non-strict operator argument (bind_eager_arg / ThunkMemo) propagates
    //    fuel exhaustion immediately instead of deferring or poisoning.
    let err = ip.eval_pure_bounded(&thunk_call, &Env::default(), 50).unwrap_err();
    assert!(err.is_fuel_exhausted(), "expected fuel exhaustion through non-strict call, got: {err}");

    // 3. LazyFcn::apply preserves fuel exhaustion across ValueError and
    //    does not memoize the abort.
    let err = ip.eval_pure_bounded(&lazy_call, &Env::default(), 50).unwrap_err();
    assert!(err.is_fuel_exhausted(), "expected fuel exhaustion through LazyFcn, got: {err}");

    // 4. Subsequent unbudgeted runtime evaluations succeed cleanly.
    let big_val = ip.eval(&big_call, &Env::default(), &Ctx::NONE).unwrap();
    assert_eq!(tlx_value::ops::cardinality(&big_val).unwrap(), 256);
    assert!(ip.const_def_evaluated(big_def));
    assert_eq!(ip.eval(&thunk_call, &Env::default(), &Ctx::NONE).unwrap(), big_val);
    assert_eq!(ip.eval(&lazy_call, &Env::default(), &Ctx::NONE).unwrap(), Value::Int(257));
}

/// `split_actions` still splits small constant bounds (`Pow(1..4)` -> 16
/// actions), falls back to an unsplit action on `Pow(1..22)` without
/// starving sibling small disjuncts, and rolls back side effects when an
/// impure split probe exhausts fuel.
#[test]
fn split_actions_fuel_preserves_small_splits_and_rolls_back_effects() {
    let body = format!(
        "\
EXTENDS Integers, FiniteSets, TLC
VARIABLE x
{POW_DEF}
SmallNext == \\E p \\in Pow(1..4) : x' = Cardinality(p)
BigNext == \\E p \\in Pow(1..22) : x' = Cardinality(p)
MixedNext == BigNext \\/ SmallNext
ImpureBigNext == \\E p \\in (IF PrintT(\"aborted-split\") /\\ TLCSet(1, 99) THEN Pow(1..22) ELSE {{}}) : x' = 1
ImpureSmallNext == \\E p \\in (IF PrintT(\"kept-split\") /\\ TLCSet(2, 42) THEN {{1, 2}} ELSE {{}}) : x' = p
"
    );
    let ip = interp_with("SplitActionsFuel", &body);

    let small = ip.split_actions(&call_expr(&ip, "SmallNext"), None);
    assert_eq!(small.len(), 16, "Pow(1..4) must still split into 16 actions");

    let big = ip.split_actions(&call_expr(&ip, "BigNext"), None);
    assert_eq!(big.len(), 1, "Pow(1..22) must fall back to a single unsplit action");

    let mixed = ip.split_actions(&call_expr(&ip, "MixedNext"), None);
    assert_eq!(mixed.len(), 17, "BigNext fallback (1) must not starve SmallNext (16)");

    // Aborted impure split must leak neither PrintT output nor TLCSet registers.
    let (impure_big, lines_big) = Interp::hold_output(|| ip.split_actions(&call_expr(&ip, "ImpureBigNext"), None));
    assert_eq!(impure_big.len(), 1);
    assert!(lines_big.is_empty(), "aborted split leaked output: {lines_big:?}");
    assert_eq!(ip.get_register(1), None, "aborted split leaked TLCSet register 1");

    // Successful impure split commits both output and register updates.
    let (impure_small, lines_small) = Interp::hold_output(|| ip.split_actions(&call_expr(&ip, "ImpureSmallNext"), None));
    assert_eq!(impure_small.len(), 2);
    assert_eq!(lines_small, vec!["\"kept-split\""]);
    assert_eq!(ip.get_register(2), Some(Value::Int(42)));
}

/// Regression for lazy `FilterSet` + `fn_construct_in` size precheck and
/// `AssertError`: fuel exhaustion must mark TLS before converting through
/// `ValueError`, propagate out of `AssertError`, and never poison
/// `const_cache`.
#[test]
fn lazy_filter_and_assert_error_propagate_fuel_without_poison() {
    let body = "\
EXTENDS Integers, Sequences, TLCExt
Good == {} \\in {s \\in SUBSET {1} : Len([i \\in 1..100 |-> i]) = 100}
CheckErr == AssertError(
\"Attempted to compute the value of an expression of form\\nCHOOSE x \\\\in S: P, but no element of S satisfied P.\",
CHOOSE i \\in 1..500 : FALSE
)
";
    let ip = interp_with("FuelFilterAssertErr", body);
    let good_def = ip.root_def("Good").unwrap();
    let good_call = call_expr(&ip, "Good");
    let err = ip.eval_pure_bounded(&good_call, &Env::default(), 50).unwrap_err();
    assert!(err.is_fuel_exhausted(), "expected fuel exhaustion through FilterSet, got: {err}");
    assert!(!ip.const_def_evaluated(good_def), "FilterSet fuel abort must not poison const_cache");
    assert_eq!(ip.eval(&good_call, &Env::default(), &Ctx::NONE).unwrap(), Value::TRUE);

    let check_def = ip.root_def("CheckErr").unwrap();
    let check_call = call_expr(&ip, "CheckErr");
    let err = ip.eval_pure_bounded(&check_call, &Env::default(), 50).unwrap_err();
    assert!(err.is_fuel_exhausted(), "AssertError must propagate fuel exhaustion, got: {err}");
    assert!(!ip.const_def_evaluated(check_def), "AssertError fuel abort must not poison const_cache");
    assert_eq!(ip.eval(&check_call, &Env::default(), &Ctx::NONE).unwrap(), Value::TRUE);
}

/// Aborted action splits must restore `TLCSet("exit", TRUE)` and refuse
/// managed file writes (`CSVWrite`) before touching disk.
#[test]
fn aborted_splits_do_not_commit_exit_or_file_writes() {
    let dir = tlx_testkit::TempDir::new("split-effects-rollback");
    let csv_path = dir.join("aborted.csv");
    let csv_lit = csv_path.to_string_lossy().replace('\\', "\\\\");
    let body = format!(
        "\
EXTENDS Integers, FiniteSets, TLC, CSV
VARIABLE x
{POW_DEF}
ExitAbortedNext == \\E p \\in (IF TLCSet(\"exit\", TRUE) THEN Pow(1..22) ELSE {{}}) : x' = 1
FileWriteNext == \\E p \\in (IF CSVWrite(\"%1$s\", <<1>>, \"{csv_lit}\") THEN {{1, 2}} ELSE {{}}) : x' = p
OnlyExit == TLCSet(\"exit\", TRUE)
"
    );
    let path = dir.write("SplitEffects.tla", &tlx_testkit::module("SplitEffects", &body));
    let ip = Interp::new(Program::load(&path, &[]).unwrap(), Config::default()).unwrap();

    let actions = ip.split_actions(&call_expr(&ip, "ExitAbortedNext"), None);
    assert_eq!(actions.len(), 1);
    assert!(!ip.exit_requested(), "aborted split leaked TLCSet(\"exit\", TRUE)");

    let actions = ip.split_actions(&call_expr(&ip, "FileWriteNext"), None);
    assert_eq!(actions.len(), 1);
    assert!(!csv_path.exists(), "speculative split must not write to disk");

    // `without_effects` also restores `run.exit`.
    let v = ip.eval_pure_bounded(&call_expr(&ip, "OnlyExit"), &Env::default(), 1000).unwrap();
    assert_eq!(v, Value::TRUE);
    assert!(!ip.exit_requested(), "without_effects leaked TLCSet(\"exit\", TRUE)");
}

/// Factorial and exponential materializers (`Permutations`, `SetToSeqs`,
/// `SetToSeq`, `AllSubSeqs`) charge fuel before allocation and fall back
/// cleanly during action splitting.
#[test]
fn factorial_and_exponential_builtins_respect_fuel() {
    let body = "\
EXTENDS Integers, FiniteSets, SequencesExt, TLC
VARIABLE x
PermSmall == Permutations(1..3)
PermMed == Permutations(1..6)
SeqsMed == SetToSeqs(1..6)
SetSeqMed == SetToSeq(SUBSET (1..12))
SetSeqOverflow == SetToSeq(SUBSET (1..70))
SubSeqsMed == AllSubSeqs(<<1, 2, 3, 4, 5, 6, 7, 8>>)
PermSplitNext == \\E p \\in Permutations(1..11) : x' = p[1]
SetSeqSplitNext == \\E p \\in SetToSeq(SUBSET (1..22)) : x' = 1
";
    let ip = interp_with("FuelCombinatorics", body);

    for name in ["PermMed", "SeqsMed", "SetSeqMed", "SubSeqsMed"] {
        let def = ip.root_def(name).unwrap();
        let err = ip.eval_pure_bounded(&call_expr(&ip, name), &Env::default(), 100).unwrap_err();
        assert!(err.is_fuel_exhausted(), "{name}: expected fuel exhaustion, got: {err}");
        assert!(!ip.const_def_evaluated(def), "{name}: fuel abort must not poison const_cache");
    }

    // `SUBSET (1..70)` overflows TLC's 32-bit set size in O(1); preserve
    // TLC's real Overflow error without allocating or misreporting fuel.
    let err = ip.eval_pure_bounded(&call_expr(&ip, "SetSeqOverflow"), &Env::default(), 100).unwrap_err();
    assert!(!err.is_fuel_exhausted(), "SetSeqOverflow must preserve TLC Overflow, got: {err}");
    assert!(err.to_string().contains("Overflow"), "SetSeqOverflow: expected Overflow, got: {err}");

    // Control: small permutations still evaluate cleanly under fuel.
    let small = ip.eval_pure_bounded(&call_expr(&ip, "PermSmall"), &Env::default(), 1000).unwrap();
    assert_eq!(tlx_value::ops::cardinality(&small).unwrap(), 6);

    // Production split budget rejects factorial/exponential bounds in O(1).
    assert_eq!(ip.split_actions(&call_expr(&ip, "PermSplitNext"), None).len(), 1);
    assert_eq!(ip.split_actions(&call_expr(&ip, "SetSeqSplitNext"), None).len(), 1);
}

/// `Cardinality` (`java_override`) must preserve fuel exhaustion instead of
/// wrapping it as a real evaluation error, and unknown-size lazy powersets
/// (`SUBSET {s \in ...}`) must respect fuel before allocating subsets.
#[test]
fn cardinality_and_unknown_lazy_subsets_respect_fuel_without_poison() {
    let body = "\
EXTENDS Integers, FiniteSets, Sequences, SequencesExt
CardFilter == Cardinality({s \\in SUBSET (1..8) : 1 \\in s \\/ 2 \\in s})
UnknownSub == Len(SetToSeq(SUBSET {s \\in SUBSET (1..3) : TRUE}))
HugeFilteredSub == SetToSeq(SUBSET {s \\in SUBSET (1..5) : Cardinality(s) <= 3})
";
    let ip = interp_with("FuelCardUnknownLazy", body);

    let card_def = ip.root_def("CardFilter").unwrap();
    let card_call = call_expr(&ip, "CardFilter");
    let err = ip.eval_pure_bounded(&card_call, &Env::default(), 50).unwrap_err();
    assert!(err.is_fuel_exhausted(), "Cardinality must preserve fuel exhaustion, got: {err}");
    assert!(!ip.const_def_evaluated(card_def), "Cardinality fuel abort must not poison const_cache");
    assert_eq!(ip.eval(&card_call, &Env::default(), &Ctx::NONE).unwrap(), Value::Int(192));

    let unk_def = ip.root_def("UnknownSub").unwrap();
    let unk_call = call_expr(&ip, "UnknownSub");
    let err = ip.eval_pure_bounded(&unk_call, &Env::default(), 50).unwrap_err();
    assert!(err.is_fuel_exhausted(), "unknown-size SUBSET must respect 50-step fuel, got: {err}");
    assert!(!ip.const_def_evaluated(unk_def), "unknown-size SUBSET fuel abort must not poison const_cache");
    assert_eq!(ip.eval(&unk_call, &Env::default(), &Ctx::NONE).unwrap(), Value::Int(256));

    let huge_def = ip.root_def("HugeFilteredSub").unwrap();
    let huge_call = call_expr(&ip, "HugeFilteredSub");
    let err = ip.eval_pure_bounded(&huge_call, &Env::default(), Interp::CONST_FOLD_EVAL_FUEL).unwrap_err();
    assert!(err.is_fuel_exhausted(), "2^26 filtered SUBSET must exhaust production fuel, got: {err}");
    assert!(!ip.const_def_evaluated(huge_def));
}

/// Startup liveness `leaves` runs under `without_effects` (`DRY`) and must
/// still enter `SplitProbeGuard` so `IOExec` in a `Next` existential bound
/// never executes during model construction (even with a temporal PROPERTY).
#[test]
fn liveness_leaves_and_pure_probes_do_not_execute_io_exec() {
    let dir = tlx_testkit::TempDir::new("liveness-ioexec-guard");
    let marker = dir.join("ran.txt");
    let marker_lit = marker.to_string_lossy().replace('\\', "\\\\");
    let tla = format!(
        "\
---- MODULE LiveIOExec ----
EXTENDS Integers, IOUtils
VARIABLE x
Init == x \\in {{}}
Next == \\E p \\in (IF IOExec(<<\"sh\", \"-c\", \"echo ran > {marker_lit}\">>).exitValue = 0 THEN {{1, 2}} ELSE {{}}) : x' = p
Prop == <>(x = 1)
====
"
    );
    let cfg = "INIT Init\nNEXT Next\nPROPERTY Prop\n";
    let path = dir.write("LiveIOExec.tla", &tla);
    let prog = Program::load(&path, &[]).unwrap();
    let cfg = tlx_front::cfg::parse_cfg(cfg).unwrap();
    let ip = Interp::new(prog, cfg).unwrap();
    let _model = crate::InterpModel::new(ip.clone()).unwrap();
    assert!(!marker.exists(), "startup split / liveness::leaves must not run IOExec");
}

/// Concurrent `without_effects` (e.g. a `TLX_PARANOID=1` worker) must
/// suppress its own dry `TLCSet("exit", TRUE)` without ever erasing another
/// worker's real `TLCSet("exit", TRUE)`.
#[test]
fn dry_eval_does_not_erase_concurrent_worker_exit_request() {
    let body = "\
EXTENDS TLC
TriggerExit == TLCSet(\"exit\", TRUE)
";
    let ip = interp_with("DryExitRace", body);
    let trigger = call_expr(&ip, "TriggerExit");
    let b1 = Arc::new(std::sync::Barrier::new(2));
    let b2 = Arc::new(std::sync::Barrier::new(2));

    let ip_dry = Arc::clone(&ip);
    let trig_dry = trigger.clone();
    let b1_dry = Arc::clone(&b1);
    let b2_dry = Arc::clone(&b2);
    let dry_thread = std::thread::spawn(move || {
        ip_dry.without_effects(|| {
            b1_dry.wait();
            b2_dry.wait();
            assert_eq!(ip_dry.eval(&trig_dry, &Env::default(), &Ctx::NONE).unwrap(), Value::TRUE);
        });
    });

    b1.wait();
    assert_eq!(ip.eval(&trigger, &Env::default(), &Ctx::NONE).unwrap(), Value::TRUE);
    assert!(ip.exit_requested());
    b2.wait();

    dry_thread.join().unwrap();
    assert!(ip.exit_requested(), "dry thread drop must not erase concurrent worker's exit request");
}

/// Function sets with huge domains and singleton ranges (`[D -> {FALSE}]`)
/// have cardinality 1, so fuel must account for domain preparation and
/// function width before materializing `D` or building wide functions.
#[test]
fn fcn_set_large_domain_singleton_range_aborts_before_materialization() {
    let body = "\
EXTENDS Integers, FiniteSetsExt
VARIABLE x
Small == \\E f \\in [SUBSET (1..5) -> {FALSE}] : f[{}] = FALSE
Wide == \\E f \\in [1..100 -> {FALSE}] : f[1] = FALSE
Huge == \\E f \\in [SUBSET (1..22) -> {FALSE}] : f[{}] = FALSE
Nested == \\E g \\in [[SUBSET (1..22) -> {FALSE}] -> {TRUE}] : g \\in {}
KSubHuge == \\E s \\in kSubset(4194304, SUBSET (1..22)) : s = {}
CapHuge == \\E s \\in (SUBSET (1..22) \\cap {}) : TRUE
Init == x \\in {}
Next == \\E f \\in [SUBSET (1..22) -> {FALSE}] : x' = f[{}]
";
    let ip = interp_with("FcnSetDomFuel", body);

    // Small domains with reduced fuel abort cleanly without poisoning const_cache,
    // and subsequent unlimited evaluation succeeds.
    for name in ["Small", "Wide"] {
        let def = ip.root_def(name).unwrap();
        let call = call_expr(&ip, name);
        let err = ip.eval_pure_bounded(&call, &Env::default(), 50).unwrap_err();
        assert!(err.is_fuel_exhausted(), "{name} must exhaust reduced fuel, got: {err}");
        assert!(!ip.const_def_evaluated(def), "{name} must not poison const_cache");
        assert_eq!(ip.eval(&call, &Env::default(), &Ctx::NONE).unwrap(), Value::TRUE);
    }

    // Production fuel refuses exponential domains before materialization.
    for name in ["Huge", "Nested", "KSubHuge", "CapHuge"] {
        let call = call_expr(&ip, name);
        let err = ip.eval_pure_bounded(&call, &Env::default(), Interp::CONST_FOLD_EVAL_FUEL).unwrap_err();
        assert!(err.is_fuel_exhausted(), "{name} must exhaust production fuel, got: {err}");
    }

    // Action splitting falls back cleanly without materializing SUBSET (1..22).
    let actions = ip.split_actions(&call_expr(&ip, "Next"), None);
    assert_eq!(actions.len(), 1);

    // Streaming function-set width check: domain preparation (40) fits in 60,
    // then building the first 40-key function exceeds remaining fuel (20).
    let wide_fcn_set = tlx_value::ops::fcn_set(&tlx_value::ops::interval(1, 40), &tlx_value::ops::interval(0, 1)).unwrap();
    let err = ip.with_eval_fuel(60, || tlx_value::ops::for_each_enumerated(&wide_fcn_set, &mut |_| Ok(true))).unwrap_err();
    assert!(err.to_string().contains("step budget exhausted"), "width charge must abort, got: {err}");
}

/// Hashing a lazy memo key (`(1..260) \X (1..260)`) inside `LazyMemo`
/// during startup action splitting or bounded `keep_lazy`/`strict` calls
/// must never panic in `Value::hash` or `Value::eq`, and unlimited
/// evaluation must still compute `F[Grid] = 1`.
#[test]
fn lazy_memo_key_does_not_panic_during_bounded_probes() {
    let body = "\
EXTENDS Integers, FiniteSets
VARIABLE x
Grid == (1..260) \\X (1..260)
F[t \\in SUBSET Grid] == IF Cardinality(t) = 0 THEN 0 ELSE 1 + F[{}]
App == F[Grid]
Init == x \\in {}
Next == \\E i \\in 1..(F[Grid] + 1) : x' = i
";
    let ip = interp_with("LazyMemoKeyFuel", body);

    // Production-fuel action splitting must not panic on F[Grid] insertion.
    let actions = ip.split_actions(&call_expr(&ip, "Next"), None);
    assert!(!actions.is_empty());

    // Bounded lookups/insertions in BOTH strict (`keep_lazy = false`) and
    // `keep_lazy = true` modes must not panic on lazy keys, even with tight
    // remaining fuel.
    let f_val = ip.eval(&call_expr(&ip, "F"), &Env::default(), &Ctx::NONE.lazy(true)).unwrap();
    let grid_val = ip.eval(&call_expr(&ip, "Grid"), &Env::default(), &Ctx::NONE).unwrap();
    for keep_lazy in [false, true] {
        let res = ip.with_eval_fuel(Interp::SPLIT_EVAL_FUEL, || tlx_value::ops::apply_with_lazy(&f_val, &grid_val, keep_lazy));
        assert_eq!(res.unwrap(), Value::Int(1));
    }

    // Unlimited evaluation still computes `F[Grid] = 1` cleanly.
    assert_eq!(ip.eval(&call_expr(&ip, "App"), &Env::default(), &Ctx::NONE).unwrap(), Value::Int(1));

    // Subsequent bounded probes after unlimited caching of normalized Grid
    // must also succeed without panicking across both memo modes.
    for keep_lazy in [false, true] {
        let res = ip.with_eval_fuel(Interp::SPLIT_EVAL_FUEL, || tlx_value::ops::apply_with_lazy(&f_val, &grid_val, keep_lazy));
        assert_eq!(res.unwrap(), Value::Int(1));
    }
}

/// `AreConnectedIn` must prepare query keys through the same fallible path
/// as stored graph nodes so lazy query arguments never panic in `Value::hash`
/// under bounded probes, and unlimited evaluation still yields `TRUE`.
#[test]
fn graph_are_connected_in_lazy_query_does_not_panic_under_fuel() {
    let body = "\
EXTENDS Graphs
VARIABLE x
Grid == (1..100) \\X (1..100)
G == [node |-> {Grid}, edge |-> {}]
A == AreConnectedIn(Grid, Grid, G)
Init == x \\in {}
Next == \\E i \\in (IF A THEN {1, 2} ELSE {}) : x' = i
";
    let ip = interp_with("GraphConnectedFuel", body);

    // Production-fuel action splitting must not panic on query lookup.
    let actions = ip.split_actions(&call_expr(&ip, "Next"), None);
    assert!(!actions.is_empty());

    // Tight reduced fuel where Graph::new finishes storing Grid and the
    // query lookup runs out of fuel must return FuelExhausted cleanly and
    // leave const_cache unpoisoned.
    let ip_tight = interp_with("GraphConnectedFuelTight", body);
    let a_def = ip_tight.root_def("A").unwrap();
    let a_call = call_expr(&ip_tight, "A");
    let err = ip_tight.eval_pure_bounded(&a_call, &Env::default(), 55_000).unwrap_err();
    assert!(err.is_fuel_exhausted(), "expected fuel exhaustion on query key prep, got: {err}");
    assert!(!ip_tight.const_def_evaluated(a_def), "aborted AreConnectedIn must not poison const_cache");
    assert_eq!(ip_tight.eval(&a_call, &Env::default(), &Ctx::NONE).unwrap(), Value::TRUE);
}

/// `SimplePath` must charge fuel before allocating each emitted path so
/// factorial path generation on complete graphs aborts cleanly during
/// startup probes while unlimited evaluation still returns all paths.
#[test]
fn graph_simple_path_aborts_before_factorial_allocation() {
    let body = "\
EXTENDS Integers, FiniteSets, Graphs
VARIABLE x
Small == Cardinality(SimplePath([node |-> 1..6, edge |-> (1..6) \\X (1..6)]))
Init == x \\in {}
Next == \\E p \\in SimplePath([node |-> 1..12, edge |-> (1..12) \\X (1..12)]) : x' = Len(p)
";
    let ip = interp_with("GraphSimplePathFuel", body);

    // Small complete graph with reduced fuel aborts without poisoning cache.
    let small_def = ip.root_def("Small").unwrap();
    let small_call = call_expr(&ip, "Small");
    let err = ip.eval_pure_bounded(&small_call, &Env::default(), 200).unwrap_err();
    assert!(err.is_fuel_exhausted(), "Small SimplePath must exhaust reduced fuel, got: {err}");
    assert!(!ip.const_def_evaluated(small_def), "aborted SimplePath must not poison const_cache");
    // sum_{k=1..6} P(6, k) = 6 + 30 + 120 + 360 + 720 + 720 = 1956
    assert_eq!(ip.eval(&small_call, &Env::default(), &Ctx::NONE).unwrap(), Value::Int(1956));

    // Complete graph on 1..12 has > 12! simple paths; action splitting must
    // abort cleanly on fuel and fall back to the unsplit Next action.
    let actions = ip.split_actions(&call_expr(&ip, "Next"), None);
    assert_eq!(actions.len(), 1);
}

/// Structurally hashable built-in sets (`Nat`, `Int`, `STRING`, `Seq`) —
/// both top-level and nested inside graph nodes — must keep working in
/// unlimited graph queries while `Seq` of a lazy set remains fuel-bounded.
#[test]
fn graph_builtin_infinite_set_nodes_preserved_in_unlimited_eval() {
    let body = "\
EXTENDS Graphs
G == [node |-> {Nat}, edge |-> {}]
A == IsStronglyConnected(G)
B == AreConnectedIn(Nat, Nat, G)
Nested == [node |-> {<<Nat, Seq(Int)>>, [a |-> STRING]}, edge |-> {<<<<Nat, Seq(Int)>>, [a |-> STRING]>>}]
C == AreConnectedIn(<<Nat, Seq(Int)>>, [a |-> STRING], Nested)
Grid == (1..100) \\X (1..100)
SeqGrid == AreConnectedIn(Seq(Grid), Seq(Grid), [node |-> {Seq(Grid)}, edge |-> {}])
";
    let ip = interp_with("GraphBuiltinNodes", body);
    assert_eq!(ip.eval(&call_expr(&ip, "A"), &Env::default(), &Ctx::NONE).unwrap(), Value::TRUE);
    assert_eq!(ip.eval(&call_expr(&ip, "B"), &Env::default(), &Ctx::NONE).unwrap(), Value::TRUE);
    assert_eq!(ip.eval(&call_expr(&ip, "C"), &Env::default(), &Ctx::NONE).unwrap(), Value::TRUE);

    // `Seq` over a lazy set prepares its inner base fallibly under fuel.
    let sg_def = ip.root_def("SeqGrid").unwrap();
    let sg_call = call_expr(&ip, "SeqGrid");
    let err = ip.eval_pure_bounded(&sg_call, &Env::default(), 55_000).unwrap_err();
    assert!(err.is_fuel_exhausted(), "expected fuel exhaustion on Seq(Grid), got: {err}");
    assert!(!ip.const_def_evaluated(sg_def), "aborted Seq(Grid) must not poison const_cache");
    assert_eq!(ip.eval(&sg_call, &Env::default(), &Ctx::NONE).unwrap(), Value::TRUE);
}

/// `Interp::with_suppressed_print` sets `suppress_print` inside its scope and
/// restores the prior value on normal return, nested entry, and panic unwind
/// (`CODE-12`).
#[test]
fn with_suppressed_print_restores_across_nesting_and_unwind() {
    let ip = interp();
    assert!(!ip.print_suppressed());

    let out = ip.with_suppressed_print(|| {
        assert!(ip.print_suppressed());
        ip.with_suppressed_print(|| {
            assert!(ip.print_suppressed());
            42
        })
    });
    assert_eq!(out, 42);
    assert!(!ip.print_suppressed());

    // Unwind from false -> true restores to false.
    let panicked = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
        ip.with_suppressed_print(|| {
            assert!(ip.print_suppressed());
            panic!("abort suppressed print");
        });
    }));
    assert!(panicked.is_err());
    assert!(!ip.print_suppressed());

    // Unwind from an already-suppressed outer state restores to true.
    ip.set_suppress_print(true);
    let panicked = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
        ip.with_suppressed_print(|| {
            assert!(ip.print_suppressed());
            panic!("abort nested suppressed print");
        });
    }));
    assert!(panicked.is_err());
    assert!(ip.print_suppressed());
    ip.set_suppress_print(false);
}

/// Dropping an `Interp` releases its `REGISTERS` `TLCSet` entries on the
/// dropping thread immediately, and long-lived worker threads prune entries
/// whose owning `Interp` was dropped on another thread (`CODE-12`, `CODE-15`).
#[test]
fn dropped_interp_releases_tls_registers_same_and_cross_thread() {
    // 1. Same-thread drop of a worker-populated `REGISTERS` entry removes it immediately.
    let ip_same = interp();
    let uid_same = ip_same.uid();
    std::thread::spawn(move || {
        ip_same.set_register(7, Value::Int(99));
        REGISTERS.with(|r| assert!(r.borrow().contains_key(&uid_same)));
        drop(ip_same);
        REGISTERS.with(|r| assert!(!r.borrow().contains_key(&uid_same), "Drop for Interp must evict its REGISTERS entry"));
    })
    .join()
    .unwrap();

    // 2. Cross-thread drop: worker thread populates `REGISTERS` for `ip1`, main
    //    thread drops `ip1`, then worker thread runs `ip2` and prunes dead `ip1`.
    let (tx, rx) = std::sync::mpsc::channel::<Arc<Interp>>();
    let (ack_tx, ack_rx) = std::sync::mpsc::channel::<(u64, bool)>();
    let worker = std::thread::spawn(move || {
        while let Ok(ip) = rx.recv() {
            let uid = ip.uid();
            ip.set_register(1, Value::Int(uid as i64));
            let present = REGISTERS.with(|r| r.borrow().contains_key(&uid));
            drop(ip);
            let _ = ack_tx.send((uid, present));
        }
    });

    // Keep an extra Arc on the main thread so `ip1` is dropped on the MAIN thread,
    // not inside the worker thread!
    let ip1 = interp();
    let uid1 = ip1.uid();
    tx.send(Arc::clone(&ip1)).unwrap();
    let (got_uid1, present1) = ack_rx.recv().unwrap();
    assert_eq!(got_uid1, uid1);
    assert!(present1);
    drop(ip1); // Dropped on main thread -> worker thread's Weak<()> is now dead.

    // Next Interp on the same worker thread prunes `uid1` before inserting `uid2`.
    let ip2 = interp();
    let uid2 = ip2.uid();
    let (check_tx, check_rx) = std::sync::mpsc::channel::<bool>();
    // Spawn a verification via a second dedicated worker-reuse test where the
    // worker explicitly reports whether `uid1` was pruned.
    tx.send(Arc::clone(&ip2)).unwrap();
    let (got_uid2, present2) = ack_rx.recv().unwrap();
    assert_eq!(got_uid2, uid2);
    assert!(present2);
    drop(tx);
    worker.join().unwrap();
    drop(ip2);

    // Explicit assertion on the reused thread: `uid_a` is gone after `ip_b` runs.
    let (tx2, rx2) = std::sync::mpsc::channel::<(Arc<Interp>, u64)>();
    let worker2 = std::thread::spawn(move || {
        // First message: populate `ip_a`.
        let (ip_a, _) = rx2.recv().unwrap();
        ip_a.set_register(0, Value::Int(123));
        let has_a = REGISTERS.with(|r| r.borrow().contains_key(&ip_a.uid()));
        drop(ip_a);
        check_tx.send(has_a).unwrap();

        // Second message: after main dropped `ip_a`, populate `ip_b` and verify `uid_a` was pruned.
        let (ip_b, uid_a) = rx2.recv().unwrap();
        ip_b.set_register(0, Value::Int(456));
        let still_has_a = REGISTERS.with(|r| r.borrow().contains_key(&uid_a));
        drop(ip_b);
        check_tx.send(still_has_a).unwrap();
    });

    let ip_a = interp();
    let uid_a = ip_a.uid();
    tx2.send((Arc::clone(&ip_a), 0)).unwrap();
    assert!(check_rx.recv().unwrap());
    drop(ip_a);

    let ip_b = interp();
    tx2.send((Arc::clone(&ip_b), uid_a)).unwrap();
    assert!(!check_rx.recv().unwrap(), "reused worker thread must prune dropped Interp's REGISTERS entry");
    drop(tx2);
    worker2.join().unwrap();
    drop(ip_b);
}

/// `TlcCache` releases pure cached entries and their backing capacity when
/// `cache_mem::shrink()` advances the epoch, while preserving effectful
/// `TLCCache` entries so side effects are not silently re-executed (`CODE-15`).
#[test]
fn tlc_cache_releases_pure_entries_on_cache_mem_shrink() {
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

    let body = "\
EXTENDS Integers, TLC, TLCExt
PureCached(k) == TLCCache(k + 100, k)
EffCached == TLCCache(CASE TLCSet(1, (IF TLCGet(1) = TLCGet(1) THEN TLCGet(1) + 1 ELSE 1)) -> 7, {1})
";
    let ip = interp_with("TlcCacheShrink", body);
    ip.set_register(1, Value::Int(0));

    let pure_def = ip.root_def("PureCached").unwrap();
    let pure_call = |k: i64| {
        tlx_sema::hir::Expr::new(
            tlx_sema::hir::ExprKind::Apply {
                op: tlx_sema::hir::OpRef::Def(pure_def),
                args: vec![tlx_sema::hir::Expr::new(tlx_sema::hir::ExprKind::Num(k.into()), Span::default())],
            },
            Span::default(),
        )
    };
    assert_eq!(ip.eval(&pure_call(5), &Env::default(), &Ctx::NONE).unwrap(), Value::Int(105));
    assert_eq!(ip.eval(&pure_call(6), &Env::default(), &Ctx::NONE).unwrap(), Value::Int(106));
    assert_eq!(ip.tlc_cache.pure_entry_count(), 2);
    assert!(ip.tlc_cache.pure_capacity() > 0);

    let eff_call = call_expr(&ip, "EffCached");
    assert_eq!(ip.eval(&eff_call, &Env::default(), &Ctx::NONE).unwrap(), Value::Int(7));
    assert_eq!(ip.get_register(1), Some(Value::Int(1)));
    assert_eq!(ip.tlc_cache.pinned_entry_count(), 1);

    let e0 = tlx_runtime::cache_mem::epoch();
    assert!(tlx_runtime::cache_mem::shrink(), "cache_mem::shrink must reclaim pure TLCCache entries");
    assert_eq!(tlx_runtime::cache_mem::epoch(), e0 + 1);
    assert_eq!(ip.tlc_cache.pure_entry_count(), 0, "pure TLCCache entries must be cleared");
    assert_eq!(ip.tlc_cache.pure_capacity(), 0, "pure TLCCache backing capacity must be released");
    assert_eq!(ip.tlc_cache.pinned_entry_count(), 1, "effectful TLCCache entry must survive shrink");
    assert!(!tlx_runtime::cache_mem::Shrinker::shrink(&*ip.tlc_cache), "second shrink with empty pure TLCCache must report false");

    // Pure entries recompute cleanly; effectful entry still hits cache without re-running TLCSet.
    assert_eq!(ip.eval(&pure_call(5), &Env::default(), &Ctx::NONE).unwrap(), Value::Int(105));
    assert_eq!(ip.tlc_cache.pure_entry_count(), 1);
    assert_eq!(ip.eval(&eff_call, &Env::default(), &Ctx::NONE).unwrap(), Value::Int(7));
    assert_eq!(ip.get_register(1), Some(Value::Int(1)));
}

/// `TLCCache` must not force lazy closure bodies on the first miss (empty
/// site) and must run slow-path `eq_tlc` comparisons outside the cache lock
/// so re-entrant lazy closures cannot deadlock.
#[test]
fn tlc_cache_does_not_force_lazy_closure_on_first_miss() {
    let body = "\
EXTENDS Integers, TLC, TLCExt
LazyClosure == TLCCache(42, [i \\in SUBSET (1..3) |-> TLCSet(1, TLCGet(1) + 1)])
ReentrantClosure(x) == TLCCache(x + 1, [i \\in SUBSET {1} |-> TLCCache(10, 0)])
RunReentrant == <<ReentrantClosure(1), ReentrantClosure(2)>>
";
    let ip = interp_with("TlcCacheLazyKey", body);
    ip.set_register(1, Value::Int(0));

    let v = ip.eval(&call_expr(&ip, "LazyClosure"), &Env::default(), &Ctx::NONE).unwrap();
    assert_eq!(v, Value::Int(42));
    assert_eq!(ip.get_register(1), Some(Value::Int(0)), "first miss on an empty site must not force lazy closure body");

    // Second call with a re-entrant lazy closure compares outside the cache
    // lock without deadlocking and reuses the first cached value (2, not 3).
    assert_eq!(
        ip.eval(&call_expr(&ip, "RunReentrant"), &Env::default(), &Ctx::NONE).unwrap(),
        Value::tuple(vec![Value::Int(2), Value::Int(2)])
    );
}

/// Non-recomputable `TLCCache` entries must preserve first-result reuse across
/// `cache_mem::shrink()`, >65,536 distinct keys, and lazy return values while
/// never creating an `Arc<Interp>` reference cycle (`CODE-09`, `CODE-15`).
#[test]
fn tlc_cache_preserves_first_result_across_shrink_capacity_and_lazy_returns() {
    struct ResetPressure;
    impl Drop for ResetPressure {
        fn drop(&mut self) {
            tlx_runtime::cache_mem::reset_pressure();
        }
    }

    let _lock = crate::memo::CACHE_MEM_TEST_LOCK.lock().unwrap_or_else(|e| e.into_inner());
    let _reset = ResetPressure;
    tlx_runtime::cache_mem::reset_pressure();

    // 1. Effectful `TLCCache` across 65,537 distinct keys + repeat of key 1 never evicts.
    let cap_body = "\
EXTENDS Integers, TLC, TLCExt
Inc(v) == CASE TLCSet(1, TLCGet(1) + 1) -> v
Cached(k) == TLCCache(Inc(7), k)
FillAndRepeat ==
    LET ok == \\A k \\in 1..65537 : Cached(k) = 7
    IN IF ok /\\ Cached(1) = 7 THEN TLCGet(1) ELSE -1
";
    let ip_cap = interp_with("TlcCacheCap", cap_body);
    ip_cap.set_register(1, Value::Int(0));
    assert_eq!(
        ip_cap.eval(&call_expr(&ip_cap, "FillAndRepeat"), &Env::default(), &Ctx::NONE).unwrap(),
        Value::Int(65_537),
        "effectful TLCCache must not evict key 1 after 65,537 distinct keys"
    );

    // 2. Lazy return value `TLCCache(Inc([i \in Nat |-> i]), k)` caches on first
    //    call (incrementing once) and drops `Interp` immediately with zero cycles.
    let lazy_body = "\
EXTENDS Integers, TLC, TLCExt
Inc(v) == CASE TLCSet(1, TLCGet(1) + 1) -> v
Lazy(k) == TLCCache(Inc([i \\in Nat |-> i]), k)
Pair == <<Lazy(1)[1], Lazy(1)[2]>>
";
    let ip_lazy = interp_with("TlcCacheLazyRet", lazy_body);
    let weak_lazy = Arc::downgrade(&ip_lazy);
    ip_lazy.set_register(1, Value::Int(0));
    assert_eq!(
        ip_lazy.eval(&call_expr(&ip_lazy, "Pair"), &Env::default(), &Ctx::NONE).unwrap(),
        Value::tuple(vec![Value::Int(1), Value::Int(2)])
    );
    assert_eq!(ip_lazy.get_register(1), Some(Value::Int(1)), "lazy TLCCache return must be cached and evaluated once");
    drop(ip_lazy);
    assert_eq!(weak_lazy.strong_count(), 0, "cached lazy return in TlcCache must not retain Interp");

    // 3. Closure-independent pure `Pure(k) == TLCCache(k, 0)` must remain pinned
    //    across `cache_mem::shrink()`, returning 1, 1, 1 (never 1, 1, 3).
    let pure_body = "\
EXTENDS Integers, TLCExt
Pure(k) == TLCCache(k, 0)
P1 == Pure(1)
P2 == Pure(2)
P3 == Pure(3)
Det(k) == TLCCache(k + 10, k)
D1 == Det(1)
";
    let ip_pure = interp_with("TlcCacheClosurePin", pure_body);
    assert_eq!(ip_pure.eval(&call_expr(&ip_pure, "P1"), &Env::default(), &Ctx::NONE).unwrap(), Value::Int(1));
    assert_eq!(ip_pure.eval(&call_expr(&ip_pure, "P2"), &Env::default(), &Ctx::NONE).unwrap(), Value::Int(1));
    assert_eq!(ip_pure.eval(&call_expr(&ip_pure, "D1"), &Env::default(), &Ctx::NONE).unwrap(), Value::Int(11));
    assert_eq!(ip_pure.tlc_cache.pinned_entry_count(), 1);
    assert_eq!(ip_pure.tlc_cache.pure_entry_count(), 1);

    assert!(tlx_runtime::cache_mem::shrink(), "cache_mem::shrink must still reclaim closure-determined Det(1)");
    assert_eq!(ip_pure.tlc_cache.pure_entry_count(), 0);
    assert_eq!(ip_pure.tlc_cache.pinned_entry_count(), 1);
    assert_eq!(
        ip_pure.eval(&call_expr(&ip_pure, "P3"), &Env::default(), &Ctx::NONE).unwrap(),
        Value::Int(1),
        "closure-independent Pure(k) == TLCCache(k, 0) must keep first result across shrink"
    );
}

/// Storing lazy values (`LambdaFcn`, `FilterSet`) in `TLCSet` registers on a
/// non-main worker thread or on the main thread must never create an
/// `Arc<Interp>` cycle or prevent dead-UID pruning on reused worker threads
/// (`CODE-12`, `CODE-15`).
#[test]
fn lazy_register_values_do_not_retain_interp_or_defeat_dead_uid_pruning() {
    let body = "\
EXTENDS Integers, TLC
SetLazyFcn == TLCSet(2, [i \\in Nat |-> i])
SetLazyFilter == TLCSet(3, {i \\in Nat : i > 0})
ReadLazy == TLCGet(2)[5]
";

    // 1. Main thread + worker copy with lazy function and lazy filter in registers.
    let ip_main = interp_with("LazyRegMain", body);
    let weak_main = Arc::downgrade(&ip_main);
    assert_eq!(ip_main.eval(&call_expr(&ip_main, "SetLazyFcn"), &Env::default(), &Ctx::NONE).unwrap(), Value::TRUE);
    assert_eq!(ip_main.eval(&call_expr(&ip_main, "SetLazyFilter"), &Env::default(), &Ctx::NONE).unwrap(), Value::TRUE);
    assert_eq!(ip_main.eval(&call_expr(&ip_main, "ReadLazy"), &Env::default(), &Ctx::NONE).unwrap(), Value::Int(5));
    drop(ip_main);
    assert_eq!(weak_main.strong_count(), 0, "main_registers holding lazy values must not retain Interp");

    // 2. Reused non-main worker thread: store `[i \in Nat |-> i]` in TLS REGISTERS,
    //    drop external Arc<Interp>, assert Weak<Interp> hits 0 immediately, then
    //    run a second Interp on the same worker and verify the dead UID was pruned.
    let (tx, rx) = std::sync::mpsc::channel::<(Arc<Interp>, Option<u64>)>();
    let (ack_tx, ack_rx) = std::sync::mpsc::channel::<bool>();
    let worker = std::thread::spawn(move || {
        // First run: populate TLS REGISTERS with a lazy function on this worker.
        let (ip1, _) = rx.recv().unwrap();
        let uid1 = ip1.uid();
        assert_eq!(ip1.eval(&call_expr(&ip1, "SetLazyFcn"), &Env::default(), &Ctx::NONE).unwrap(), Value::TRUE);
        assert_eq!(ip1.eval(&call_expr(&ip1, "ReadLazy"), &Env::default(), &Ctx::NONE).unwrap(), Value::Int(5));
        let present = REGISTERS.with(|r| r.borrow().contains_key(&uid1));
        drop(ip1);
        ack_tx.send(present).unwrap();

        // Second run: after main thread drops `ip1`, populate `ip2` and check `uid1` was pruned.
        let (ip2, check_uid) = rx.recv().unwrap();
        assert_eq!(ip2.eval(&call_expr(&ip2, "SetLazyFcn"), &Env::default(), &Ctx::NONE).unwrap(), Value::TRUE);
        let still_present = REGISTERS.with(|r| r.borrow().contains_key(&check_uid.unwrap()));
        drop(ip2);
        ack_tx.send(still_present).unwrap();
    });

    let ip1 = interp_with("LazyRegWorker1", body);
    let uid1 = ip1.uid();
    let weak1 = Arc::downgrade(&ip1);
    tx.send((Arc::clone(&ip1), None)).unwrap();
    assert!(ack_rx.recv().unwrap(), "worker TLS REGISTERS must hold ip1 while live");
    drop(ip1);
    assert_eq!(weak1.strong_count(), 0, "TLS REGISTERS holding lazy function must not retain Interp");
    assert!(weak1.upgrade().is_none());

    let ip2 = interp_with("LazyRegWorker2", body);
    let weak2 = Arc::downgrade(&ip2);
    tx.send((Arc::clone(&ip2), Some(uid1))).unwrap();
    assert!(!ack_rx.recv().unwrap(), "reused worker thread must prune dropped Interp's lazy-value REGISTERS entry");
    drop(tx);
    worker.join().unwrap();
    drop(ip2);
    assert_eq!(weak2.strong_count(), 0);
}

/// `depth::is_depth_error` uses structural tagging on `EvalErrorData` rather
/// than matching diagnostic message text, including across `EvalError ->
/// ValueError -> EvalError` round-trips (`CODE-04`, `CODE-13`).
#[test]
fn depth_error_uses_structural_tag_independent_of_message_text() {
    let span = Span::default();
    let mut err = crate::depth::error(span);
    assert!(crate::depth::is_depth_error(&err));
    assert!(err.is_non_cacheable_abort());
    assert!(!err.is_speculative_abort(), "depth overflow is user-visible, not a speculative abort");

    // Mutating the formatted diagnostic message preserves the structural tag.
    err.message = "reformatted stack overflow text".into();
    assert!(crate::depth::is_depth_error(&err));
    assert!(err.is_non_cacheable_abort());

    // Round-tripping through `ValueError` (even after Display/clone) preserves
    // the structural tag and span without comparing strings.
    let val_err: tlx_value::ValueError = err.into();
    assert_eq!(val_err.message(), "reformatted stack overflow text");
    let cloned_val_err = val_err.clone();
    let round_tripped: EvalError = cloned_val_err.into();
    assert!(crate::depth::is_depth_error(&round_tripped));
    assert_eq!(round_tripped.message, "reformatted stack overflow text");
    assert_eq!(round_tripped.span, Some(span));

    // A plain error whose message text happens to match `OVERFLOW_MESSAGE` is
    // NOT misclassified as a structural depth error.
    let fake = EvalError::new(tlx_base::stack::OVERFLOW_MESSAGE);
    assert!(!crate::depth::is_depth_error(&fake));
    assert!(!fake.is_non_cacheable_abort());

    // An outer lazy `ValueError` that renders an inner depth `ValueError`
    // during formatting must NOT inherit the inner error's abort classification
    // or span (formatting is side-effect free, CODE-13 / ARCH-02).
    let inner_for_outer = val_err.clone();
    let outer_lazy = tlx_value::ValueError::lazy(tlx_value::ValueErrorKind::General, move || format!("outer: {inner_for_outer}"));
    let outer_eval: EvalError = outer_lazy.into();
    assert!(
        !crate::depth::is_depth_error(&outer_eval),
        "outer lazy ValueError rendering an inner depth error must not inherit DepthOverflow"
    );
    assert_eq!(outer_eval.span, None, "outer lazy ValueError must not inherit inner depth span");
    assert_eq!(outer_eval.message, "outer: reformatted stack overflow text");

    // Formatting `val_err` via Display/Debug/PartialEq must leave unrelated
    // `ValueError` conversions unaffected.
    let _ = val_err.to_string();
    let unrelated: EvalError = tlx_value::ValueError::new(tlx_base::stack::OVERFLOW_MESSAGE).into();
    assert!(!crate::depth::is_depth_error(&unrelated));
}

/// `cache_mem::shrink()` must not evict `TLCCache` entries when equal closures
/// can have different TLA+ representations (such as `1..2` vs `{1, 2}`),
/// protecting both representation-sensitive helpers (`Show(x) == ToString(x)`)
/// and identity returns (`ToString(TLCCache(k, k))`), while still reclaiming
/// scalar-keyed pure arithmetic (`CODE-09`).
#[test]
fn tlc_cache_shrink_preserves_first_representation_for_equal_closures() {
    struct ResetPressure;
    impl Drop for ResetPressure {
        fn drop(&mut self) {
            tlx_runtime::cache_mem::reset_pressure();
        }
    }
    let _lock = crate::memo::CACHE_MEM_TEST_LOCK.lock().unwrap_or_else(|e| e.into_inner());
    let _reset = ResetPressure;
    tlx_runtime::cache_mem::reset_pressure();

    let body = "\
EXTENDS Integers, TLC, TLCExt
Show(x) == ToString(x)
Cached(k) == TLCCache(Show(k), k)
Id(k) == TLCCache(k, k)
Arith(k) == TLCCache(k + 100, k)
PairArith(a, b) == TLCCache(a + b, <<a, b>>)
C1 == Cached(1..2)
C2 == Cached({1, 2})
C3 == Cached({1, 2})
I1 == ToString(Id(1..2))
I2 == ToString(Id({1, 2}))
I3 == ToString(Id({1, 2}))
A1 == Arith(7)
P1 == PairArith(3, 4)
";
    let ip = interp_with("TlcCacheReprPin", body);
    let expected = Value::str("1..2");

    assert_eq!(ip.eval(&call_expr(&ip, "C1"), &Env::default(), &Ctx::NONE).unwrap(), expected);
    assert_eq!(ip.eval(&call_expr(&ip, "C2"), &Env::default(), &Ctx::NONE).unwrap(), expected);
    assert_eq!(ip.eval(&call_expr(&ip, "I1"), &Env::default(), &Ctx::NONE).unwrap(), expected);
    assert_eq!(ip.eval(&call_expr(&ip, "I2"), &Env::default(), &Ctx::NONE).unwrap(), expected);
    assert_eq!(ip.eval(&call_expr(&ip, "A1"), &Env::default(), &Ctx::NONE).unwrap(), Value::Int(107));
    assert_eq!(ip.eval(&call_expr(&ip, "P1"), &Env::default(), &Ctx::NONE).unwrap(), Value::Int(7));
    assert_eq!(ip.tlc_cache.pinned_entry_count(), 2);
    assert_eq!(ip.tlc_cache.pure_entry_count(), 2);

    assert!(tlx_runtime::cache_mem::shrink(), "scalar-keyed arithmetic entries must be reclaimed by shrink");
    assert_eq!(ip.tlc_cache.pure_entry_count(), 0);
    assert_eq!(ip.tlc_cache.pinned_entry_count(), 2);

    assert_eq!(
        ip.eval(&call_expr(&ip, "C3"), &Env::default(), &Ctx::NONE).unwrap(),
        expected,
        "Cached({{1, 2}}) after shrink must retain first representation from Cached(1..2)"
    );
    assert_eq!(
        ip.eval(&call_expr(&ip, "I3"), &Env::default(), &Ctx::NONE).unwrap(),
        expected,
        "ToString(Id({{1, 2}})) after shrink must retain first representation from Id(1..2)"
    );
}

/// Storing lazy values in `TLCSet` registers or `TLCCache` detaches only the
/// stored copies: unrelated external lazy values created before OR after the
/// write — and lazy values read back via `TLCGet` / `TLCCache` — stay valid
/// after the caller drops its `Arc<Interp>`, and teardown completes as soon as
/// the external values are released (including nested captured closures on a
/// reused worker thread).
#[test]
fn lazy_register_and_cache_writes_preserve_external_lazy_values_and_teardown() {
    let body = "\
EXTENDS Integers, TLC, TLCExt
Free(k) == [i \\in Nat |-> i + k]
SetReg == TLCSet(2, [i \\in Nat |-> i])
SetNested == LET g == [j \\in Nat |-> j + 1] IN TLCSet(3, [i \\in Nat |-> g[i]])
GetReg == TLCGet(2)
CacheLazy(k) == TLCCache([i \\in Nat |-> i * k], k)
";
    let call_int = |ip: &Interp, name: &str, arg: i128| {
        let d = ip.prog.defs.iter().position(|d| d.name.as_ref() == name).expect(name);
        Expr::new(
            ExprKind::Apply {
                op: tlx_sema::hir::OpRef::Def(tlx_sema::hir::DefId(d as u32)),
                args: vec![Expr::new(ExprKind::Num(arg), Span::default())],
            },
            Span::default(),
        )
    };
    let ip = interp_with("LazyExternalKeepAlive", body);
    let weak = Arc::downgrade(&ip);

    let f1 = ip.eval(&call_int(&ip, "Free", 10), &Env::default(), &Ctx::NONE).unwrap();
    assert_eq!(ip.eval(&call_expr(&ip, "SetReg"), &Env::default(), &Ctx::NONE).unwrap(), Value::TRUE);
    assert_eq!(ip.eval(&call_expr(&ip, "SetNested"), &Env::default(), &Ctx::NONE).unwrap(), Value::TRUE);
    let _first_cache = ip.eval(&call_int(&ip, "CacheLazy", 2), &Env::default(), &Ctx::NONE).unwrap();
    let f2 = ip.eval(&call_int(&ip, "Free", 20), &Env::default(), &Ctx::NONE).unwrap();
    let from_reg = ip.eval(&call_expr(&ip, "GetReg"), &Env::default(), &Ctx::NONE).unwrap();
    let from_cache = ip.eval(&call_int(&ip, "CacheLazy", 2), &Env::default(), &Ctx::NONE).unwrap();
    drop(_first_cache);
    drop(ip);

    assert!(weak.strong_count() > 0, "external lazy values must keep their interpreter alive");
    assert_eq!(tlx_value::ops::apply(&f1, &Value::Int(1)).unwrap(), Value::Int(11));
    assert_eq!(tlx_value::ops::apply(&f2, &Value::Int(1)).unwrap(), Value::Int(21));
    assert_eq!(tlx_value::ops::apply(&from_reg, &Value::Int(5)).unwrap(), Value::Int(5));
    assert_eq!(tlx_value::ops::apply(&from_cache, &Value::Int(4)).unwrap(), Value::Int(8));

    drop(f1);
    drop(f2);
    drop(from_reg);
    drop(from_cache);
    assert_eq!(weak.strong_count(), 0, "dropping external lazy values must release Interp despite lazy registers/cache");

    // Verify nested captured lazy closure in TLS REGISTERS also tears down and
    // is pruned on a reused worker thread.
    let (tx, rx) = std::sync::mpsc::channel::<(Arc<Interp>, Option<u64>)>();
    let (ack_tx, ack_rx) = std::sync::mpsc::channel::<bool>();
    let worker = std::thread::spawn(move || {
        let (ip1, _) = rx.recv().unwrap();
        let uid1 = ip1.uid();
        assert_eq!(ip1.eval(&call_expr(&ip1, "SetNested"), &Env::default(), &Ctx::NONE).unwrap(), Value::TRUE);
        let present = REGISTERS.with(|r| r.borrow().contains_key(&uid1));
        drop(ip1);
        ack_tx.send(present).unwrap();

        let (ip2, check_uid) = rx.recv().unwrap();
        assert_eq!(ip2.eval(&call_expr(&ip2, "SetReg"), &Env::default(), &Ctx::NONE).unwrap(), Value::TRUE);
        let still_present = REGISTERS.with(|r| r.borrow().contains_key(&check_uid.unwrap()));
        drop(ip2);
        ack_tx.send(still_present).unwrap();
    });

    let ip1 = interp_with("LazyNestedWorker1", body);
    let uid1 = ip1.uid();
    let weak1 = Arc::downgrade(&ip1);
    tx.send((Arc::clone(&ip1), None)).unwrap();
    assert!(ack_rx.recv().unwrap());
    drop(ip1);
    assert_eq!(weak1.strong_count(), 0, "nested captured lazy closure in TLS REGISTERS must not retain Interp");

    let ip2 = interp_with("LazyNestedWorker2", body);
    let weak2 = Arc::downgrade(&ip2);
    tx.send((Arc::clone(&ip2), Some(uid1))).unwrap();
    assert!(!ack_rx.recv().unwrap(), "reused worker must prune nested-closure REGISTERS entry");
    drop(tx);
    worker.join().unwrap();
    drop(ip2);
    assert_eq!(weak2.strong_count(), 0);
}

/// Lazy `EXCEPT` wrappers (`ExceptFcn` in `tlx-value`) stored in `TLCSet`
/// registers or `TLCCache` must detach their base, key, and replacement value
/// without forcing the domain, allow immediate interpreter teardown + dead-UID
/// pruning, and evaluate both updated and unchanged indices after reattaching.
#[test]
fn lazy_except_updates_detach_for_registers_and_cache_and_work_after_reattach() {
    let body = "\
EXTENDS Integers, TLC, TLCExt
SetExcept == TLCSet(2, [[i \\in Nat |-> 0] EXCEPT ![1] = 3])
GetExcept == TLCGet(2)
CacheExceptApply == TLCCache([[i \\in Nat |-> 0] EXCEPT ![1] = 3], 2)[1]
CacheExceptVal(k) == TLCCache([[i \\in Nat |-> 0] EXCEPT ![1] = 3], k)
SetNestedExcept == TLCSet(3, [[[i \\in Nat |-> i] EXCEPT ![1] = 30] EXCEPT ![2] = 40])
GetNestedExcept == TLCGet(3)
";
    let call_int = |ip: &Interp, name: &str, arg: i128| {
        let d = ip.prog.defs.iter().position(|d| d.name.as_ref() == name).expect(name);
        Expr::new(
            ExprKind::Apply {
                op: tlx_sema::hir::OpRef::Def(tlx_sema::hir::DefId(d as u32)),
                args: vec![Expr::new(ExprKind::Num(arg), Span::default())],
            },
            Span::default(),
        )
    };

    // 1. TLCSet with ExceptFcn on main thread: read back, drop Interp, apply
    //    both updated and unchanged indices, then drop and assert strong_count == 0.
    let ip1 = interp_with("LazyExceptReg", body);
    let weak1 = Arc::downgrade(&ip1);
    assert_eq!(ip1.eval(&call_expr(&ip1, "SetExcept"), &Env::default(), &Ctx::NONE).unwrap(), Value::TRUE);
    assert_eq!(ip1.eval(&call_expr(&ip1, "SetNestedExcept"), &Env::default(), &Ctx::NONE).unwrap(), Value::TRUE);
    let reg_fn = ip1.eval(&call_expr(&ip1, "GetExcept"), &Env::default(), &Ctx::NONE).unwrap();
    let nested_fn = ip1.eval(&call_expr(&ip1, "GetNestedExcept"), &Env::default(), &Ctx::NONE).unwrap();
    drop(ip1);
    assert_eq!(tlx_value::ops::apply(&reg_fn, &Value::Int(1)).unwrap(), Value::Int(3));
    assert_eq!(tlx_value::ops::apply(&reg_fn, &Value::Int(2)).unwrap(), Value::Int(0));
    assert_eq!(tlx_value::ops::apply(&nested_fn, &Value::Int(1)).unwrap(), Value::Int(30));
    assert_eq!(tlx_value::ops::apply(&nested_fn, &Value::Int(2)).unwrap(), Value::Int(40));
    assert_eq!(tlx_value::ops::apply(&nested_fn, &Value::Int(5)).unwrap(), Value::Int(5));
    drop(reg_fn);
    drop(nested_fn);
    assert_eq!(weak1.strong_count(), 0, "ExceptFcn stored in TLCSet must not retain Interp");

    // 2. TLCCache with ExceptFcn: direct apply and cached read-back both tear down cleanly.
    let ip2 = interp_with("LazyExceptCache", body);
    let weak2 = Arc::downgrade(&ip2);
    assert_eq!(ip2.eval(&call_expr(&ip2, "CacheExceptApply"), &Env::default(), &Ctx::NONE).unwrap(), Value::Int(3));
    drop(ip2);
    assert_eq!(weak2.strong_count(), 0, "ExceptFcn stored in TLCCache must not retain Interp");

    let ip3 = interp_with("LazyExceptCacheHit", body);
    let weak3 = Arc::downgrade(&ip3);
    let _first = ip3.eval(&call_int(&ip3, "CacheExceptVal", 2), &Env::default(), &Ctx::NONE).unwrap();
    let hit = ip3.eval(&call_int(&ip3, "CacheExceptVal", 2), &Env::default(), &Ctx::NONE).unwrap();
    drop(_first);
    drop(ip3);
    assert_eq!(tlx_value::ops::apply(&hit, &Value::Int(1)).unwrap(), Value::Int(3));
    assert_eq!(tlx_value::ops::apply(&hit, &Value::Int(7)).unwrap(), Value::Int(0));
    drop(hit);
    assert_eq!(weak3.strong_count(), 0, "reattached ExceptFcn from TLCCache hit must release Interp on drop");

    // 3. Reused non-main worker thread prunes dead UID for ExceptFcn in TLS REGISTERS.
    let (tx, rx) = std::sync::mpsc::channel::<(Arc<Interp>, Option<u64>)>();
    let (ack_tx, ack_rx) = std::sync::mpsc::channel::<bool>();
    let worker = std::thread::spawn(move || {
        let (w1, _) = rx.recv().unwrap();
        let uid1 = w1.uid();
        assert_eq!(w1.eval(&call_expr(&w1, "SetExcept"), &Env::default(), &Ctx::NONE).unwrap(), Value::TRUE);
        let present = REGISTERS.with(|r| r.borrow().contains_key(&uid1));
        drop(w1);
        ack_tx.send(present).unwrap();

        let (w2, check_uid) = rx.recv().unwrap();
        assert_eq!(w2.eval(&call_expr(&w2, "SetExcept"), &Env::default(), &Ctx::NONE).unwrap(), Value::TRUE);
        let still_present = REGISTERS.with(|r| r.borrow().contains_key(&check_uid.unwrap()));
        drop(w2);
        ack_tx.send(still_present).unwrap();
    });

    let w1 = interp_with("LazyExceptWorker1", body);
    let uid1 = w1.uid();
    let weak_w1 = Arc::downgrade(&w1);
    tx.send((Arc::clone(&w1), None)).unwrap();
    assert!(ack_rx.recv().unwrap());
    drop(w1);
    assert_eq!(weak_w1.strong_count(), 0, "worker TLS REGISTERS holding ExceptFcn must not retain Interp");

    let w2 = interp_with("LazyExceptWorker2", body);
    let weak_w2 = Arc::downgrade(&w2);
    tx.send((Arc::clone(&w2), Some(uid1))).unwrap();
    assert!(!ack_rx.recv().unwrap(), "reused worker must prune ExceptFcn REGISTERS entry");
    drop(tx);
    worker.join().unwrap();
    drop(w2);
    assert_eq!(weak_w2.strong_count(), 0);
}

/// Detaching and reattaching shared DAG values (via `TLCSet`/`TLCGet` or
/// `RecursiveFcn` memoization) must preserve sharing in O(nodes) instead of
/// expanding exponentially (`2^N - 1`).
#[test]
fn detach_reattach_and_recursive_memo_preserve_dag_sharing() {
    fn count_distinct_tuples(v: &Value, seen: &mut std::collections::HashSet<usize>) {
        if let Value::Tuple(es) = v {
            let ptr = Arc::as_ptr(es) as *const () as usize;
            if seen.insert(ptr) {
                for elem in es.iter() {
                    count_distinct_tuples(elem, seen);
                }
            }
        }
    }

    fn leftmost_leaf(mut v: &Value) -> &Value {
        while let Value::Tuple(es) = v {
            v = &es[0];
        }
        v
    }

    // 1. 12-level LET DAG round-tripped through TLCSet / TLCGet (both while
    //    the original DAG is live and after dropping the original).
    let let_dag_body = "\
EXTENDS Integers, TLC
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
StoreDag == CASE TLCSet(1, BuildDag(0)) -> TRUE
LoadDag == TLCGet(1)
";
    let call_int = |ip: &Interp, name: &str, arg: i128| {
        let d = ip.prog.defs.iter().position(|d| d.name.as_ref() == name).expect(name);
        Expr::new(
            ExprKind::Apply {
                op: tlx_sema::hir::OpRef::Def(tlx_sema::hir::DefId(d as u32)),
                args: vec![Expr::new(ExprKind::Num(arg), Span::default())],
            },
            Span::default(),
        )
    };
    let ip_dag = interp_with("LazyDagReg", let_dag_body);
    let weak_dag = Arc::downgrade(&ip_dag);
    let orig = ip_dag.eval(&call_int(&ip_dag, "BuildDag", 0), &Env::default(), &Ctx::NONE).unwrap();
    let mut orig_ptrs = std::collections::HashSet::new();
    count_distinct_tuples(&orig, &mut orig_ptrs);
    assert_eq!(orig_ptrs.len(), 12);

    assert_eq!(ip_dag.eval(&call_expr(&ip_dag, "StoreDag"), &Env::default(), &Ctx::NONE).unwrap(), Value::TRUE);
    drop(orig);
    let loaded = ip_dag.eval(&call_expr(&ip_dag, "LoadDag"), &Env::default(), &Ctx::NONE).unwrap();
    let mut loaded_ptrs = std::collections::HashSet::new();
    count_distinct_tuples(&loaded, &mut loaded_ptrs);
    assert_eq!(loaded_ptrs.len(), 12, "TLCSet/TLCGet round trip must preserve 12 shared tuple allocations, not expand to 4095");
    drop(ip_dag);
    assert_eq!(tlx_value::ops::apply(leftmost_leaf(&loaded), &Value::Int(9)).unwrap(), Value::Int(9));
    drop(loaded);
    assert_eq!(weak_dag.strong_count(), 0, "dropping LET DAG loaded from TLCGet must release Interp cleanly");

    // 2. Recursive memo DAG `f[n] == <<f[n-1], f[n-1]>>` without TLCSet storage:
    //    must stay at 12 distinct tuple allocations (not 4,095) and tear down cleanly.
    let rec_body = "\
EXTENDS Integers, TLC
Tree == CASE TLCSet(1, 0) ->
    LET f[n \\in 0..12] == IF n = 0 THEN [i \\in Nat |-> i]
                         ELSE <<f[n - 1], f[n - 1]>>
    IN f[12]
StoreTree == TLCSet(2, Tree)
LoadTree == TLCGet(2)
";
    let ip_rec = interp_with("LazyRecDag", rec_body);
    let weak_rec = Arc::downgrade(&ip_rec);
    let tree = ip_rec.eval(&call_expr(&ip_rec, "Tree"), &Env::default(), &Ctx::NONE).unwrap();
    let mut rec_ptrs = std::collections::HashSet::new();
    count_distinct_tuples(&tree, &mut rec_ptrs);
    assert_eq!(rec_ptrs.len(), 12, "recursive memo DAG must stay at 12 distinct tuple allocations, not 4095");

    // Also round-trip the recursive tree through TLCSet/TLCGet and check sharing + teardown.
    assert_eq!(ip_rec.eval(&call_expr(&ip_rec, "StoreTree"), &Env::default(), &Ctx::NONE).unwrap(), Value::TRUE);
    drop(tree);
    let reloaded = ip_rec.eval(&call_expr(&ip_rec, "LoadTree"), &Env::default(), &Ctx::NONE).unwrap();
    let mut reloaded_ptrs = std::collections::HashSet::new();
    count_distinct_tuples(&reloaded, &mut reloaded_ptrs);
    assert_eq!(reloaded_ptrs.len(), 12, "TLCSet/TLCGet on recursive DAG must stay at 12 distinct tuple allocations");
    drop(ip_rec);
    assert_eq!(tlx_value::ops::apply(leftmost_leaf(&reloaded), &Value::Int(7)).unwrap(), Value::Int(7));
    drop(reloaded);
    assert_eq!(weak_rec.strong_count(), 0, "dropping recursive DAG tree must release Interp cleanly");
}
