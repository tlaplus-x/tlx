//! The value store with the switch on (`TLX_VALUE_STORE=1`,
//! docs/configuration.md; it is off by default): a run with a `Dyn` slot
//! keeps its values in the store, a full budget is a hard error naming the
//! way out, default and explicit checkpoints persist `model-store` and
//! recover cleanly (including multi-run recovery in one process where each
//! `Store` allocates a fresh uid), and a run whose slots all have fixed
//! shapes stores nothing.
//!
//! The switch itself (its values, the unset default, the interaction with
//! `TLX_ESCAPE`) is parsed in `tlx_compile::settings` and tested there: this
//! binary runs one process with one environment.

use std::sync::{Arc, Once};
use std::time::Duration;

use tlx_compile::enc::{check_from, Checked};
use tlx_runtime::io::{Spill, SpillConfig};
use tlx_runtime::{AfterCommit, CheckpointConfig, Checkpointer, Options, Outcome, Recovery};
use tlx_testkit::spec::{load, run_mode, Mode};
use tlx_testkit::TempDir;

/// A bag keyed by records containing an interval field (a `Dyn` shape, so the
/// store holds it). Every step adds one key, so the states' bags are all new
/// nodes.
const BAG: &str = r#"---- MODULE Bag ----
EXTENDS Naturals, Sequences, TLC
VARIABLES bag, n
K(i) == [id |-> i, log |-> <<i, {0..0, {1}}>>]
Init == bag = (K(0) :> 0) /\ n = 0
Next == n < 1000 /\ bag' = bag @@ (K(n + 1) :> n) /\ n' = n + 1
====
"#;

/// A bag spec whose level-251 frontier holds 1,500 distinct 251-key bags
/// simultaneously: even after live-root GC drops the archive, the live
/// frontier alone exceeds a tight budget, verifying that genuine live-root
/// exhaustion still stops cleanly with the budget error.
const WIDE_BAG: &str = r#"---- MODULE WideBag ----
EXTENDS Naturals, Sequences, TLC
VARIABLES bag, n, branch
K(i) == [id |-> i, log |-> <<i, {0..0, {1}}>>]
Init == bag = (K(0) :> 0) /\ n = 0 /\ branch = 0
Next == \/ n < 250 /\ bag' = bag @@ (K(n + 1) :> n) /\ n' = n + 1 /\ branch' = 0
        \/ n = 250 /\ branch = 0 /\ \E b \in 1..1500 :
             bag' = bag @@ (K(1000 + b) :> b) /\ n' = 251 /\ branch' = b
====
"#;

/// A multi-worker mid-level transient churn spec: steps 0..120 build a
/// 121-key bag, step 120 fans out to 64 parallel tasks at level 121, step 121
/// performs 6,400 `bag' = bag @@ (K(...) :> j)` merges inside ONE single level
/// (~14.5 MiB of transient `Store` nodes, ~227 KiB per task) filtered by
/// `CONSTRAINT Bound` down to 4 live states, and step 122 reuses `ConstBag`.
const MID_LEVEL_CHURN: &str = r#"---- MODULE MidLevelChurn ----
EXTENDS Naturals, Sequences, TLC
VARIABLES bag, w, step, tag
K(i) == [id |-> i, log |-> <<i, i + 1, {0..0, {1}}>>]
ConstBag == (K(999999) :> 42)
Init == bag = ConstBag /\ w = 0 /\ step = 0 /\ tag = 0
Next == \/ step < 120 /\ bag' = bag @@ (K(step + 1) :> step) /\ w' = 0 /\ step' = step + 1 /\ tag' = 0
        \/ step = 120 /\ \E id \in 1..64 :
             bag' = bag @@ (K(1000 + id) :> id) /\ w' = id /\ step' = 121 /\ tag' = 0
        \/ step = 121 /\ \E j \in 1..100 :
             bag' = bag @@ (K(w * 100000 + j) :> j) /\ w' = w /\ step' = 122 /\ tag' = j
        \/ step = 122 /\ bag' = ConstBag /\ w' = w /\ step' = 123 /\ tag' = tag
Bound == step < 122 \/ (tag = 1 /\ w <= 4)
====
"#;
const MID_LEVEL_CFG: &str = "INIT Init\nNEXT Next\nCONSTRAINT Bound\nCHECK_DEADLOCK FALSE\n";

/// Every slot of this run has a fixed shape (an integer): nothing of it
/// is a handle.
const FIXED: &str = r#"---- MODULE Fixed ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x < 6 /\ x' = x + 1
====
"#;

const CFG: &str = "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n";

/// The environment of every test in this file: the store on, the escape
/// experiment off. (The compiled tier parses the settings once per process,
/// so a test that wants another environment needs another process - the CLI
/// tests' business, not this binary's.)
fn store_on_environment() {
    static ONCE: Once = Once::new();
    ONCE.call_once(|| {
        std::env::set_var("TLX_VALUE_STORE", "1");
        std::env::remove_var("TLX_ESCAPE");
        // Run the generated code, not only the closure IR.
        std::env::set_var("TLX_NATIVE_SYNC", "1");
    });
}

/// The compiled run of `src` under `cfg` and `opts`: its model and its counts.
fn compiled_cfg(src: &str, cfg: &str, opts: &Options) -> Result<(tlx_compile::enc::EncModel, (u64, u64, u32)), String> {
    store_on_environment();
    let model = load(src, cfg);
    model.ip.set_run_config(opts.workers, opts.check_deadlock);
    let (m, r) = tlx_compile::enc::check(Arc::new(model), opts, 16)?;
    assert!(matches!(r.outcome, Outcome::Ok), "{:?}", r.outcome);
    Ok((m, (r.stats.generated, r.stats.distinct, r.stats.depth)))
}

/// The compiled run of `src` under `CFG` and `opts`: its model and its counts.
fn compiled(src: &str, opts: &Options) -> Result<(tlx_compile::enc::EncModel, (u64, u64, u32)), String> {
    compiled_cfg(src, CFG, opts)
}

/// The interpreter's counts, the semantic reference (compat.md §0).
fn interpreted_cfg(src: &str, cfg: &str) -> (u64, u64, u32) {
    let s = run_mode(src, cfg, Mode::Interp);
    assert_eq!(s.outcome, "Ok");
    (s.generated, s.distinct, s.depth)
}

/// The interpreter's counts under `CFG`.
fn interpreted(src: &str) -> (u64, u64, u32) {
    interpreted_cfg(src, CFG)
}

fn options() -> Options {
    Options { workers: 1, check_deadlock: false, ..Default::default() }
}

/// The checkpointer of a run that takes checkpoints (or, with `explicit`
/// false, one that holds TLC's default interval or a state trigger).
fn checkpointer(explicit: bool, every_states: Option<u64>, after: AfterCommit) -> Arc<Checkpointer> {
    let every = (!explicit && every_states.is_none()).then(|| Duration::from_secs(30 * 60));
    Checkpointer::new(CheckpointConfig { every, every_states, after, identity: Vec::new(), report: None, explicit })
}

#[test]
fn a_dyn_slot_is_a_store_slot_with_the_switch_on() {
    let want = interpreted(BAG);
    let (m, got) = compiled(BAG, &options()).unwrap();
    assert_eq!(got, want);
    let store = m.value_store().expect("the switch holds a Dyn slot in the value store");
    assert!(store.stats().nodes > 0, "the run stored no values");
    assert_eq!(m.bailouts.get(), 0, "action runs fell back to the interpreter");
    assert!(m.layout.vars.iter().any(|s| matches!(s, tlx_layout::Shape::Ref(_))), "no slot is a handle");
}

#[test]
fn a_run_of_fixed_shapes_stores_nothing() {
    let want = interpreted(FIXED);
    let (m, got) = compiled(FIXED, &options()).unwrap();
    assert_eq!(got, want);
    // No slot is a handle and no value was stored: a run whose shapes are
    // all fixed neither encodes nor fingerprints through the store.
    assert!(m.value_store().is_none(), "a fixed-shape run took the store path");
    assert!(!m.layout.vars.iter().any(|s| matches!(s, tlx_layout::Shape::Ref(_))), "a slot became a handle");
}

/// The values of the `BAG` run, in bytes: what its store holds once the
/// whole search is done. The budget tests below are relative to it, so a
/// larger spec does not invalidate their numbers.
fn bag_bytes() -> usize {
    let (m, _) = compiled(BAG, &options()).unwrap();
    let bytes = m.value_store().expect("the run's store").held_bytes();
    assert!(bytes > 0, "the run stored no values");
    bytes
}

#[test]
fn the_budget_is_the_runs_own_budget_not_a_fraction_of_it() {
    // The store replaces the `Dyn` interner, which had no limit of its
    // own: a value set that fits the run's memory budget must not end the
    // run (it used to stop at a quarter of it, which this budget is below).
    let bytes = bag_bytes();
    let budget = bytes + bytes / 4;
    let opts = Options { maxmem: budget, ..options() };
    let (m, got) = compiled(BAG, &opts).unwrap();
    assert_eq!(got, interpreted(BAG));
    assert_eq!(m.value_store().expect("the run's store").budget(), budget, "the store's budget is not the run's");
}

#[test]
fn a_full_store_is_a_hard_error_naming_the_way_out() {
    // Measure WIDE_BAG's full uncollected store size, then run with a budget
    // well below its live level-251 frontier (~6 MiB): even after live-root
    // GC reclaims dead nodes and drops the archive, the live frontier itself
    // exceeds the budget and the run ends cleanly with the budget error.
    let (m_full, _) = compiled(WIDE_BAG, &options()).unwrap();
    let full_bytes = m_full.value_store().expect("wide bag store").stats().node_bytes as usize;
    let budget = (full_bytes / 4).max(128 * 1024);
    let opts = Options { maxmem: budget, ..options() };
    let err = match compiled(WIDE_BAG, &opts) {
        Err(e) => e,
        Ok(_) => panic!("a live frontier exceeding budget ({budget}) must end the run"),
    };
    assert!(err.contains("the value store (TLX_VALUE_STORE) exceeded its budget of"), "{err}");
    assert!(err.contains("turn the store off (TLX_VALUE_STORE=0)"), "the error does not name the way out: {err}");
}

#[test]
fn safepoint_reclamation_handles_five_x_churn_single_and_multi_worker() {
    // 1. Multi-level frontier churn (BAG): cumulative bytes (~10+ MiB) exceed
    //    the budget by >= 5x while the live frontier is a single state.
    let full_bytes = bag_bytes();
    let budget = (full_bytes / 7).max(256 * 1024);
    assert!(full_bytes >= 5 * budget, "test setup requires >= 5x churn: full={full_bytes}, budget={budget}");
    let want = interpreted(BAG);
    let opts = Options { maxmem: budget, ..options() };
    let (m, got) = compiled(BAG, &opts).unwrap();
    assert_eq!(got, want);
    assert_eq!(m.bailouts.get(), 0, "GC churn fell back to interpreter");
    let st = m.value_store().expect("bag store").stats();
    assert!(st.gc_cycles >= 3, "expected multiple GC cycles, got {}", st.gc_cycles);
    assert!(
        st.reclaimed_bytes + st.node_bytes >= 5 * budget as u64,
        "expected >= 5x budget cumulative bytes processed: reclaimed={}, live={}, budget={}",
        st.reclaimed_bytes,
        st.node_bytes,
        budget
    );
    assert!(st.node_bytes <= budget as u64, "final live bytes {} exceeded budget {}", st.node_bytes, budget);

    // 2. Mid-level transient churn with both 1 and 4 workers: a single level
    //    generates >= 5x budget of transient bags filtered by CONSTRAINT.
    let want_mid = interpreted_cfg(MID_LEVEL_CHURN, MID_LEVEL_CFG);
    let (m_mid_full, _) = compiled_cfg(MID_LEVEL_CHURN, MID_LEVEL_CFG, &options()).unwrap();
    let mid_full_bytes = m_mid_full.value_store().expect("mid churn store").stats().node_bytes as usize;
    let mid_budget = (mid_full_bytes / 7).max(256 * 1024);
    assert!(mid_full_bytes >= 5 * mid_budget, "mid-level test setup requires >= 5x churn: full={mid_full_bytes}, budget={mid_budget}");
    for workers in [1, 4] {
        let opts = Options { workers, maxmem: mid_budget, ..options() };
        let (m, got) = compiled_cfg(MID_LEVEL_CHURN, MID_LEVEL_CFG, &opts).unwrap();
        assert_eq!(got, want_mid, "workers={workers}");
        assert_eq!(m.bailouts.get(), 0, "workers={workers} fell back to interpreter");
        let st = m.value_store().expect("mid churn store").stats();
        assert!(st.gc_cycles >= 2, "workers={workers}: expected mid-level GC cycles, got {}", st.gc_cycles);
        assert!(
            st.reclaimed_bytes + st.node_bytes >= 5 * mid_budget as u64,
            "workers={workers}: cumulative {} < 5x budget {}",
            st.reclaimed_bytes + st.node_bytes,
            mid_budget
        );
    }
}

#[test]
fn checkpoint_and_recovery_work_across_multiple_gc_cycles() {
    store_on_environment();
    let want = interpreted(BAG);
    let full_bytes = bag_bytes();
    let budget = (full_bytes / 6).max(256 * 1024);
    let md = TempDir::new("value-store-gc-recover");
    let spill = |reused: bool| Spill::new(SpillConfig { dir: Some(md.path().to_path_buf()), reused, ..Default::default() });

    // Run 1: force GC before checkpointing at 550 states.
    let ck1 = checkpointer(true, Some(550), AfterCommit::Stop(1));
    let opts1 = Options { maxmem: budget, checkpoint: Some(ck1.clone()), spill: spill(false), ..options() };
    let model1 = load(BAG, CFG);
    model1.ip.set_run_config(1, false);
    let Checked::Compiled(m1, _) = check_from(Arc::new(model1), &opts1, 16, None).unwrap() else {
        panic!("expected compiled run 1");
    };
    assert_eq!(ck1.count(), 1);
    assert!(m1.value_store().expect("store 1").stats().gc_cycles >= 1, "expected GC before checkpoint 1");

    // Run 2: recover sparse v2 model-store under the same tight budget and finish.
    let rec = Recovery::open(md.path()).unwrap();
    let ck2 = checkpointer(true, None, AfterCommit::Continue);
    let opts2 = Options { maxmem: budget, checkpoint: Some(ck2), spill: spill(true), ..options() };
    let model2 = load(BAG, CFG);
    model2.ip.set_run_config(1, false);
    let Checked::Compiled(m2, r2) = check_from(Arc::new(model2), &opts2, 16, Some(&rec)).unwrap() else {
        panic!("expected compiled recovery");
    };
    assert!(matches!(r2.outcome, Outcome::Ok), "{:?}", r2.outcome);
    assert_eq!((r2.stats.generated, r2.stats.distinct, r2.stats.depth), want);
    assert_eq!(m2.bailouts.get(), 0);
    assert!(m2.value_store().expect("store 2").stats().gc_cycles >= 1, "expected GC after recovery");
}

#[test]
fn default_interval_keeps_the_store_and_takes_checkpoints() {
    store_on_environment();
    let want = interpreted(BAG);
    let md = TempDir::new("value-store-default-ck");
    // `explicit: false` models a non-explicit checkpointer (like TLC's default
    // timer); triggering by states proves the driver does not strip it.
    let ck = checkpointer(false, Some(250), AfterCommit::Continue);
    let opts = Options {
        checkpoint: Some(ck.clone()),
        spill: Spill::new(SpillConfig { dir: Some(md.path().to_path_buf()), reused: false, ..Default::default() }),
        ..options()
    };
    let (m, got) = compiled(BAG, &opts).unwrap();
    assert_eq!(got, want);
    let store = m.value_store().expect("the default checkpoint interval keeps the store");
    assert!(store.stats().nodes > 0, "the run stored no values");
    assert!(ck.count() >= 1, "expected at least one checkpoint, got {}", ck.count());
}

#[test]
fn explicit_checkpoint_and_repeated_in_process_recovery_preserve_results() {
    store_on_environment();
    let want = interpreted(BAG);
    let md = TempDir::new("value-store-inproc-recover");
    let spill = |reused: bool| Spill::new(SpillConfig { dir: Some(md.path().to_path_buf()), reused, ..Default::default() });

    // Run 1: stop right after the first checkpoint (keeps checkpoint on disk).
    let ck1 = checkpointer(true, Some(300), AfterCommit::Stop(1));
    let opts1 = Options { checkpoint: Some(ck1.clone()), spill: spill(false), ..options() };
    let model1 = load(BAG, CFG);
    model1.ip.set_run_config(1, false);
    let Checked::Compiled(m1, _) = check_from(Arc::new(model1), &opts1, 16, None).unwrap() else {
        panic!("expected compiled run");
    };
    assert_eq!(ck1.count(), 1);
    let uid1 = m1.value_store().expect("store 1").uid();
    assert!(md.path().join("checkpoint/model-store").is_file(), "missing model-store");

    // Run 2 (same process!): recover into a fresh Store uid, take a second
    // checkpoint (exercising incremental archive linking), and stop.
    let rec1 = Recovery::open(md.path()).unwrap();
    let ck2 = checkpointer(true, Some(300), AfterCommit::Stop(1));
    let opts2 = Options { checkpoint: Some(ck2.clone()), spill: spill(true), ..options() };
    let model2 = load(BAG, CFG);
    model2.ip.set_run_config(1, false);
    let Checked::Compiled(m2, _) = check_from(Arc::new(model2), &opts2, 16, Some(&rec1)).unwrap() else {
        panic!("expected compiled recovery 1");
    };
    assert_eq!(ck2.count(), 1);
    let uid2 = m2.value_store().expect("store 2").uid();
    assert_ne!(uid2, uid1, "recovered run must allocate a fresh store uid");

    // Run 3 (same process!): recover again and finish to completion.
    let rec2 = Recovery::open(md.path()).unwrap();
    let ck3 = checkpointer(true, None, AfterCommit::Continue);
    let opts3 = Options { checkpoint: Some(ck3), spill: spill(true), ..options() };
    let model3 = load(BAG, CFG);
    model3.ip.set_run_config(1, false);
    let Checked::Compiled(m3, r3) = check_from(Arc::new(model3), &opts3, 16, Some(&rec2)).unwrap() else {
        panic!("expected compiled recovery 2");
    };
    assert!(matches!(r3.outcome, Outcome::Ok), "{:?}", r3.outcome);
    let uid3 = m3.value_store().expect("store 3").uid();
    assert_ne!(uid3, uid1);
    assert_ne!(uid3, uid2);
    assert_eq!((r3.stats.generated, r3.stats.distinct, r3.stats.depth), want);
    assert_eq!(m3.bailouts.get(), 0, "recovered action runs fell back to the interpreter");
}

#[test]
fn recovery_rejects_budget_overflow_and_corrupt_model_store() {
    store_on_environment();
    let md = TempDir::new("value-store-bad-recover");
    let ck = checkpointer(true, Some(300), AfterCommit::Stop(1));
    let opts = Options {
        checkpoint: Some(ck),
        spill: Spill::new(SpillConfig { dir: Some(md.path().to_path_buf()), reused: false, ..Default::default() }),
        ..options()
    };
    let model = load(BAG, CFG);
    model.ip.set_run_config(1, false);
    let Checked::Compiled(m1, _) = check_from(Arc::new(model), &opts, 16, None).unwrap() else {
        panic!("expected compiled run");
    };
    let store_bytes = m1.value_store().expect("store").stats().node_bytes as usize;
    assert!(store_bytes > 1024);

    // Tighter -maxmem than the checkpointed store is rejected cleanly.
    let rec = Recovery::open(md.path()).unwrap();
    let tight_opts = Options {
        maxmem: store_bytes / 2,
        spill: Spill::new(SpillConfig { dir: Some(md.path().to_path_buf()), reused: true, ..Default::default() }),
        ..options()
    };
    let model2 = load(BAG, CFG);
    model2.ip.set_run_config(1, false);
    let err = match check_from(Arc::new(model2), &tight_opts, 16, Some(&rec)) {
        Err(e) => e,
        Ok(_) => panic!("budget overflow during recovery must fail"),
    };
    assert!(err.contains("exceeds its budget"), "{err}");

    // Truncating model-store is rejected cleanly on Recovery::open.
    let store_path = md.path().join("checkpoint/model-store");
    let raw = std::fs::read(&store_path).unwrap();
    std::fs::write(&store_path, &raw[..raw.len() / 2]).unwrap();
    let open_err = Recovery::open(md.path()).unwrap_err();
    assert!(open_err.contains("corrupt checkpoint") || open_err.contains("truncated"), "{open_err}");
}

/// Wide nested sequences/functions/records (the `#474` / `tlx-010` class):
/// grows a nested sequence past 300 elements with `\o` and `SubSeq`, builds a
/// 5000-element function `[i \in 1..5000 |-> ...]`, and keeps a composite
/// record with an inline scalar sibling field alongside a wide sequence field.
/// Verifies bounded state word count, component-wise `Shape::Ref` promotion on
/// `Record`, exact interpreter agreement, zero `SIGSEGV`, and `SP_STORE_GC`
/// reclamation under `-maxmem`.
#[test]
fn wide_nested_seq_fcn_and_record_stay_bounded_and_gc_reclaimed() {
    const WIDE_SPEC: &str = r#"---- MODULE WideShapes ----
EXTENDS Naturals, Sequences
VARIABLES step, seq, bigf, rec
Init ==
  /\ step = 0
  /\ seq = << <<0>> >>
  /\ bigf = [i \in 1..5000 |-> i % 7]
  /\ rec = [cnt |-> 0, log |-> << <<0, 1, 2, 3, 4, 5, 6, 7>> >>]
Next ==
  /\ step < 320
  /\ step' = step + 1
  /\ seq' = IF step < 310 THEN seq \o << <<step, step + 1>> >> ELSE SubSeq(seq, 2, Len(seq))
  /\ bigf' = [bigf EXCEPT ![((step % 5000) + 1)] = step % 11]
  /\ rec' = [cnt |-> rec.cnt + 1, log |-> rec.log \o << <<step, step + 1, step + 2, step + 3, step + 4, step + 5, step + 6, step + 7>> >>]
Inv == Len(seq) <= 320 /\ rec.cnt = step /\ bigf[1] \in 0..10
====
"#;
    const WIDE_CFG: &str = "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";

    let want = interpreted_cfg(WIDE_SPEC, WIDE_CFG);
    let (m_full, got_full) = compiled_cfg(WIDE_SPEC, WIDE_CFG, &options()).unwrap();
    assert_eq!(got_full, want);
    assert!(
        m_full.layout.words <= tlx_layout::infer::MAX_STATE_WORDS,
        "state words {} exceeded MAX_STATE_WORDS ({})",
        m_full.layout.words,
        tlx_layout::infer::MAX_STATE_WORDS
    );
    // Component-wise promotion on `rec`: `cnt` stays inline (`Int`), only `log` becomes `Ref`.
    let rec_shape = &m_full.layout.vars[3];
    match rec_shape {
        tlx_layout::Shape::Record(fs) => {
            assert!(
                fs.iter().any(|(k, s)| k.as_str() == "cnt" && matches!(s, tlx_layout::Shape::Int { .. })),
                "expected inline Int field `cnt`, got {fs:?}"
            );
            assert!(
                fs.iter().any(|(k, s)| k.as_str() == "log" && matches!(s, tlx_layout::Shape::Ref(_))),
                "expected Shape::Ref field `log`, got {fs:?}"
            );
        }
        other => panic!("expected component-wise Record layout for `rec`, got {other:?}"),
    }
    let full_bytes = m_full.value_store().expect("wide spec uses value store").stats().node_bytes as usize;
    assert!(full_bytes > 512 * 1024, "expected substantial store allocation, got {full_bytes} B");

    // Re-run under a tight `-maxmem` forcing SP_STORE_GC reclamation.
    let tight_budget = (full_bytes / 4).max(256 * 1024);
    let (m_gc, got_gc) = compiled_cfg(WIDE_SPEC, WIDE_CFG, &Options { maxmem: tight_budget, ..options() }).unwrap();
    assert_eq!(got_gc, want);
    let st = m_gc.value_store().expect("wide gc store").stats();
    assert!(st.gc_cycles >= 1, "expected SP_STORE_GC reclamation cycles under tight budget");
    assert!(st.node_bytes <= tight_budget as u64, "live bytes {} exceeded budget {}", st.node_bytes, tight_budget);
}

/// Under a `-maxmem` budget where `Store` stays below `Store::soft_limit`
/// (`< budget / 2`) while non-store process memory pushes `b.used() > budget`,
/// `Shared::relieve` triggers `SP_STORE_GC` (`gc_cycles >= 1`) across both 1w
/// and multi-worker runs; a small store below the 4 MiB growth threshold under
/// the same `-maxmem` pressure avoids thrashing (`gc_cycles == 0`).
#[test]
fn pressure_driven_store_gc_reclaims_below_soft_limit_under_maxmem() {
    use std::sync::atomic::{AtomicBool, Ordering};
    use tlx_compile::enc::{EState, EncModel};
    use tlx_compile::settings::Settings;
    use tlx_layout::store::StoreRef;
    use tlx_layout::{Layout, Shape};
    use tlx_runtime::explore::{explore_observed, SearchObserver};

    // Phase 0 builds ~4.6 MiB of dead `bag` nodes across 720 steps (above the
    // 4 MiB pressure threshold, well below a 16 MiB budget's 8 MiB soft_limit);
    // Phase 1 resets `bag` to a tiny root and advances 80 levels so workers
    // serve the monitor-queued `SP_STORE_GC` safepoint reliably.
    const PRESSURE_SPEC: &str = r#"---- MODULE PressureGc ----
EXTENDS Naturals, Sequences, TLC
VARIABLES bag, phase, n
K(i) == [id |-> i, log |-> <<i, {0..0, {1}}>>]
Init == bag = (K(0) :> 0) /\ phase = 0 /\ n = 0
Next == \/ phase = 0 /\ n < 720 /\ bag' = bag @@ (K(n + 1) :> n) /\ phase' = 0 /\ n' = n + 1
        \/ phase = 0 /\ n = 720 /\ bag' = (K(0) :> 0) /\ phase' = 1 /\ n' = 0
        \/ phase = 1 /\ n < 80 /\ bag' = bag /\ phase' = 1 /\ n' = n + 1
====
"#;
    // Tiny-store control: only 40 small bags (~100 KiB << 4 MiB threshold) +
    // same Phase 1 window -> must NOT trigger SP_STORE_GC even across multiple
    // monitor ticks under pressure.
    const SMALL_STORE_SPEC: &str = r#"---- MODULE SmallStorePressure ----
EXTENDS Naturals, Sequences, TLC
VARIABLES bag, phase, n
K(i) == [id |-> i, log |-> <<i, {0..0, {1}}>>]
Init == bag = (K(0) :> 0) /\ phase = 0 /\ n = 0
Next == \/ phase = 0 /\ n < 40 /\ bag' = bag @@ (K(n + 1) :> n) /\ phase' = 0 /\ n' = n + 1
        \/ phase = 0 /\ n = 40 /\ bag' = (K(0) :> 0) /\ phase' = 1 /\ n' = 0
        \/ phase = 1 /\ n < 80 /\ bag' = bag /\ phase' = 1 /\ n' = n + 1
====
"#;

    /// Pauses once at `trigger_depth` (right after Phase 0 resets `bag`) so
    /// the 50 ms `budget_monitor` is guaranteed to tick multiple times on fast
    /// hosts (e.g. Apple Silicon) before the remaining Phase 1 levels run.
    struct WaitForMonitorTick {
        trigger_depth: u32,
        waited: AtomicBool,
    }
    impl SearchObserver<EState> for WaitForMonitorTick {
        fn on_new_state(&self, _s: &EState, _fp: u64, depth: u32, _parent: Option<u64>) {
            if depth >= self.trigger_depth && !self.waited.swap(true, Ordering::AcqRel) {
                std::thread::sleep(Duration::from_millis(180));
            }
        }
    }

    let budget = 16 << 20; // 16 MiB -> Store::soft_limit = 8 MiB; pressure threshold = 4 MiB.
    let (m_unlim, want) = compiled(PRESSURE_SPEC, &options()).unwrap();
    let full_held = m_unlim.value_store().expect("pressure store").held_bytes();
    assert!(
        full_held >= (4 << 20) && full_held < budget / 2,
        "test setup requires 4 MiB <= full_held ({full_held}) < soft_limit ({})",
        budget / 2
    );

    // Hold 32 MiB of uncompressible pseudo-random non-store memory so process
    // RSS exceeds `budget` (16 MiB) on both Linux and macOS (resisting VM compression).
    let non_store_pressure: Vec<u64> = (0..(32 << 20) / 8).map(|i| (i as u64).wrapping_mul(0x9E37_79B9_7F4A_7C15)).collect();
    std::hint::black_box(non_store_pressure.last());
    if let Some(rss) = tlx_runtime::mem::rss_bytes() {
        assert!(rss > budget, "expected non-store RSS ({rss}) > budget ({budget})");
    }

    let run_observed = |src: &str, workers: usize, trigger_depth: u32| -> (EncModel, (u64, u64, u32)) {
        store_on_environment();
        let base = load(src, CFG);
        base.ip.set_run_config(workers, false);
        let settings = Settings::from_env().unwrap();
        let store = StoreRef::new(budget);
        let layout = Arc::new(Layout::new(vec![Shape::Ref(store), Shape::Int { lo: 0, hi: 1 }, Shape::Int { lo: 0, hi: 720 }]));
        let enc = EncModel::new(Arc::new(base), layout, vec![], &settings);
        let opts = Options { workers, maxmem: budget, ..options() };
        let obs = WaitForMonitorTick { trigger_depth, waited: AtomicBool::new(false) };
        let r = explore_observed(&enc, &opts, &obs);
        assert!(matches!(r.outcome, Outcome::Ok), "workers={workers}: {:?}", r.outcome);
        assert!(obs.waited.load(Ordering::Acquire), "observer must reach trigger_depth={trigger_depth}");
        (enc, (r.stats.generated, r.stats.distinct, r.stats.depth))
    };

    for workers in [1, 4] {
        let (m, got) = run_observed(PRESSURE_SPEC, workers, 722);
        assert_eq!(got, want, "workers={workers}");
        assert_eq!(m.bailouts.get(), 0, "workers={workers}: expected zero interpreter bailouts");
        let store = m.value_store().expect("pressure store");
        let st = store.stats();
        assert!(
            st.gc_cycles >= 1,
            "workers={workers}: expected pressure-driven SP_STORE_GC when held ({full_held}) < soft_limit ({}) under 16 MiB -maxmem",
            budget / 2
        );
        assert!(
            store.held_bytes() < full_held / 2,
            "workers={workers}: expected dead Phase-0 bag nodes reclaimed: post-GC held={}, full={full_held}",
            store.held_bytes()
        );
    }

    // Small-store control: well under 4 MiB threshold across 3+ monitor ticks -> zero SP_STORE_GC thrashing.
    let (m_small, _) = run_observed(SMALL_STORE_SPEC, 1, 42);
    let small_store = m_small.value_store().expect("small store");
    assert!(small_store.held_bytes() < (4 << 20));
    assert_eq!(small_store.stats().gc_cycles, 0, "below-threshold store must not thrash SP_STORE_GC");

    drop(non_store_pressure);
}
