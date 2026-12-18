//! The state of a run of an `Interp` (as opposed to the program and its
//! analysis): what `TLCGet` reports about the run, the `TLCSet` registers,
//! the exit request, the side effects across restarts, and the statistics
//! of the last search, together with the `Interp` methods that read and
//! maintain them. (The generators of Randomization and the counts of
//! composed and rejected states, which the enumeration updates, are still
//! fields of `Interp`; the thread-local register and output captures those
//! methods use are declared in the parent module.)

use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};
use std::sync::{Arc, Mutex, OnceLock};
use std::thread::ThreadId;

use tlx_value::Value;

use crate::env::Env;
use crate::error::{EResult, EvalError};
use crate::eval::Ctx;

use super::effects::Registers;
use super::{
    effects, read_registers, write_registers, HoldMark, Interp, RunStats, SavedRegisters, SimConfig, SpecInfo, DRY, HELD, HOLDING,
    REGISTERS, SPLIT_PROBE, SPLIT_PROBE_ABORTED, SPLIT_PROBE_ACTIVE, SPLIT_PROBE_INACTIVE,
};

/// Snapshots the current thread's registers (and any worker copies it may
/// update), restoring them on drop unless [`Self::commit`] is called.
/// Does not touch `run.exit` so concurrent `without_effects` workers cannot
/// erase another worker's `TLCSet("exit", TRUE)` (`request_exit` suppresses
/// dry writes directly).
struct RegSnapshot<'a> {
    interp: &'a Interp,
    registers: Registers,
    worker_copies: Vec<(usize, Registers)>,
    committed: bool,
}

impl<'a> RegSnapshot<'a> {
    fn new(interp: &'a Interp) -> Self {
        let me = std::thread::current().id();
        let registers = interp.with_registers(|regs, _| regs.clone());
        let worker_copies = interp.copies_of_registers(me == interp.run.main_thread, me);
        Self { interp, registers, worker_copies, committed: false }
    }

    fn commit(&mut self) {
        self.committed = true;
    }
}

impl Drop for RegSnapshot<'_> {
    fn drop(&mut self) {
        if self.committed {
            return;
        }
        self.interp.with_registers(|regs, _| *regs = std::mem::take(&mut self.registers));
        let mut all = self.interp.run.worker_regs.lock().unwrap();
        for (w, regs) in self.worker_copies.drain(..) {
            if let Some(Some((_, r))) = all.get_mut(w) {
                *r = regs;
            }
        }
    }
}

/// Serial-only rollback guard for `run.exit` during startup `try_split_eval`
/// (before any search workers exist). Restores the prior flag unless committed.
struct ExitRollbackGuard<'a> {
    interp: &'a Interp,
    was_exit: bool,
    committed: bool,
}

impl<'a> ExitRollbackGuard<'a> {
    fn new(interp: &'a Interp) -> Self {
        Self { interp, was_exit: interp.run.exit.load(Ordering::Relaxed), committed: false }
    }

    fn commit(&mut self) {
        self.committed = true;
    }
}

impl Drop for ExitRollbackGuard<'_> {
    fn drop(&mut self) {
        if !self.committed {
            self.interp.run.exit.store(self.was_exit, Ordering::Relaxed);
        }
    }
}

/// RAII scope marking speculative action splitting (`try_split_eval`) so
/// irreversible external effects (`with_file_write`, `run_command`) refuse
/// execution cleanly and restore on exit or panic unwinding.
struct SplitProbeGuard(u8);

impl SplitProbeGuard {
    #[inline]
    fn enter() -> Self {
        let prev = SPLIT_PROBE.get();
        if prev == SPLIT_PROBE_INACTIVE {
            SPLIT_PROBE.set(SPLIT_PROBE_ACTIVE);
        }
        Self(prev)
    }
}

impl Drop for SplitProbeGuard {
    #[inline]
    fn drop(&mut self) {
        SPLIT_PROBE.set(self.0);
    }
}

/// Temporary observational evaluation, including the shared register copies
/// this thread may update. No register lock is held while evaluating.
pub(super) struct DryEval<'a> {
    _regs: RegSnapshot<'a>,
    was_dry: bool,
}

/// Marks evaluations on this thread as the observational reference of the
/// paranoid cross-check: the executable existential-guard optimizations are
/// disabled so the comparison is against plain element/subset enumeration
/// (both preserve multiplicity, so duplicate policy is unchanged).
struct ReferenceEval(bool);

impl ReferenceEval {
    fn new() -> Self {
        ReferenceEval(super::REFERENCE.replace(true))
    }
}

impl Drop for ReferenceEval {
    fn drop(&mut self) {
        super::REFERENCE.set(self.0);
    }
}

impl<'a> DryEval<'a> {
    pub(super) fn new(interp: &'a Interp) -> Self {
        Self { _regs: RegSnapshot::new(interp), was_dry: DRY.replace(true) }
    }
}

impl Drop for DryEval<'_> {
    fn drop(&mut self) {
        DRY.set(self.was_dry);
    }
}

/// Charge `cost` deterministic steps against the active evaluation-step budget
/// on this thread, or return `Ok(())` immediately when unbudgeted.
#[inline]
pub(crate) fn charge_eval_fuel(cost: u64) -> EResult<()> {
    tlx_value::fuel::charge(cost).map_err(|_| EvalError::fuel_exhausted())
}

/// Decrement the active deterministic evaluation-step fuel budget on this
/// thread, or return `Ok(())` immediately when unbudgeted.
#[inline]
pub(crate) fn tick_eval_fuel() -> EResult<()> {
    tlx_value::fuel::tick().map_err(|_| EvalError::fuel_exhausted())
}

/// Whether a deterministic evaluation-step budget is active on this thread.
#[inline]
pub(crate) fn eval_fuel_active() -> bool {
    tlx_value::fuel::is_active()
}

/// Whether the active deterministic evaluation-step budget on this thread has
/// been exhausted.
#[inline]
pub(crate) fn eval_fuel_exhausted() -> bool {
    tlx_value::fuel::is_exhausted()
}

/// Remaining steps in the active evaluation-step budget (`None` if unlimited).
#[inline]
pub(crate) fn eval_fuel_remaining() -> Option<u64> {
    tlx_value::fuel::remaining()
}

/// Whether this thread is currently inside `Interp::without_effects`.
#[inline]
pub(crate) fn is_dry_eval() -> bool {
    DRY.get()
}

/// Whether the active speculative action-splitting probe on this thread
/// aborted after encountering an irreversible external side effect.
#[inline]
pub(crate) fn split_probe_aborted() -> bool {
    SPLIT_PROBE.get() == SPLIT_PROBE_ABORTED
}

pub(super) struct RunState {
    /// `TLCSet("exit", TRUE)` was evaluated.
    pub(super) exit: AtomicBool,
    /// Print/PrintT evaluate to their TLC values but do not print (the
    /// compiled tier's pre-run; the search prints the same lines).
    pub(super) suppress_print: AtomicBool,
    /// Run configuration reported by `TLCGet("config")`.
    pub(super) workers: AtomicUsize,
    pub(super) check_deadlock: AtomicBool,
    /// The simulation (`-simulate` / `-generate`), if the run is one rather
    /// than a breadth-first search.
    pub(super) simulation: OnceLock<SimConfig>,
    /// Start of the simulation (`TLCGet("duration")` during it).
    pub(super) sim_start: OnceLock<std::time::Instant>,
    /// TLCGet/TLCSet registers as set from the main thread (ASSUME, Init);
    /// each worker thread starts from a copy (TLC: `setAllValues`).
    pub(super) main_registers: Mutex<Registers>,
    pub(super) main_thread: ThreadId,
    /// Per worker of the last search or simulation that used the registers
    /// (by `tlx_runtime::live::current_worker`), its thread and a copy of
    /// its registers: what the main thread reads once workers have run
    /// (TLC: `getValue(0, i)`, e.g. in POSTCONDITION), and what
    /// `TLCGet("all")` reports for every worker. Cleared when the workers
    /// of a run are replaced (`new_workers`).
    pub(super) worker_regs: Mutex<Vec<Option<(ThreadId, Registers)>>>,
    /// Side effects across the restarts of a compiled-tier run.
    pub(super) effects: effects::Effects,
    /// `TLCGet("stats")`: after model checking (for POSTCONDITION), or
    /// during a simulation.
    pub(super) final_stats: Mutex<Option<Value>>,
    /// `TLCGet("stats")` in a simulation (TLC's record differs).
    pub(super) final_sim_stats: Mutex<Option<Value>>,
    /// `TLCGet("spec")` and the records of `TLCGet("action")`.
    pub(super) spec_info: OnceLock<SpecInfo>,
}

impl RunState {
    pub(super) fn new() -> RunState {
        RunState {
            exit: AtomicBool::new(false),
            suppress_print: AtomicBool::new(false),
            workers: AtomicUsize::new(1),
            check_deadlock: AtomicBool::new(true),
            simulation: OnceLock::new(),
            sim_start: OnceLock::new(),
            main_registers: Mutex::new(Registers::default()),
            main_thread: std::thread::current().id(),
            worker_regs: Mutex::new(Vec::new()),
            effects: Default::default(),
            final_stats: Mutex::new(None),
            final_sim_stats: Mutex::new(None),
            spec_info: OnceLock::new(),
        }
    }
}

impl Interp {
    // --- run configuration and TLCGet/TLCSet state ---

    /// The interpreter's unique id (key of per-thread caches).
    pub fn uid(&self) -> u64 {
        self.uid
    }

    /// Record the run configuration (for `TLCGet("config")`).
    pub fn set_run_config(&self, workers: usize, check_deadlock: bool) {
        self.run.workers.store(workers, Ordering::Relaxed);
        self.run.check_deadlock.store(check_deadlock, Ordering::Relaxed);
    }

    /// Record the statistics of the finished run (`TLCGet("stats")`).
    pub fn set_final_stats(&self, s: RunStats) {
        *self.run.final_stats.lock().unwrap() = Some(Self::stats_record(&s));
        *self.run.final_sim_stats.lock().unwrap() = s.traces.is_some().then(|| Self::sim_stats_record(&s));
    }

    pub(crate) fn final_sim_stats(&self) -> Option<Value> {
        self.run.final_sim_stats.lock().unwrap().clone()
    }

    /// The `TLCGet("stats")` record of `s`.
    pub(crate) fn stats_record(s: &RunStats) -> Value {
        let mut fs = vec![
            ("distinct", s.distinct),
            ("generated", s.generated),
            ("queue", s.queue),
            ("diameter", s.diameter),
            ("duration", s.duration_secs),
            ("worker", 0),
            ("initial", s.initial),
        ];
        if let Some(t) = s.traces {
            fs.push(("traces", t));
        }
        Value::record(fs.iter().map(|(n, v)| (tlx_value::Sym::new(n), Value::Int(*v as i64))).collect())
    }

    /// `TLCGet("stats")` in a simulation, as TLC's `Simulator.getStatistics`
    /// (with `-Dtlc2.tool.Simulator.extendedStatistics` off: no distinct
    /// states, values or retries). TLC's `behavior` record counts the
    /// actions of the current behavior; here, as after the simulation and
    /// in the initial states, it is empty.
    pub(crate) fn sim_stats_record(s: &RunStats) -> Value {
        let int = |v: i64| Value::Int(v);
        let traces = s.traces.unwrap_or(0) as i64;
        let empty = Value::record(Vec::new());
        let sym = tlx_value::Sym::new;
        Value::record(vec![
            (sym("traces"), int(traces)),
            (sym("duration"), int(s.duration_secs as i64)),
            (sym("generated"), int(s.generated as i64)),
            (sym("behavior"), Value::record(vec![(sym("id"), int(traces)), (sym("actions"), empty.clone())])),
            (sym("worker"), int(0)),
            (sym("distinct"), int(-1)),
            (sym("distinctvalues"), int(-1)),
            (sym("retries"), int(-1)),
            (sym("actions"), empty),
            (sym("levelmean"), int(s.level_mean as i64)),
            (sym("levelvariance"), int(s.level_variance)),
        ])
    }

    pub(crate) fn final_stats(&self) -> Option<Value> {
        self.run.final_stats.lock().unwrap().clone()
    }

    /// Record what `TLCGet("spec")` and `TLCGet("action")` report.
    pub(crate) fn set_spec_info(&self, info: SpecInfo) {
        let _ = self.run.spec_info.set(info);
    }

    /// Whether the spec applies `TLCExt!Trace` (the search then keeps the
    /// paths to the states, `tlx_runtime::Model::uses_trace`).
    pub fn uses_trace(&self) -> bool {
        self.uses_trace
    }

    pub(crate) fn spec_info(&self) -> Option<&SpecInfo> {
        self.run.spec_info.get()
    }

    /// Record that the run is a simulation (`TLCGet("config")`).
    pub fn set_simulation(&self, config: SimConfig) {
        let _ = self.run.simulation.set(config);
        self.run.sim_start.get_or_init(std::time::Instant::now);
        self.set_final_stats(RunStats { traces: Some(0), ..Default::default() });
    }

    /// Seconds since the simulation started.
    pub(crate) fn sim_duration(&self) -> Option<u64> {
        self.run.sim_start.get().map(|t| t.elapsed().as_secs())
    }

    pub(crate) fn is_simulation(&self) -> bool {
        self.run.simulation.get().is_some()
    }

    pub(crate) fn sim_config(&self) -> Option<&SimConfig> {
        self.run.simulation.get()
    }

    pub(crate) fn run_config(&self) -> (usize, bool) {
        (self.run.workers.load(Ordering::Relaxed), self.run.check_deadlock.load(Ordering::Relaxed))
    }

    pub fn exit_requested(&self) -> bool {
        self.run.exit.load(Ordering::Relaxed)
    }

    /// Whether Print/PrintT output is suppressed (see `set_suppress_print`).
    pub fn print_suppressed(&self) -> bool {
        self.run.suppress_print.load(Ordering::Relaxed)
    }

    /// Set whether Print/PrintT evaluate without printing their output:
    /// the compiled tier's shape pre-run evaluates the spec, but TLC prints
    /// those lines only in the search.
    pub fn set_suppress_print(&self, on: bool) {
        self.run.suppress_print.store(on, Ordering::Relaxed);
    }

    pub(crate) fn request_exit(&self) {
        if DRY.get() {
            return;
        }
        self.run.exit.store(true, Ordering::Relaxed);
    }

    /// Undo an exit requested by `TLCSet("exit", TRUE)`: a search that
    /// starts again requests it again where TLC does.
    pub fn undo_exit(&self) {
        self.run.exit.store(false, Ordering::Relaxed);
    }

    /// Run `f` on the registers of the current thread: the shared main-thread
    /// registers, or this worker's copy of them (made on first use); also
    /// the index of this thread among the workers of the search, if it is
    /// one.
    pub(super) fn with_registers<R>(&self, f: impl FnOnce(&mut Registers, Option<usize>) -> R) -> R {
        if std::thread::current().id() == self.run.main_thread {
            return f(&mut self.run.main_registers.lock().unwrap(), None);
        }
        let key = self.uid;
        REGISTERS.with(|r| {
            let mut r = r.borrow_mut();
            let (regs, worker) = r.entry(key).or_insert_with(|| {
                let worker = tlx_runtime::live::current_worker();
                // (A worker of a resumed search continues with its
                // registers of the interrupted one.)
                let resumed = worker.and_then(|w| self.run.effects.take_resume_registers(w));
                let regs = resumed.unwrap_or_else(|| self.run.main_registers.lock().unwrap().clone());
                // A worker of a new search (or simulation) replaces the one
                // of an earlier search, e.g. a compiled tier's pre-run.
                if let Some(w) = worker {
                    let mut all = self.run.worker_regs.lock().unwrap();
                    if all.len() <= w {
                        all.resize_with(w + 1, || None);
                    }
                    all[w] = Some((std::thread::current().id(), regs.clone()));
                }
                (regs, worker)
            });
            f(regs, *worker)
        })
    }

    /// The workers of the run are replaced (e.g. a restarted or resumed
    /// search): the next workers to use the registers start from the main
    /// thread's registers.
    pub fn new_workers(&self) {
        self.run.worker_regs.lock().unwrap().clear();
    }

    /// The registers of every worker of the last search (TLC's
    /// `getAllValues`/`getAllNamedRegisterValues`), for `TLCGet("all")`
    /// (`named` false: the integer registers) and `TLCGet("all:named")`:
    /// per key of worker 0's registers (as TLC), the value of each worker
    /// (a worker that did not use the registers has the main thread's).
    pub(crate) fn all_registers(&self, named: bool) -> Vec<(i64, Vec<Option<Value>>)> {
        let workers = self.run.workers.load(Ordering::Relaxed).max(1);
        let all = self.run.worker_regs.lock().unwrap();
        let main = self.run.main_registers.lock().unwrap();
        let regs = |w: usize| all.get(w).and_then(Option::as_ref).map_or(&*main, |(_, r)| r);
        let mut keys: Vec<i64> = regs(0).keys().copied().filter(|&k| (k < 0) == named).collect();
        keys.sort_unstable();
        keys.into_iter().map(|k| (k, (0..workers).map(|w| regs(w).get(&k).cloned()).collect())).collect()
    }

    /// Print `line` (Print/PrintT output), unless it is owed by a restarted
    /// run (see `effects`) or evaluated without effects.
    pub(crate) fn print_line(&self, line: &str) {
        // (Held back also without effects: TLX_PARANOID compares the lines
        // of a compiled run with the interpreter's.)
        if HOLDING.get() {
            HELD.with(|h| h.borrow_mut().push(line.to_string()));
            return;
        }
        if DRY.get() {
            return;
        }
        self.run.effects.print(line, tlx_runtime::live::current_worker());
    }

    /// Run `f` with the Print/PrintT output of this thread held back
    /// instead of printed; returns `f`'s result and the lines. A compiled
    /// run that may fail (and then be redone by the interpreter) prints
    /// only once it succeeds (`release_output`), so a line is not printed
    /// twice. Unwinding discards this scope's lines and restores the enclosing capture.
    pub fn hold_output<R>(f: impl FnOnce() -> R) -> (R, Vec<String>) {
        let mark = Interp::hold_begin();
        let r = f();
        (r, Interp::hold_end(mark))
    }

    /// `hold_output` in two steps: hold this thread's output back from now
    /// on (until `hold_end` with the mark returned). Dropping the mark instead
    /// discards this scope's lines and restores the enclosing capture.
    #[inline]
    pub fn hold_begin() -> HoldMark {
        HoldMark { was: HOLDING.replace(true), start: HELD.with(|h| h.borrow().len()) }
    }

    /// The lines held back since `hold_begin` returned `mark`.
    #[inline]
    pub fn hold_end(mark: HoldMark) -> Vec<String> {
        HELD.with(|h| {
            let mut h = h.borrow_mut();
            if h.len() == mark.start {
                Vec::new()
            } else {
                h.split_off(mark.start)
            }
        })
    }

    /// Print the lines `hold_output` held back (as Print/PrintT would have).
    pub fn release_output(&self, lines: Vec<String>) {
        for l in lines {
            self.print_line(&l);
        }
    }

    /// Write already-serialized bytes under the effect journal. Preparing
    /// a native value can evaluate nested effects and must precede this call.
    pub(crate) fn with_file_write(&self, path: &str, kind: effects::FileWrite, bytes: &[u8], op: &str) -> crate::error::EResult<()> {
        if DRY.get() {
            return Ok(());
        }
        if SPLIT_PROBE.get() != SPLIT_PROBE_INACTIVE {
            SPLIT_PROBE.set(SPLIT_PROBE_ABORTED);
            return Err(EvalError::split_side_effect_aborted());
        }
        self.run.effects.file_write(path, tlx_runtime::live::current_worker(), kind, || {
            let file = std::path::Path::new(path);
            let result = match kind {
                effects::FileWrite::Append => tlx_runtime::io::append_to(file, bytes),
                effects::FileWrite::Overwrite => tlx_runtime::io::write_creating_parents(file, bytes),
            };
            result.map_err(|e| EvalError::new(format!("{op}: cannot write {path}: {e}")))
        })
    }

    /// Intermediate states of outer action compositions count as generated.
    /// Paranoid re-evaluation is observational and must not count them twice.
    pub fn count_composed_states(&self, count: u64) {
        if count != 0 && !DRY.get() {
            self.composed_states.fetch_add(count, std::sync::atomic::Ordering::Relaxed);
        }
    }

    /// Run `f` (evaluations on this thread) without lasting side effects:
    /// Print/PrintT print nothing, managed file writers write nothing, and the
    /// registers of this thread are restored afterwards (TLX_PARANOID's
    /// interpreter evaluations, which repeat the compiled ones). IOExec
    /// still runs (neither recorded nor owed). Restoration also runs during unwinding.
    pub fn without_effects<R>(&self, f: impl FnOnce() -> R) -> R {
        let _reference = ReferenceEval::new();
        let _scope = DryEval::new(self);
        f()
    }

    /// Deterministic step budget for a single speculative action-splitting
    /// probe (`collect_split_bindings`, `split_bounds`, `expand_for_split`).
    pub const SPLIT_EVAL_FUEL: u64 = 200_000;
    /// Aggregate step budget across an action-splitting or liveness-leaf pass.
    pub const SPLIT_PASS_FUEL: u64 = 1_000_000;
    /// Deterministic step budget for a single speculative constant-folding or
    /// static-analysis probe (`const_value_at`, `static_hints`, `autosym`,
    /// `const_oracle`, `closure::expr`).
    pub const CONST_FOLD_EVAL_FUEL: u64 = 200_000;
    /// Aggregate step budget across a speculative static-analysis pass.
    pub const PROBE_PASS_FUEL: u64 = 1_000_000;

    /// Run `f` under a deterministic evaluation-step budget on this thread.
    /// Nested scopes cap to the remaining outer budget and charge spent steps
    /// back to the outer scope on exit or panic unwinding.
    pub fn with_eval_fuel<R>(&self, fuel: u64, f: impl FnOnce() -> R) -> R {
        tlx_value::fuel::with_fuel(fuel, f)
    }

    /// Evaluate `e` under a deterministic evaluation-step budget (`fuel`).
    pub fn eval_bounded(self: &Arc<Self>, e: &tlx_sema::hir::Expr, env: &Env, cx: &Ctx, fuel: u64) -> EResult<Value> {
        self.with_eval_fuel(fuel, || self.eval(e, env, cx))
    }

    /// Speculatively evaluate `e` in a constant context (`Ctx::NONE`) without
    /// lasting side effects (`without_effects`), refusing irreversible external
    /// commands/file writes, and under a deterministic evaluation-step budget
    /// (`fuel`).
    pub fn eval_pure_bounded(self: &Arc<Self>, e: &tlx_sema::hir::Expr, env: &Env, fuel: u64) -> EResult<Value> {
        let _probe = SplitProbeGuard::enter();
        self.without_effects(|| self.with_eval_fuel(fuel, || self.eval(e, env, &Ctx::NONE)))
    }

    /// Run an action-splitting probe under deterministic step fuel (`fuel`),
    /// refusing irreversible external I/O (file writes, external commands —
    /// even when already inside `without_effects`, e.g. `liveness::leaves`) and
    /// rolling back `Print`/`PrintT` output, `TLCSet` register mutations, and
    /// `TLCSet("exit", TRUE)` if the probe returns `None` or unwinds.
    pub(crate) fn try_split_eval<R>(&self, fuel: u64, f: impl FnOnce() -> Option<R>) -> Option<R> {
        if !self.program_has_effects {
            return self.with_eval_fuel(fuel, f);
        }
        let _probe = SplitProbeGuard::enter();
        if DRY.get() {
            return self.with_eval_fuel(fuel, f);
        }
        let mut regs = RegSnapshot::new(self);
        let mut exit_guard = ExitRollbackGuard::new(self);
        let (res, lines) = Interp::hold_output(|| self.with_eval_fuel(fuel, f));
        if res.is_some() {
            regs.commit();
            exit_guard.commit();
            self.release_output(lines);
        }
        res
    }

    // --- side effects across the restarts of a compiled-tier run ---

    /// Whether `effects_memo_undo` would do anything (otherwise its undo
    /// record need not be made).
    pub(crate) fn effects_memo_undo_wanted(&self) -> bool {
        DRY.get() || self.run.effects.recording()
    }

    pub(crate) fn effects_memo_undo(&self, undo: Arc<dyn Fn() + Send + Sync>) {
        if DRY.get() {
            undo();
            return;
        }
        self.run.effects.memo_undo(tlx_runtime::live::current_worker(), undo);
    }

    /// Record side effects (a restart of the run is possible) or not.
    pub fn effects_active(&self, on: bool) {
        self.run.effects.set_active(on);
    }

    /// The current thread, a worker of a search, starts expanding a level
    /// (a resumed search starts again from there).
    pub fn effects_mark(&self) {
        if let Some(w) = tlx_runtime::live::current_worker() {
            self.run.effects.mark(w, self.with_registers(|regs, _| regs.clone()));
        }
    }

    /// The current thread, a worker of a search, ends.
    pub fn effects_worker_end(&self) {
        if let Some(w) = tlx_runtime::live::current_worker() {
            self.run.effects.worker_end(w, self.with_registers(|regs, _| regs.clone()));
        }
    }

    /// The search resumes at the start of the level it was expanding:
    /// undo the effects of the workers that took part in that level
    /// (`rolled_back[w]`); the workers continue with their registers. An
    /// exit requested in that level is undone too (the level requests it
    /// again).
    pub fn effects_rollback_level(&self, rolled_back: &[bool]) -> Result<(), String> {
        self.run.effects.rollback_level(rolled_back).map_err(|e| e.to_string())?;
        self.run.exit.store(false, Ordering::Relaxed);
        Ok(())
    }

    /// The run starts over: undo its effects (its output is not repeated,
    /// its files are restored, an exit it requested is undone; the caller
    /// restores the registers).
    pub fn effects_rollback_run(&self) -> Result<(), String> {
        self.run.effects.rollback_run().map_err(|e| e.to_string())?;
        self.run.exit.store(false, Ordering::Relaxed);
        Ok(())
    }

    /// The run is over (no restart follows).
    pub fn effects_finish(&self) {
        self.run.effects.finish();
    }

    /// The compiled tier's pre-run is over: its effects are undone (as
    /// `effects_rollback_run`), the results of the programs it ran (IOExec)
    /// are kept for the search, which gets them instead of running the
    /// programs again. An exit it requested (`TLCSet("exit", TRUE)`) is
    /// undone: the search requests it where TLC does.
    pub fn effects_finish_prerun(&self) -> Result<(), String> {
        self.run.effects.finish_prerun().map_err(|e| e.to_string())?;
        self.run.exit.store(false, Ordering::Relaxed);
        Ok(())
    }

    /// Run the already prepared invocation once per uninterrupted evaluation,
    /// replaying its results across compiled-tier restarts (see `effects`).
    pub(crate) fn run_command(&self, command: crate::natives::PreparedCommand) -> crate::error::EResult<Value> {
        if SPLIT_PROBE.get() != SPLIT_PROBE_INACTIVE {
            SPLIT_PROBE.set(SPLIT_PROBE_ABORTED);
            return Err(EvalError::split_side_effect_aborted());
        }
        if DRY.get() {
            return command.run();
        }
        self.run.effects.run_command(&command, tlx_runtime::live::current_worker(), || command.run())
    }

    /// The main thread's registers (e.g. before a compiled tier's pre-run,
    /// whose evaluations may set registers).
    pub fn save_registers(&self) -> SavedRegisters {
        SavedRegisters(self.run.main_registers.lock().unwrap().clone())
    }

    /// Restore the main thread's registers saved by `save_registers`.
    pub fn restore_registers(&self, saved: &SavedRegisters) {
        *self.run.main_registers.lock().unwrap() = saved.0.clone();
    }

    /// Checkpoints: the registers of the current thread (a worker of the
    /// search), serialized (`write_registers`).
    pub fn registers_snapshot(&self) -> Result<Vec<u8>, String> {
        write_registers(&self.with_registers(|regs, _| regs.clone()))
    }

    /// Checkpoints: the main thread's registers (those a worker starts
    /// from), serialized.
    pub fn main_registers_snapshot(&self) -> Result<Vec<u8>, String> {
        write_registers(&self.run.main_registers.lock().unwrap())
    }

    /// Recovering from a checkpoint: the main thread's registers are
    /// `main` (`main_registers_snapshot`; empty: unchanged), worker `i` of
    /// the search starts from the registers `snaps[i]`
    /// (`registers_snapshot` of worker `i` of the checkpointed search;
    /// the others start from the main thread's).
    pub fn resume_registers(&self, main: &[u8], snaps: &[Vec<u8>]) -> Result<(), String> {
        if !main.is_empty() {
            *self.run.main_registers.lock().unwrap() = read_registers(main)?;
        }
        let resume = snaps.iter().map(|s| (!s.is_empty()).then(|| read_registers(s)).transpose()).collect::<Result<Vec<_>, String>>()?;
        self.run.effects.set_resume(resume);
        Ok(())
    }

    /// The shared copies of the registers of the workers that thread `me`
    /// may change: all if it is the main thread, else its own.
    pub(super) fn copies_of_registers(&self, main: bool, me: std::thread::ThreadId) -> Vec<(usize, Registers)> {
        let all = self.run.worker_regs.lock().unwrap();
        all.iter().enumerate().filter_map(|(w, e)| e.as_ref().filter(|(t, _)| main || *t == me).map(|(_, r)| (w, r.clone()))).collect()
    }

    pub(crate) fn get_register(&self, i: i64) -> Option<Value> {
        if std::thread::current().id() == self.run.main_thread {
            if let Some(Some((_, regs))) = self.run.worker_regs.lock().unwrap().first() {
                return regs.get(&i).cloned();
            }
        }
        self.with_registers(|regs, _| regs.get(&i).cloned())
    }

    pub(crate) fn set_register(&self, i: i64, v: Value) {
        let main = std::thread::current().id() == self.run.main_thread;
        if main {
            // (The main thread sets the registers of all workers.)
            for (_, regs) in self.run.worker_regs.lock().unwrap().iter_mut().flatten() {
                regs.insert(i, v.clone());
            }
        }
        self.with_registers(|regs, worker| {
            if let Some(w) = worker {
                let mut all = self.run.worker_regs.lock().unwrap();
                if let Some(Some((t, copy))) = all.get_mut(w) {
                    if *t == std::thread::current().id() {
                        copy.insert(i, v.clone());
                    }
                }
            }
            regs.insert(i, v);
        })
    }
}

/// Whether this thread is running the observational reference pass (see
/// `Interp::without_effects`): executable guard optimizations are skipped.
pub(crate) fn reference_eval() -> bool {
    super::REFERENCE.get()
}

#[cfg(test)]
mod run_state_tests {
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
}
