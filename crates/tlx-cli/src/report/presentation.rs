//! TLC-style outcome, trace and statistics presentation, in reporting order.

use super::diagnostic::{error_report, eval_error_exit, fp_set_full};
use super::*;

pub(super) type SavedTrace = [(Arc<[tlx_value::Value]>, Option<u32>)];
pub(super) type SavedContinued = [Vec<(Arc<[tlx_value::Value]>, Option<u32>)>];

/// Render every continued violation (`-continue`) in discovery order.
pub(super) fn print_continued<T: Tier>(r: &Report<T::State>, saved_continued: Option<&SavedContinued>, view: &live::TraceView<T::State>) {
    for (idx, cv) in r.continued.iter().enumerate() {
        let saved = saved_continued.and_then(|all| all.get(idx)).map(Vec::as_slice);
        match &cv.outcome {
            Outcome::InvariantViolated(name) if cv.in_init => {
                if let Some(note) = &cv.trace_note {
                    out::info(code::GENERAL, note);
                }
                let state = match saved {
                    Some(s) => s.first().map(|(v, _)| view.show_values(0, v, None, None, None)).unwrap_or_default(),
                    None => cv.trace.first().map(|t| view.show(0, &t.state, None, None, None)).unwrap_or_default(),
                };
                out::error(code::TLC_INVARIANT_VIOLATED_INITIAL, &format!("Invariant {name} is violated by the initial state:\n{state}\n"));
            }
            Outcome::InvariantViolated(name) => {
                out::error(code::TLC_INVARIANT_VIOLATED_BEHAVIOR, &format!("Invariant {name} is violated."));
                print_trace::<T>(&cv.trace, saved, cv.trace_note.as_deref(), None, view);
            }
            Outcome::ActionPropertyViolated(name) => {
                out::error(code::TLC_ACTION_PROPERTY_VIOLATED_BEHAVIOR, &format!("Action property {name} is violated."));
                print_trace::<T>(&cv.trace, saved, cv.trace_note.as_deref(), None, view);
            }
            Outcome::Deadlock => {
                out::error(code::TLC_DEADLOCK_REACHED, "Deadlock reached.");
                print_trace::<T>(&cv.trace, saved, cv.trace_note.as_deref(), None, view);
            }
            Outcome::TemporalViolated { properties, counterexample, .. } => {
                out::error(code::TLC_TEMPORAL_PROPERTY_VIOLATED, &live::violation_message(properties));
                print!("{counterexample}");
            }
            _ => {}
        }
    }
}

/// Exit code for a continued violation when the search otherwise completed
/// with `Outcome::Ok`.
fn continued_exit(o: &Outcome, sim: bool) -> u8 {
    match o {
        Outcome::InvariantViolated(_) => EXIT_INVARIANT,
        Outcome::ActionPropertyViolated(_) => EXIT_LIVENESS,
        Outcome::Deadlock => EXIT_DEADLOCK,
        Outcome::TemporalViolated { .. } => {
            if sim {
                EXIT_LIVENESS
            } else {
                EXIT_INVARIANT
            }
        }
        _ => EXIT_GENERAL_ERROR,
    }
}

/// Print the result TLC-style and return TLC's exit code.
/// `view` shows the states and labels the steps of a trace.
pub(super) fn report<T: Tier>(
    r: Report<T::State>,
    saved: Option<&SavedTraces>,
    live: Option<(live::Liveness, Duration)>,
    post: Option<(u32, String)>,
    view: &live::TraceView<T::State>,
    run: &Run,
    dump: &dyn Fn(),
) -> ExitCode {
    let saved_trace = saved.and_then(SavedTraces::trace);
    let saved_continued = saved.and_then(SavedTraces::continued);
    print_continued::<T>(&r, saved_continued, view);
    let (code, complete_graph, post_failed) = outcome::<T>(&r, saved_trace, &live, &post, view, run);
    let incomplete = trace::<T>(&r, saved_trace, view);
    // (TLC's -dumpTrace postconditions, before the statistics.)
    dump();
    // (A simulation reports the POSTCONDITION after the statistics.)
    if let (Outcome::Deadlock, Some((c, msg)), None) = (&r.outcome, &post, &run.sim) {
        out::error(*c, msg);
    }
    statistics(&r, &post, run, incomplete, code, complete_graph, post_failed)
}

/// Report the outcome before any behavior or final statistics.
/// Keep every outcome explicit: names, messages and exit codes belong together.
fn outcome<T: Tier>(
    r: &Report<T::State>,
    saved_trace: Option<&SavedTrace>,
    live: &Option<(live::Liveness, Duration)>,
    post: &Option<(u32, String)>,
    view: &live::TraceView<T::State>,
    run: &Run,
) -> (u8, bool, bool) {
    let liveness_done = |d: Duration| {
        out::info(
            code::TLC_CHECKING_TEMPORAL_PROPS_END,
            &format!("Finished checking temporal properties in {} at {}", out::duration(d), out::now()),
        );
    };
    let temporal_violation = |properties: &[String], counterexample: &str| {
        out::error(code::TLC_TEMPORAL_PROPERTY_VIOLATED, &live::violation_message(properties));
        print!("{counterexample}");
    };
    let mut success = false;
    let mut post_failed = false;
    let code = match &r.outcome {
        Outcome::Ok => {
            match &live {
                Some((live::Liveness::Violated(name, trace, _), d)) => {
                    temporal_violation(name, trace);
                    liveness_done(*d);
                    EXIT_LIVENESS
                }
                Some((live::Liveness::Error(e), d)) => {
                    out::error(out::error_code(&e.message), &e.message);
                    liveness_done(*d);
                    eval_error_exit(e)
                }
                // A resource limit of the run, as a full fingerprint set.
                Some((live::Liveness::OutOfMemory(msg), _)) => {
                    out::error(code::GENERAL, msg);
                    EXIT_GENERAL_ERROR
                }
                _ => {
                    if let Some((_, d)) = &live {
                        liveness_done(*d);
                    }
                    match &post {
                        Some((c, msg)) => {
                            out::error(*c, msg);
                            post_failed = true;
                            EXIT_ASSUMPTION
                        }
                        None if run.sim.is_some() => r.continued.first().map_or(0, |cv| continued_exit(&cv.outcome, true)),
                        None => {
                            success = true;
                            if let Some(first) = r.continued.first() {
                                continued_exit(&first.outcome, false)
                            } else {
                                // TLC's optimistic estimate of a fingerprint collision.
                                let (n, g) = (r.stats.distinct as f64, r.stats.generated as f64);
                                let p = n * (g - n).max(0.0) / 2f64.powi(64);
                                out::info(
                                    code::TLC_SUCCESS,
                                    &format!(
                                        "Model checking completed. No error has been found.\n  Estimates of the probability that TLC did not check all reachable states\n  because two distinct states had the same fingerprint:\n  calculated (optimistic):  val = {}",
                                        out::probability(p)
                                    ),
                                );
                                0
                            }
                        }
                    }
                }
            }
        }
        Outcome::InvariantViolated(name) if r.in_init => {
            let state = match saved_trace {
                Some(saved) => saved.first().map(|(v, _)| view.show_values(0, v, None, None, None)).unwrap_or_default(),
                None => r.trace.first().map(|t| view.show(0, &t.state, None, None, None)).unwrap_or_default(),
            };
            out::error(code::TLC_INVARIANT_VIOLATED_INITIAL, &format!("Invariant {name} is violated by the initial state:\n{state}\n"));
            EXIT_INVARIANT
        }
        Outcome::InvariantViolated(name) => {
            out::error(code::TLC_INVARIANT_VIOLATED_BEHAVIOR, &format!("Invariant {name} is violated."));
            EXIT_INVARIANT
        }
        Outcome::TemporalViolated { properties, counterexample, .. } => {
            temporal_violation(properties, counterexample);
            // A violation found during the search (a finite prefix that
            // reaches an accepting sink of the tableau): TLC reports it with
            // the error state of a safety violation
            // (LiveCheck.printErrorTrace: setErrState(..,
            // TLC_INVARIANT_VIOLATED_BEHAVIOR)), so it exits with
            // VIOLATION_SAFETY; a simulation's with VIOLATION_LIVENESS.
            if run.sim.is_some() {
                EXIT_LIVENESS
            } else {
                EXIT_INVARIANT
            }
        }
        Outcome::InitPropertyViolated(label) => {
            // TLC shows just the state (no behavior).
            let state = match saved_trace {
                Some(saved) => saved.first().map(|(v, _)| view.show_values(0, v, None, None, None)).unwrap_or_default(),
                None => r.trace.first().map(|t| view.show(0, &t.state, None, None, None)).unwrap_or_default(),
            };
            out::error(code::TLC_PROPERTY_VIOLATED_INITIAL, &format!("Property {label} is violated by the initial state:\n{state}\n"));
            EXIT_LIVENESS
        }
        Outcome::ActionPropertyViolated(name) => {
            out::error(code::TLC_ACTION_PROPERTY_VIOLATED_BEHAVIOR, &format!("Action property {name} is violated."));
            EXIT_LIVENESS
        }
        Outcome::Deadlock => {
            out::error(code::TLC_DEADLOCK_REACHED, "Deadlock reached.");
            EXIT_DEADLOCK
        }
        // A full fingerprint set is a resource limit, not a violation of the
        // specification: no behavior (it can have tens of thousands of
        // states), a system-error exit status.
        Outcome::FpSetFull { entries } => {
            out::error(code::GENERAL, &fp_set_full(run.fp_mem, r.stats.distinct, *entries));
            EXIT_GENERAL_ERROR
        }
        // The disk layer failed (writing, a full disk, -maxdisk): a
        // resource failure too.
        Outcome::Io(msg) => {
            out::error(code::GENERAL, &format!("The search stopped: {msg}"));
            EXIT_GENERAL_ERROR
        }
        Outcome::NoInitInConstraint => {
            out::error(
                code::TLC_NO_STATES_SATISFYING_INIT_AND_CONSTRAINT,
                "There is no state satisfying the initial state predicate and the state-constraint(s).",
            );
            EXIT_GENERAL_ERROR
        }
        Outcome::Error(e) => {
            let (c, text, exit) = error_report(e, r.in_init, run);
            out::error(c, &text);
            exit
        }
    };
    (code, success, post_failed)
}

/// Print a behavior, preserving any note that limits its completeness.
/// Return an incomplete successor for the statistics suppression rules.
fn trace<'a, T: Tier>(
    r: &'a Report<T::State>,
    saved_trace: Option<&SavedTrace>,
    view: &live::TraceView<T::State>,
) -> Option<(Option<u32>, &'a String)> {
    let incomplete = match &r.outcome {
        Outcome::Error(ModelError { context: ErrorContext::IncompleteState { action, state, .. }, .. }) => Some((*action, state)),
        _ => None,
    };
    // (No behavior for a failure on an initial state: TLC shows the state.)
    let state_only = r.in_init && matches!(r.outcome, Outcome::InvariantViolated(_) | Outcome::Error(_))
        || matches!(r.outcome, Outcome::InitPropertyViolated(_));
    if state_only {
        if let Some(note) = &r.trace_note {
            out::info(code::GENERAL, note);
        }
    } else {
        print_trace::<T>(&r.trace, saved_trace, r.trace_note.as_deref(), incomplete, view);
    }
    incomplete
}

/// Render a single counterexample behavior (with optional trace note and
/// incomplete successor) via `view`.
fn print_trace<T: Tier>(
    steps: &[tlx_runtime::TraceStep<T::State>],
    saved_trace: Option<&SavedTrace>,
    trace_note: Option<&str>,
    incomplete: Option<(Option<u32>, &String)>,
    view: &live::TraceView<T::State>,
) {
    if let Some(note) = trace_note {
        out::info(code::GENERAL, note);
    }
    let trace_len = saved_trace.map_or(steps.len(), |s| s.len());
    if trace_len > 0 {
        out::error(code::TLC_BEHAVIOR_UP_TO_THIS_POINT, "The behavior up to this point is:");
        let mut text = String::new();
        if let Some(saved) = saved_trace {
            for (i, (vals, action)) in saved.iter().enumerate() {
                let prev = i.checked_sub(1).and_then(|p| saved.get(p)).map(|(v, _)| v);
                let next = saved.get(i + 1).map(|(v, _)| v);
                text += &view.step_values(i, &view.label(*action), vals, prev, next, *action);
            }
        } else {
            for (i, step) in steps.iter().enumerate() {
                let prev = i.checked_sub(1).and_then(|p| steps.get(p)).map(|t| &t.state);
                let next = steps.get(i + 1).map(|t| &t.state);
                text += &view.step(i, &view.label(step.action), &step.state, prev, next, step.action);
            }
        }
        // The incomplete successor ends the behavior.
        if let (None, Some((Some(a), state))) = (trace_note, incomplete) {
            text += &out::state(trace_len + 1, &view.label(Some(a)), state);
        }
        print!("{text}");
    }
}

/// Final simulation/search statistics and the finish message. Simulation's
/// POSTCONDITION and initial-state failures have distinct reporting orders.
fn statistics<S>(
    r: &Report<S>,
    post: &Option<(u32, String)>,
    run: &Run,
    incomplete: Option<(Option<u32>, &String)>,
    mut code: u8,
    success: bool,
    post_failed: bool,
) -> ExitCode {
    if let (Some(sim), true) = (&run.sim, r.in_init) {
        // TLC's simulator reports nothing more after a violation by an
        // initial state (or an incomplete one); after an error, the states
        // generated.
        if incomplete.is_none() && matches!(r.outcome, Outcome::Error(_)) {
            if out::tool() {
                print_sim_progress(&sim.progress);
            }
            let stats =
                format!("The number of states generated: {}\nSimulation using seed {} and aril 0", r.stats.generated, sim.seed as i64);
            out::info(code::TLC_STATS_SIMU, &stats);
        }
        print_finished(run.started);
        return ExitCode::from(code);
    }
    if let Some(sim) = &run.sim {
        let stats = format!("The number of states generated: {}\nSimulation using seed {} and aril 0", r.stats.generated, sim.seed as i64);
        let progress = &sim.progress;
        // TLC's order (its progress reporter thread ends the run); no
        // statistics after the POSTCONDITION failed.
        if post_failed {
            print_sim_progress(progress);
        } else if code == 0 {
            if out::tool() {
                print_sim_progress(progress);
            }
            print_sim_progress(progress);
            out::info(code::TLC_STATS_SIMU, &stats);
        } else {
            if out::tool() {
                print_sim_progress(progress);
            }
            out::info(code::TLC_STATS_SIMU, &stats);
            // After a failure, TLC's simulator still checks the
            // POSTCONDITION; the more severe exit status wins.
            if let (false, Some((c, msg))) = (matches!(r.outcome, Outcome::Ok), &post) {
                out::error(*c, msg);
                code = code.max(if *c == code::TLC_POSTCONDITION_FALSE { EXIT_ASSUMPTION } else { EXIT_EVAL_ERROR });
            }
            print_sim_progress(progress);
        }
        print_finished(run.started);
        return ExitCode::from(code);
    }
    // TLC reports no statistics after a violation by an initial state (but
    // does after an error, unless the state is incomplete).
    if !r.in_init || matches!(r.outcome, Outcome::Error(_)) && incomplete.is_none() {
        // (TLC's coverage statistics come before the search's.)
        if let (Some(table), Some(c)) = (&run.coverage, &r.coverage) {
            print!("{}", table.render(c, run.started.elapsed()));
        }
        let st = &r.stats;
        if out::tool() {
            // The final progress report, with the rates over the whole run.
            let minutes = r.elapsed.as_secs_f64().max(1e-3) / 60.0;
            let rates = ((st.generated as f64 / minutes) as u64, (st.distinct as f64 / minutes) as u64);
            print_progress(st.depth.max(u32::from(r.in_init)) as u64, st.generated, st.distinct, st.left, Some(rates));
        }
        out::info(
            code::TLC_STATS,
            &format!(
                "{} states generated, {} distinct states found, {} states left on queue{}.",
                st.generated,
                st.distinct,
                st.left,
                out::reduced_suffix()
            ),
        );
        out::info(code::TLC_SEARCH_DEPTH, &format!("The depth of the complete state graph search is {}.", st.depth));
        // (Also after an invariant failed to evaluate.)
        let invariant_error = matches!(&r.outcome, Outcome::Error(e) if matches!(e.context, ErrorContext::Invariant(_))) && !r.in_init;
        if success || invariant_error {
            let o = &st.outdegree;
            out::info(
                code::TLC_STATE_GRAPH_OUTDEGREE,
                &format!(
                    "The average outdegree of the complete state graph is {} (minimum is {}, the maximum {} and the 95th percentile is {}).",
                    o.mean, o.min, o.max, o.p95
                ),
            );
        }
    }
    print_finished(run.started);
    ExitCode::from(code)
}
