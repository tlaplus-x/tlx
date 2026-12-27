//! Liveness checking (design.md §7.4), as the CLI reports it: the checks
//! themselves are `tlx_runtime::liveness` (on the behavior graph recorded
//! during the search, TLC's way under VIEW or SYMMETRY, or on one simulated
//! behavior); here their counterexamples are rendered as TLC shows them.

use std::sync::Arc;

use tlx_eval::model::liveness::InterpSearchAtoms;
use tlx_eval::InterpModel;
use tlx_runtime::io::Spill;
use tlx_runtime::liveness::{LiveResult, STUTTER};
use tlx_runtime::mem::RssGuard;
use tlx_value::Value;

use crate::Tier;

/// The outcome of liveness checking.
pub enum Liveness {
    /// Every temporal property holds.
    Holds,
    /// A property is violated: the names of the properties the
    /// counterexample violates (as TLC: see `violated_names`; with VIEW or
    /// SYMMETRY possibly none), the rendered counterexample, and optionally
    /// the concrete lasso witness (captured when `-dumpTrace` or
    /// `TLX_PARANOID=1` is active).
    Violated(Vec<String>, String, Option<crate::dump_trace::Lasso>),
    /// Checking failed (an error of the model, or of the checker: a
    /// `ModelError` of kind `General`).
    Error(tlx_runtime::ModelError),
    /// Checking needs more memory than the budget (`-maxmem`) allows: a
    /// resource limit of the run (see `tlx_runtime::explore::liveness_memory_error`).
    OutOfMemory(String),
}

/// TLC's message for the violation of the temporal properties `names`
/// (MP, `EC.TLC_TEMPORAL_PROPERTY_VIOLATED`): "Temporal property P was
/// violated.", "Temporal properties P and Q were violated.", "Temporal
/// properties P, Q, and R were violated." or, naming none, "Temporal
/// properties were violated.".
pub fn violation_message(names: &[String]) -> String {
    match names {
        [] => "Temporal properties were violated.\n".to_string(),
        [p] => format!("Temporal property {p} was violated.\n"),
        [p, q] => format!("Temporal properties {p} and {q} were violated.\n"),
        [ps @ .., last] => format!("Temporal properties {}, and {last} were violated.\n", ps.join(", ")),
    }
}

/// How the states of a counterexample are shown and its steps labeled
/// (a safety trace, a lasso): through the ALIAS, through `-view`'s VIEW, or
/// as the model renders them; with `-difftrace` only what changed from the
/// preceding state.
type Text<'a, S> = dyn Fn(usize, &S, Option<&S>, Option<&S>) -> String + 'a;
type ValText<'a> = dyn Fn(usize, &Arc<[Value]>, Option<&Arc<[Value]>>, Option<&Arc<[Value]>>) -> String + 'a;

pub struct TraceView<'a, S> {
    text: Box<Text<'a, S>>,
    val_text: Box<ValText<'a>>,
    /// The values of the variables of a state (`-dumpTrace`).
    pub values: Box<dyn Fn(&S) -> Arc<[Value]> + Sync + 'a>,
    /// The label of the initial state.
    init: String,
    action: Box<dyn Fn(u32) -> String + 'a>,
    /// `TLCExt!Trace` in the ALIAS: the states shown so far, as the path to
    /// the state shown (`tlx_runtime::live::current_path`), if the spec
    /// uses it.
    path: Option<std::cell::RefCell<Vec<Arc<tlx_runtime::live::PathNode>>>>,
}

impl<'a, S> TraceView<'a, S> {
    /// The states of `t` as `opts` shows them (`-view`, `-difftrace`);
    /// `init` labels the initial state.
    pub fn new<T: Tier<State = S>>(t: &'a T, init: String, opts: tlx_eval::model::StateRenderOpts) -> TraceView<'a, S> {
        let base = t.base();
        let text = move |i: usize, s: &S, prev: Option<&S>, next: Option<&S>| {
            let next = next.map(|n| t.values(n));
            // (The predecessor is only needed for `-difftrace`: do not decode
            // it otherwise. Its level is the printed one, `i`: the state is
            // rendered as it was shown, not at its BFS discovery depth, which
            // a lasso may differ from.)
            let prev = prev.filter(|_| opts.difftrace).map(|p| (t.values(p), i as u32));
            let prev = prev.as_ref().map(|(v, l)| (&v[..], *l));
            base.render_trace_state(&t.values(s), i as u32 + 1, prev, next.as_deref(), opts)
        };
        let val_text = move |i: usize, vals: &Arc<[Value]>, prev: Option<&Arc<[Value]>>, next: Option<&Arc<[Value]>>| {
            // (A trace state's number is its level in the states shown.)
            let prev = prev.filter(|_| opts.difftrace).map(|p| (&p[..], i as u32));
            base.render_trace_state(vals, i as u32 + 1, prev, next.map(|n| &n[..]), opts)
        };
        TraceView {
            text: Box::new(text),
            val_text: Box::new(val_text),
            values: Box::new(move |s| t.values(s)),
            init,
            action: Box::new(move |a| base.action_label(a as usize)),
            path: base.ip.uses_trace().then(Default::default),
        }
    }

    /// State number `i + 1` of a trace (reached by action `into`), preceded
    /// by `prev` and followed by `next` if any. The states of a trace are
    /// shown in order: `Trace` in the ALIAS is the trace up to the state
    /// shown.
    fn show_with_path(
        &self,
        i: usize,
        into: Option<u32>,
        values: impl FnOnce() -> Arc<[Value]>,
        render: impl FnOnce() -> String,
    ) -> String {
        use tlx_runtime::live::{with_path, CurrentPath, PathNode};
        let Some(path) = &self.path else { return render() };
        let node = {
            let mut p = path.borrow_mut();
            p.truncate(i);
            let parent = p.last().cloned();
            let node = Arc::new(PathNode { values: values(), action: into, parent });
            p.push(node.clone());
            node
        };
        with_path(Some(CurrentPath::Known(node)), render)
    }

    pub fn show(&self, i: usize, s: &S, prev: Option<&S>, next: Option<&S>, into: Option<u32>) -> String {
        self.show_with_path(i, into, || (self.values)(s), || (self.text)(i, s, prev, next))
    }

    /// Like `show`, rendering pre-decoded owned variable values so traces
    /// survive value-store GC during a secondary liveness recheck search.
    pub fn show_values(
        &self,
        i: usize,
        vals: &Arc<[Value]>,
        prev: Option<&Arc<[Value]>>,
        next: Option<&Arc<[Value]>>,
        into: Option<u32>,
    ) -> String {
        self.show_with_path(i, into, || vals.clone(), || (self.val_text)(i, vals, prev, next))
    }

    /// The label of a step: `<Initial predicate>` or `<Action ...>`, by the
    /// action into the state (None for an initial state).
    pub fn label(&self, into: Option<u32>) -> String {
        match into {
            None => format!("<{}>", self.init),
            Some(a) => format!("<{}>", (self.action)(a)),
        }
    }

    /// The printed state `i + 1` of a trace (preceded by `prev`, reached by
    /// `into`) under `label`.
    pub fn step(&self, i: usize, label: &str, s: &S, prev: Option<&S>, next: Option<&S>, into: Option<u32>) -> String {
        crate::out::state(i + 1, label, &self.show(i, s, prev, next, into))
    }

    /// Like `step`, rendering pre-decoded owned variable values.
    pub fn step_values(
        &self,
        i: usize,
        label: &str,
        vals: &Arc<[Value]>,
        prev: Option<&Arc<[Value]>>,
        next: Option<&Arc<[Value]>>,
        into: Option<u32>,
    ) -> String {
        crate::out::state(i + 1, label, &self.show_values(i, vals, prev, next, into))
    }
}

/// Check the temporal properties of `m`'s base on its states
/// (`tlx_runtime::liveness::check`, which see), rendering a counterexample
/// with `view`.
pub fn check<T: Tier>(
    m: &T,
    workers: usize,
    expanded: usize,
    view: &TraceView<T::State>,
    recorded: Option<Result<tlx_runtime::LiveGraph, String>>,
    guard: RssGuard,
    spill: &Spill,
) -> Liveness {
    let base = m.base();
    crate::stats::record_peak_rss("peak RSS before liveness");
    if tlx_runtime::stats::on() {
        let live = &base.live;
        let pred = |f: &&tlx_eval::model::liveness::Fair| {
            matches!(live.state_atoms[f.enabled as usize], tlx_eval::model::liveness::StateAtom::Pred(_))
        };
        let steps = |f: &&tlx_eval::model::liveness::Fair| live.enabled_steps.get(f.enabled as usize).is_some_and(Option::is_some);
        let direct = live.fairness.iter().filter(pred).filter(|f| !steps(f)).count();
        let from_steps = live.fairness.iter().filter(pred).filter(steps).count();
        tlx_runtime::stats::set("liveness: fairness ENABLED evaluated directly", tlx_runtime::stats::Metric::Count(direct as u64));
        // (Where A cannot be enumerated from a state, evaluated directly.)
        tlx_runtime::stats::set("liveness: fairness ENABLED from A's steps", tlx_runtime::stats::Metric::Count(from_steps as u64));
        tlx_runtime::stats::set("liveness: fairness conditions", tlx_runtime::stats::Metric::Count(live.fairness.len() as u64));
    }
    let r = tlx_runtime::liveness::check(m, &base.liveness_input(), m, workers, expanded, recorded, guard, Some(spill));
    rendered(base, r, view, true)
}

/// Check the temporal properties of `m`'s base TLC's way on one simulated
/// behavior (`tlx_runtime::liveness::check_trace`, which see), rendering a
/// counterexample with `view`. States are the same if their values are.
pub fn check_trace<T: Tier>(
    m: &T,
    trace: &[(T::State, Option<u32>)],
    succs: &[Vec<(T::State, u32)>],
    view: &TraceView<T::State>,
) -> Liveness {
    let r = tlx_runtime::liveness::check_trace(m, &m.base().liveness_input(), m, trace, succs, &|a, b| {
        tlx_value::states_structurally_same(&m.values(a), &m.values(b))
    });
    rendered(m.base(), r, view, true)
}

/// The result `r` of checking the properties of `base`, a counterexample
/// rendered with `view`; `warn`: whether a stuttering one is
/// warned about (not for a violation found during the search, as TLC).
pub(crate) fn rendered<S>(base: &InterpModel, r: LiveResult<S>, view: &TraceView<S>, warn: bool) -> Liveness {
    match r {
        LiveResult::Holds => Liveness::Holds,
        LiveResult::Error(e) => Liveness::Error(e),
        LiveResult::OutOfMemory(msg) => Liveness::OutOfMemory(msg),
        LiveResult::Violated(v) => {
            let stuttering = v.lasso.stuttering() && warn;
            violated(base, v.names, &base.live.props[v.prop].1, render(&v.lasso, view), stuttering)
        }
    }
}

/// The violation of the properties `names`, found checking formula `f`,
/// with the rendered counterexample `out` and optional structured lasso
/// (`stuttering`: whether its cycle is, and is warned about).
fn violated(
    base: &InterpModel,
    names: Vec<String>,
    f: &tlx_live::Ltl,
    (mut out, lasso): (String, Option<crate::dump_trace::Lasso>),
    stuttering: bool,
) -> Liveness {
    let live = &base.live;
    if stuttering && live.fairness.is_empty() && tlx_live::needs_cycle_conditions(f) {
        if let Some(spec) = base.specification_location() {
            out += &crate::out::format(
                crate::out::code::GENERAL,
                crate::out::Class::Warning,
                &format!(
                    "The stuttering counterexample above may be caused by the absence of a fairness constraint in the behavior specification {spec}. To rule out such counterexamples, conjoin a suitable fairness constraint to {} (compare Chapter 8, page 87ff of Specifying Systems at https://lamport.azurewebsites.net/tla/book.html).",
                    base.ip.cfg.specification.as_deref().unwrap_or_default()
                ),
            );
        }
    }
    Liveness::Violated(names, out, lasso)
}

/// TLC's rendering of the liveness counterexample `l`: the prefix and the
/// cycle, each state labeled by the step into it, closed by "Back to state
/// k: <A>" (or "Stuttering").
fn render<S>(l: &tlx_runtime::liveness::Lasso<S>, view: &TraceView<S>) -> (String, Option<crate::dump_trace::Lasso>) {
    use crate::out;
    let mut text =
        out::format(out::code::TLC_COUNTER_EXAMPLE, out::Class::Error, "The following behavior constitutes a counter-example:\n");
    let label = |a: u32| if a == STUTTER { "Stuttering".to_string() } else { view.label(Some(a)) };
    let action = |a: Option<u32>| a.filter(|&a| a != STUTTER);
    let capture = crate::dump_trace::capture_lasso();
    let mut states = if capture { Vec::with_capacity(l.states.len()) } else { Vec::new() };
    for (k, (s, into)) in l.states.iter().enumerate() {
        let lab = match into {
            None => view.label(None),
            Some(a) => label(*a),
        };
        let prev = k.checked_sub(1).and_then(|p| l.states.get(p)).map(|(s, _)| s);
        let next = &l.states[l.next(k)].0;
        text += &view.step(k, &lab, s, prev, Some(next), action(*into));
        if capture {
            states.push(((view.values)(s), action(*into)));
        }
    }
    // The step closing the lasso, as TLC's CounterExample has it: to the
    // cycle's first state by the closing action, or (stuttering) a step
    // from the last state to itself, with the action of the step into it.
    let back = if l.stuttering() {
        text += &out::stuttering(l.states.len() + 1);
        l.states.last().and_then(|(_, into)| action(*into))
    } else {
        text += &out::back_to_state(l.cycle + 1, &label(l.close));
        action(Some(l.close))
    };
    let lasso = capture.then_some(crate::dump_trace::Lasso { states, back_to: l.cycle + 1, back });
    (text, lasso)
}

/// Whether TLC may report a violation of a temporal property of `base`
/// during its search, before the end (see `find_error`).
pub fn reports_early(base: &InterpModel) -> bool {
    base.liveness_input().reports_early()
}

/// Search `m` again (with `opts`) evaluating the liveness predicates as
/// TLC does during its search (`tlx_runtime::liveness::find_error`, which
/// see): the report of the first error of one of them, if any. With
/// `early` (see `reports_early`), also the report of a violation TLC finds
/// during its search, if it stops there (outcome `TemporalViolated`, its
/// counterexample rendered with `view`).
pub fn find_error<T: Tier>(
    m: &T,
    opts: &tlx_runtime::Options,
    early: bool,
    view: &TraceView<T::State>,
) -> Option<(tlx_runtime::Report<T::State>, Option<crate::report::SavedTraces>)> {
    let base = m.base();
    let input = base.liveness_input();
    let values = |s: &T::State| m.values(s);
    let level = |s: &T::State| m.level(s);
    let atoms = InterpSearchAtoms { base, values: &values, level: &level };
    // (The search printed already.)
    // (The first search's TLCSet("exit", TRUE) would stop this one at
    // once: each requests it where TLC does.)
    let found =
        base.ip.with_suppressed_print(|| tlx_runtime::liveness::find_error(m, &input, m, &atoms, opts, early, &|| base.ip.undo_exit()));
    let mut found = found?;
    let Some(fired) = found.fired else { return Some((found.report, None)) };
    // Decode any retained `-continue` traces into owned `Value`s before
    // `fired.result(&input)` sweeps the value store on `m`.
    let saved = crate::report::SavedTraces::capture(m, &mut found.report);
    // (TLC names the violated properties where its search stopped.)
    crate::report::record_search_stats(base, &found.report);
    let outcome = match rendered(base, fired.result(&input, &atoms), view, false) {
        Liveness::Violated(properties, counterexample, lasso) => {
            tlx_runtime::Outcome::TemporalViolated { properties, counterexample, lasso: lasso.map(Box::new) }
        }
        Liveness::Error(e) => tlx_runtime::Outcome::Error(e),
        Liveness::OutOfMemory(message) => tlx_runtime::Outcome::Error(tlx_runtime::ModelError::new(message)),
        Liveness::Holds => unreachable!("a violation"),
    };
    Some((tlx_runtime::Report { outcome, trace: Vec::new(), ..found.report }, saved))
}

#[cfg(test)]
mod tests {
    use std::sync::Arc;

    use tlx_eval::model::State;
    use tlx_value::{LazyFcn, LazySet, Value};

    #[test]
    fn violation_message() {
        let m = |names: &[&str]| super::violation_message(&names.iter().map(|n| n.to_string()).collect::<Vec<_>>());
        assert_eq!(m(&[]), "Temporal properties were violated.\n");
        assert_eq!(m(&["P"]), "Temporal property P was violated.\n");
        assert_eq!(m(&["P", "Q"]), "Temporal properties P and Q were violated.\n");
        assert_eq!(m(&["P", "Q", "R"]), "Temporal properties P, Q, and R were violated.\n");
    }

    #[test]
    fn check_trace_with_non_enumerable_lazy_values_never_panics() {
        #[derive(Debug)]
        struct NatId;
        impl LazyFcn for NatId {
            fn apply(&self, arg: &Value) -> tlx_value::Result<Value> {
                Ok(arg.clone())
            }
            fn domain(&self) -> tlx_value::Result<Value> {
                Ok(Value::LazySet(Arc::new(LazySet::Nat)))
            }
        }

        // Wrapper delegating `Tier::values` to `InterpModel` while stubbing
        // `AtomBits` so the test exercises `live::check_trace`'s
        // `states_structurally_same` path independently of `STEPS` (`steps.rs`).
        struct LazyTraceTier(tlx_eval::InterpModel);
        impl tlx_runtime::Model for LazyTraceTier {
            type State = State;
            fn init_states(&self, out: &mut dyn FnMut(State)) -> Result<(), tlx_runtime::ModelError> {
                self.0.init_states(out)
            }
            fn successors(&self, s: &State, out: &mut dyn FnMut(State, u32) -> bool) -> Result<(), tlx_runtime::ModelError> {
                self.0.successors(s, out)
            }
            fn fingerprint(&self, s: &State) -> u64 {
                s.fp
            }
            fn coarse_fingerprint(&self) -> bool {
                true
            }
            fn check_invariants(&self, _: &State) -> Result<Option<usize>, tlx_runtime::ModelError> {
                Ok(None)
            }
            fn check_init_property(&self, _: &State) -> Result<Option<String>, tlx_runtime::ModelError> {
                Ok(None)
            }
            fn constraint(&self, _: &State) -> Result<bool, tlx_runtime::ModelError> {
                Ok(true)
            }
            fn action_constraint(&self, _: &State, _: &State) -> Result<bool, tlx_runtime::ModelError> {
                Ok(true)
            }
            fn check_transition(&self, _: &State, _: &State) -> Result<Option<usize>, tlx_runtime::ModelError> {
                Ok(None)
            }
            fn invariant_names(&self) -> &[String] {
                self.0.invariant_names()
            }
            fn action_names(&self) -> &[String] {
                self.0.action_names()
            }
            fn action_property_names(&self) -> &[String] {
                self.0.action_property_names()
            }
            fn extra_generated(&self) -> u64 {
                0
            }
            fn stop_requested(&self) -> bool {
                false
            }
            fn render(&self, s: &State) -> String {
                self.0.render(s)
            }
        }
        impl tlx_runtime::AtomBits<State> for LazyTraceTier {
            fn state(&self, _: &State, _: &[&[u64]]) -> Result<Vec<u64>, tlx_runtime::ModelError> {
                Ok(vec![1])
            }
            fn action(&self, _: &State, _: &State) -> Result<Vec<u64>, tlx_runtime::ModelError> {
                Ok(vec![0])
            }
        }
        impl crate::Tier for LazyTraceTier {
            fn base(&self) -> &tlx_eval::InterpModel {
                &self.0
            }
            fn values(&self, s: &State) -> Arc<[Value]> {
                s.vals.clone()
            }
            fn level(&self, s: &State) -> u32 {
                s.level
            }
        }

        let dir = tlx_testkit::TempDir::new("live_trace_lazy");
        let tla = dir.write(
            "LiveTraceLazy.tla",
            "---- MODULE LiveTraceLazy ----\n\
             EXTENDS Naturals\n\
             VARIABLES x, f\n\
             Init == x = 0 /\\ f = 0\n\
             Flip == x = 0 /\\ x' = 1 /\\ UNCHANGED f\n\
             Stay == x = 1 /\\ UNCHANGED <<x, f>>\n\
             Next == Flip \\/ Stay\n\
             Spec == Init /\\ [][Next]_x\n\
             V == x\n\
             Prop == [](x \\in {0, 1})\n\
             ====\n",
        );
        let cfg = tlx_front::cfg::parse_cfg("SPECIFICATION Spec\nVIEW V\nPROPERTY Prop\n").unwrap();
        let prog = tlx_sema::Program::load(&tla, &[]).unwrap();
        let ip = tlx_eval::Interp::new(prog, cfg).unwrap();
        let tier = LazyTraceTier(tlx_eval::InterpModel::new(ip).unwrap());
        let view = super::TraceView::new(&tier, "Init".into(), tlx_eval::model::StateRenderOpts { use_view: false, difftrace: false });

        let subset_nat = Value::LazySet(Arc::new(LazySet::Subset(Value::LazySet(Arc::new(LazySet::Nat)))));
        let lazy_fcn = Value::LazyFcn(Arc::new(NatId));
        for lazy_val in [subset_nat, lazy_fcn] {
            let fresh_subset = Value::LazySet(Arc::new(LazySet::Subset(Value::LazySet(Arc::new(LazySet::Nat)))));
            let s0 = State { vals: Arc::from([Value::Int(0), lazy_val.clone()]), level: 1, fp: 0, var_fps: None };
            let s1 = State { vals: Arc::from([Value::Int(1), lazy_val.clone()]), level: 2, fp: 1, var_fps: None };
            // Shared-Arc self-loop followed by distinct-Arc self-loop at x = 1.
            let s2 = State { vals: Arc::from([Value::Int(1), lazy_val]), level: 3, fp: 1, var_fps: None };
            let s3 = State { vals: Arc::from([Value::Int(1), fresh_subset]), level: 4, fp: 1, var_fps: None };
            let trace = vec![(s0, None), (s1, Some(0)), (s2, Some(1)), (s3, Some(1))];
            let res = super::check_trace(&tier, &trace, &[], &view);
            assert!(matches!(res, super::Liveness::Holds), "expected Liveness::Holds without panic");
        }
    }
}
