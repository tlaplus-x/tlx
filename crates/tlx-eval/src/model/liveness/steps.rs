//! Thread-local per-state step-enumeration cache (`STEPS`) for `<<A>>_v`
//! liveness action atoms and `ENABLED <<A>>_v` state atoms.

use std::collections::HashMap;
use std::hash::{BuildHasherDefault, Hash, Hasher};
use std::sync::Arc;
use tlx_base::hash::{FxHasher, IdHasher};

use tlx_sema::hir::ExprKind;
use tlx_value::Value;

use super::{FromSteps, LiveSpec, STEPS_BOUND, STEPS_OVER};
use crate::enumerate::partial_successors_at_most;
use crate::eval::Ctx;
use crate::interp::Interp;

thread_local! {
    pub(super) static STEPS: std::cell::RefCell<Steps> = std::cell::RefCell::new(Steps::new());
}

/// Evict this thread's `STEPS` cache for a dropped interpreter (`Drop for Interp`).
pub(crate) fn evict_steps(uid: u64) {
    let _ = STEPS.try_with(|steps| {
        if let Ok(mut st) = steps.try_borrow_mut() {
            if st.ip_uid == uid || (st.spec.is_some() && st.ip.strong_count() == 0) {
                st.clear();
            }
        }
    });
}

/// The steps of the `<<A>>_v` action atoms from one state, for all the
/// steps from it: the atoms are evaluated on every step of the
/// behavior graph, and evaluating A on a step costs about as much as
/// enumerating all A-steps from its first state, which is done once here
/// instead. `<<A>>_v` holds on `s -> t` iff `v` differs on `s` and `t`
/// (checked first, short-circuiting enumeration of A on stuttering steps)
/// and the enumeration of A from `s` yields `t` (on the variables A
/// determines: A does not mention the others primed, so it holds whatever
/// their values). For the `<<A>>_v` atoms of `LiveSpec::from_steps`: where A's steps
/// are steps of the next-state relation, enumerating A costs at most as
/// much as generating the successors; other actions are enumerated up to
/// `STEPS_BOUND` steps. Where A cannot be enumerated (an evaluation fails,
/// e.g. on a primed variable A has not determined yet) or `v` fails, the
/// atom is evaluated on the step, as before (so errors are those of that
/// evaluation).
pub(super) struct Steps {
    /// Generations of action atoms/policies; `ip` held weakly without retaining `Interp`.
    pub(super) spec: Option<(Arc<()>, Arc<()>)>,
    ip_uid: u64,
    ip: std::sync::Weak<Interp>,
    epoch: u64,
    pub(super) src: Vec<Value>,
    /// BFS level of `src` (`TLCGet("level")`).
    level: u32,
    /// Per action atom.
    pub(super) atoms: Vec<AngleSteps>,
    /// Per action atom: its enumeration failed once (do not try again).
    pub(super) off: Vec<bool>,
    /// Per action atom: states exceeding `STEPS_BOUND` (`FromSteps::Bounded`).
    pub(super) over: Vec<u32>,
}

#[derive(Clone)]
pub(super) enum AngleSteps {
    /// Not enumerated yet from `src`.
    Unknown,
    /// Evaluated on each step.
    Eval,
    /// No A-step from `src`, and `v` at `src`.
    Empty(Value),
    /// The A-steps from `src` and `v` at `src`.
    Steps(Arc<StepSet>, Value),
}

/// The A-steps from a state, grouped by the variables they determine.
pub(super) struct StepSet {
    /// Per set of determined variables (None: all of them), the values of
    /// those variables in the steps' successor states, by `state_hash`.
    groups: Vec<(Option<Vec<usize>>, HashMap<u64, Vec<Vec<Value>>, BuildHasherDefault<IdHasher>>)>,
}

impl StepSet {
    fn new(succ: Vec<Vec<Option<Value>>>) -> Self {
        let mut set = StepSet { groups: Vec::new() };
        for u in succ {
            let vars = (!u.iter().all(Option::is_some))
                .then(|| u.iter().enumerate().filter(|(_, v)| v.is_some()).map(|(k, _)| k).collect::<Vec<_>>());
            let vals: Vec<Value> = u.into_iter().flatten().collect();
            let g = match set.groups.iter().position(|(v, _)| *v == vars) {
                Some(g) => g,
                None => {
                    set.groups.push((vars, HashMap::default()));
                    set.groups.len() - 1
                }
            };
            set.groups[g].1.entry(state_hash(&vals)).or_default().push(vals);
        }
        set
    }

    /// Whether `t` is the successor state of a step (`th`: the hash of
    /// `t`, once computed).
    fn contains(&self, t: &[Value], th: &std::cell::OnceCell<u64>) -> bool {
        self.groups.iter().any(|(vars, steps)| match vars {
            None => steps.get(th.get_or_init(|| state_hash(t))).is_some_and(|us| us.iter().any(|u| u[..] == *t)),
            Some(vars) => {
                let p: Vec<Value> = vars.iter().map(|&k| t[k].clone()).collect();
                steps.get(&state_hash(&p)).is_some_and(|us| us.contains(&p))
            }
        })
    }
}

/// A hash of a state's values (consistent with their equality).
fn state_hash(vals: &[Value]) -> u64 {
    let mut h: FxHasher = Default::default();
    vals.hash(&mut h);
    h.finish()
}

impl Steps {
    fn new() -> Self {
        Self {
            spec: None,
            ip_uid: 0,
            ip: std::sync::Weak::new(),
            epoch: tlx_runtime::cache_mem::epoch(),
            src: Vec::new(),
            level: 0,
            atoms: Vec::new(),
            off: Vec::new(),
            over: Vec::new(),
        }
    }

    fn clear(&mut self) {
        self.spec = None;
        self.ip_uid = 0;
        self.ip = std::sync::Weak::new();
        self.src = Vec::new();
        self.level = 0;
        self.atoms = Vec::new();
        self.off = Vec::new();
        self.over = Vec::new();
    }

    pub(super) fn is_active(&self, spec: &LiveSpec, ip: &Arc<Interp>) -> bool {
        self.ip_uid == ip.uid
            && self.spec.as_ref().is_some_and(|(atoms, policies)| {
                Arc::ptr_eq(atoms, &spec.action_atoms.generation) && Arc::ptr_eq(policies, &spec.from_steps.generation)
            })
    }

    pub(super) fn sync_epoch_and_liveness(&mut self) {
        let cur = tlx_runtime::cache_mem::epoch();
        if self.epoch != cur {
            self.epoch = cur;
            self.clear();
        } else if self.spec.is_some() && self.ip.strong_count() == 0 {
            self.clear();
        }
    }

    /// Steps from `s` (at BFS `level`) next (of the atoms of `spec`).
    pub(super) fn from(&mut self, spec: &LiveSpec, ip: &Arc<Interp>, s: &[Value], level: u32) {
        self.sync_epoch_and_liveness();
        let was_empty = self.spec.is_none();
        let same = self.spec.as_ref().is_some_and(|(atoms, policies)| {
            Arc::ptr_eq(atoms, &spec.action_atoms.generation) && Arc::ptr_eq(policies, &spec.from_steps.generation)
        }) && self.ip_uid == ip.uid
            && self.ip.as_ptr() == Arc::as_ptr(ip);
        if !same {
            self.spec = Some((spec.action_atoms.generation.clone(), spec.from_steps.generation.clone()));
            self.ip_uid = ip.uid;
            self.ip = Arc::downgrade(ip);
            self.off = vec![false; spec.action_atoms.len()];
            self.over = vec![0; spec.action_atoms.len()];
        } else if self.level == level && self.src.len() == s.len() && self.src.iter().zip(s).all(|(a, b)| a.exact_eq(b)) {
            return;
        }
        self.src = s.to_vec();
        self.level = level;
        self.atoms = vec![AngleSteps::Unknown; spec.action_atoms.len()];
        if was_empty {
            tlx_runtime::cache_mem::mark_populated();
        }
    }

    /// Atom `i` on the step `s -> t` (`s` the state of `from`, at `level`),
    /// if it is an `<<A>>_v` atom whose A-steps from `s` are known.
    /// `th`: the hash of `t`, once computed.
    #[allow(clippy::too_many_arguments, reason = "threads BFS level into cached step lookup")]
    pub(super) fn angle(
        &mut self,
        spec: &LiveSpec,
        ip: &Arc<Interp>,
        i: usize,
        s: &[Value],
        t: &[Value],
        level: u32,
        th: &std::cell::OnceCell<u64>,
    ) -> Option<bool> {
        if ip.bypass_fast_paths() {
            return None;
        }
        let atom = &spec.action_atoms[i];
        let ExprKind::AngleAction { sub, .. } = &*atom.expr.kind else { return None };
        if spec.from_steps.get(i).copied().unwrap_or_default() == FromSteps::No {
            return None;
        }
        // Check `v' # v` before consulting or enumerating `A` (matching TLC's
        // `LNAction.eval`): stuttering steps short-circuit `A`, while errors in
        // `v` on `s` or `t` or in `eq_tlc` fall back to direct evaluation.
        match &self.atoms[i] {
            AngleSteps::Unknown => {
                let vs = ip.eval(sub, &atom.env, &Ctx::state(s, level)).ok()?;
                let vt = ip.eval(sub, &atom.env, &Ctx::state(t, level + 1)).ok()?;
                if tlx_value::order::eq_tlc(&vs, &vt).ok()? {
                    return Some(false);
                }
                self.enumerate_with_v(spec, ip, i, s, level, Some(vs));
                match &self.atoms[i] {
                    AngleSteps::Empty(_) => Some(false),
                    AngleSteps::Steps(succ, _) => Some(succ.contains(t, th)),
                    _ => None,
                }
            }
            AngleSteps::Empty(v) => {
                let vt = ip.eval(sub, &atom.env, &Ctx::state(t, level + 1)).ok()?;
                let _ = tlx_value::order::eq_tlc(v, &vt).ok()?;
                Some(false)
            }
            AngleSteps::Steps(succ, v) => {
                let vt = ip.eval(sub, &atom.env, &Ctx::state(t, level + 1)).ok()?;
                let changed = !tlx_value::order::eq_tlc(v, &vt).ok()?;
                Some(changed && succ.contains(t, th))
            }
            AngleSteps::Eval => None,
        }
    }

    /// Enumerate the A-steps from `s` (the state of `from`, at `level`) of the
    /// `<<A>>_v` atom `i` (a `from_steps` one), unless done. `known_v` passes
    /// an already-evaluated `v` at `s` when the caller checked `v' # v` first.
    fn enumerate_with_v(&mut self, spec: &LiveSpec, ip: &Arc<Interp>, i: usize, s: &[Value], level: u32, known_v: Option<Value>) {
        if !matches!(self.atoms[i], AngleSteps::Unknown) {
            return;
        }
        let atom = &spec.action_atoms[i];
        let ExprKind::AngleAction { action, sub } = &*atom.expr.kind else {
            self.atoms[i] = AngleSteps::Eval;
            return;
        };
        let how = spec.from_steps.get(i).copied().unwrap_or_default();
        let bound = if how == FromSteps::Bounded { STEPS_BOUND } else { usize::MAX };
        let steps = if self.off[i] {
            None
        } else {
            match partial_successors_at_most(ip, s, level, action, &atom.env, bound) {
                Ok(Some(succ)) => known_v.or_else(|| ip.eval(sub, &atom.env, &Ctx::state(s, level)).ok()).map(|v| (succ, v)),
                Ok(None) => {
                    // Too many steps from this state: on each step.
                    self.over[i] += 1;
                    self.off[i] = self.over[i] >= STEPS_OVER;
                    self.atoms[i] = AngleSteps::Eval;
                    return;
                }
                Err(_) => None,
            }
        };
        self.atoms[i] = match steps {
            Some((succ, v)) if succ.is_empty() => AngleSteps::Empty(v),
            Some((succ, v)) => AngleSteps::Steps(Arc::new(StepSet::new(succ)), v),
            None => {
                self.off[i] = true;
                AngleSteps::Eval
            }
        };
    }

    /// `ENABLED <<A>>_v` on `s` (the state of `from`, at `level`), for the
    /// `<<A>>_v` atom `i` (a `from_steps` one), from the enumeration of A's
    /// steps: whether one of them changes `v`. None where that is not
    /// known: A could not be enumerated, a step leaves a variable
    /// undetermined, or `v` fails on a step; the predicate is then
    /// evaluated (TLC's ENABLED, with its errors).
    pub(super) fn enabled(&mut self, spec: &LiveSpec, ip: &Arc<Interp>, i: usize, s: &[Value], level: u32) -> Option<bool> {
        if ip.bypass_fast_paths() {
            return None;
        }
        self.enumerate_with_v(spec, ip, i, s, level, None);
        let (set, v) = match &self.atoms[i] {
            AngleSteps::Empty(_) => return Some(false),
            AngleSteps::Steps(set, v) => (set, v),
            _ => return None,
        };
        let ExprKind::AngleAction { sub, .. } = &*spec.action_atoms[i].expr.kind else { return None };
        let env = &spec.action_atoms[i].env;
        if set.groups.iter().any(|(vars, _)| vars.is_some()) {
            return None;
        }
        for t in set.groups.iter().flat_map(|(_, steps)| steps.values().flatten()) {
            let vt = ip.eval(sub, env, &Ctx::state(t, level + 1)).ok()?;
            if !tlx_value::order::eq_tlc(v, &vt).ok()? {
                return Some(true);
            }
        }
        Some(false)
    }
}
