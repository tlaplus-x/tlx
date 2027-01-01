//! Bounded equivariance checks on the unreduced transition system.
//! A successful bounded run is evidence, not a proof of symmetry.

use std::collections::{HashMap, HashSet};

use tlx_sema::builtins::Builtin;
use tlx_value::{ops, ScalarsetLayout};

use super::probe::{self, Admit, BfsVisitor, Visit};
use super::symmetry::Perm;
use super::*;

#[derive(Clone, Debug)]
pub struct Bounds {
    pub states: usize,
    /// Maximum number of transitions from an initial state.
    pub depth: u32,
    pub permutations: usize,
    /// Maximum generated successors of either side of a comparison.
    pub edges: usize,
    /// Stop (as at the state bound) after this time.
    pub time: Option<std::time::Duration>,
}

impl Default for Bounds {
    fn default() -> Self {
        Self { states: 1000, depth: 10, permutations: 100, edges: 10000, time: None }
    }
}

pub struct Witness {
    pub part: String,
    pub permutation: String,
    pub trace: Vec<(State, Option<u32>)>,
    pub image: State,
    /// An edge involved in the mismatch, and its image.
    pub edge: Option<Edge>,
}

pub enum Edge {
    Images { original: State, image: State },
    ExtraSuccessor(State),
}

pub struct Report {
    pub checked: usize,
    pub permutations: usize,
    pub depth: u32,
    pub limited: bool,
    pub witness: Option<Witness>,
}

/// Recognize Permutations(S), aliases and unions without expanding n!.
/// Adjacent transpositions generate each full symmetric group; the union
/// of generating sets generates the group TLC takes from a union.
fn generators(ip: &Arc<Interp>, e: &Expr, out: &mut Vec<Perm>, limit: usize, nesting: usize) -> EResult<bool> {
    if nesting > 100 {
        return Err(EvalError::new("SYMMETRY definition nesting exceeds 100"));
    }
    let (op, args) = match &*e.kind {
        ExprKind::Builtin { op, args } => (*op, args),
        ExprKind::Apply { op: OpRef::Def(d), args } => {
            let d = ip.redirect_def(*d);
            if ip.def_value.contains_key(&d) {
                return Ok(false);
            }
            let def = &ip.prog.defs[d.idx()];
            if let Some(op) = def.builtin {
                (op, args)
            } else if args.is_empty() && def.params.is_empty() {
                match &def.kind {
                    DefKind::Op(body) => return generators(ip, body, out, limit, nesting + 1),
                    _ => return Ok(false),
                }
            } else {
                return Ok(false);
            }
        }
        _ => return Ok(false),
    };
    // Native operators may be replaced in the cfg. Syntax alone must not
    // bypass the same override dispatch that evaluation uses.
    if ip.is_builtin_overridden(op) {
        return Ok(false);
    }
    match (op, &args[..]) {
        (Builtin::Cup, [a, b]) => Ok(generators(ip, a, out, limit, nesting + 1)? && generators(ip, b, out, limit, nesting + 1)?),
        (Builtin::Permutations, [set]) => {
            let set = ip.eval(set, &Env::default(), &Ctx::NONE)?;
            let mut values = Vec::new();
            ops::for_each_element(&set, &mut |v| {
                values.push(v);
                Ok(values.len() <= limit.saturating_add(1))
            })?;
            if values.len() > limit.saturating_add(1) {
                return Err(EvalError::new("SYMMETRY generator limit exceeded; increase -symmetryperms"));
            }
            let values = ops::enumerate_normalized(&Value::set_from(values)?)?;
            for v in &values {
                if !matches!(v, Value::ModelValue(_)) {
                    return Err(EvalError::new(format!("SYMMETRY permutations must map model values, found {v}")));
                }
            }
            for pair in values.windows(2) {
                let (Value::ModelValue(a), Value::ModelValue(b)) = (&pair[0], &pair[1]) else { unreachable!() };
                let p = HashMap::from([(tlx_value::SymAtom::Model(*a), pair[1].clone()), (tlx_value::SymAtom::Model(*b), pair[0].clone())]);
                if !out.contains(&p) {
                    out.push(p);
                }
                if out.len() > limit {
                    return Err(EvalError::new("SYMMETRY generator limit exceeded; increase -symmetryperms"));
                }
            }
            Ok(true)
        }
        _ => Ok(false),
    }
}

fn permutations(m: &InterpModel, limit: usize) -> EResult<Vec<Perm>> {
    let name = m.ip.cfg.symmetry.as_ref().ok_or_else(|| EvalError::new("-checksymmetry requires a SYMMETRY declaration"))?;
    let e = def_ref(&m.ip, name)?;
    let mut out = Vec::new();
    if generators(&m.ip, &e, &mut out, limit, 0)? {
        return Ok(out);
    }
    // Arbitrary finite sets are generators too: checking every declared
    // element avoids closing them under composition (potentially n!).
    out.clear();
    let set = m.ip.eval(&e, &Env::default(), &Ctx::NONE)?;
    let mut fs = Vec::new();
    ops::for_each_element(&set, &mut |v| {
        fs.push(v);
        Ok(fs.len() <= limit)
    })?;
    if fs.len() > limit {
        return Err(EvalError::new("SYMMETRY element limit exceeded; increase -symmetryperms"));
    }
    for f in fs {
        let keys = ops::enumerate_normalized(&ops::domain(&f)?)?;
        let mut images = Vec::new();
        let mut p = Perm::new();
        for k in &keys {
            let Value::ModelValue(s) = k else { return Err(EvalError::new("SYMMETRY domain must contain model values")) };
            let v = ops::apply(&f, k)?;
            if !keys.contains(&v) || images.contains(&v) {
                return Err(EvalError::new("SYMMETRY element is not a bijection on its domain"));
            }
            images.push(v.clone());
            if v != *k {
                p.insert(tlx_value::SymAtom::Model(*s), v);
            }
        }
        if !p.is_empty() && !out.contains(&p) {
            out.push(p);
        }
    }
    Ok(out)
}

fn layout_at(layouts: Option<&[ScalarsetLayout]>, i: usize) -> &ScalarsetLayout {
    layouts.and_then(|ls| ls.get(i)).unwrap_or(&ScalarsetLayout::Plain)
}

fn image(m: &InterpModel, s: &State, p: &symmetry::FastPerm, layouts: Option<&[ScalarsetLayout]>) -> Result<State, ModelError> {
    let vals: Arc<[Value]> = s
        .vals
        .iter()
        .enumerate()
        .map(|(i, v)| p.apply_with_layout(v, layout_at(layouts, i)).map(|x| x.unwrap_or_else(|| v.clone())))
        .collect::<tlx_value::Result<Vec<_>>>()
        .map_err(|e| ModelError::new(e.to_string()))?
        .into();
    let fp = m.compute_fp(&vals, s.level, None).map_err(|e| m.error(e))?;
    Ok(State::new(vals, s.level, fp))
}

/// Whether the state's image under `p` differs from it; false when every
/// variable is fixed (a constant map over a symmetric key set, for example).
fn moves_state(s: &State, p: &symmetry::FastPerm, layouts: Option<&[ScalarsetLayout]>) -> Result<bool, ModelError> {
    for (i, v) in s.vals.iter().enumerate() {
        let Some(image) = p.apply_with_layout(v, layout_at(layouts, i)).map_err(|e| ModelError::new(e.to_string()))? else { continue };
        if image != *v {
            return Ok(true);
        }
    }
    Ok(false)
}

fn label(p: &Perm) -> String {
    let mut pairs: Vec<_> = p.iter().map(|(k, v)| format!("{} -> {v}", k.to_value())).collect();
    pairs.sort();
    pairs.join(", ")
}

struct Node {
    state: State,
    parent: Option<usize>,
    action: Option<u32>,
}

fn witness(nodes: &[Node], at: usize, p: &Perm, image: State, part: String, edge: Option<Edge>) -> Witness {
    let mut trace = Vec::new();
    let mut i = Some(at);
    while let Some(j) = i {
        trace.push((nodes[j].state.clone(), nodes[j].action));
        i = nodes[j].parent;
    }
    trace.reverse();
    Witness { part, permutation: label(p), trace, image, edge }
}

fn successors(m: &InterpModel, s: &State, limit: usize) -> Result<Vec<(State, u32)>, ModelError> {
    let mut out = Vec::new();
    m.successors(s, &mut |t, a| {
        out.push((t, a));
        out.len() <= limit
    })?;
    if out.len() > limit {
        return Err(ModelError::new("successor limit exceeded; increase -symmetryedges"));
    }
    Ok(out)
}

fn state_difference(
    m: &InterpModel,
    s: &State,
    ps: &State,
    p: &symmetry::FastPerm,
    layouts: SymLayoutRef<'_>,
    initial: bool,
) -> Result<Option<String>, ModelError> {
    let eval = |e: &Expr, s: &State| {
        m.ip.eval(e, &Env::default(), &Ctx::state(&s.vals, s.level)).and_then(|v| Ok(v.normalize()?)).map_err(|e| m.error(e))
    };
    if initial && eval(&m.init, s)? != eval(&m.init, ps)? {
        return Ok(Some("Init differs on the permuted initial state".into()));
    }
    for (i, name) in m.invariant_names.iter().enumerate() {
        if m.check_invariant(s, i)? != m.check_invariant(ps, i)? {
            return Ok(Some(format!("invariant {name} differs")));
        }
    }
    if let Some(v) = &m.view {
        let view = m.projected_value(v, &s.vals, s.level).map_err(|e| m.error(e))?;
        let image = if let Some(vl) = layouts.view_layout.or_else(|| m.projection_view_layout()) {
            p.apply_with_layout(&view, vl).map_err(|e| ModelError::new(e.to_string()))?.unwrap_or(view)
        } else if let Some(ls) = layouts.var_layouts {
            let Some(vl) = m.view_scalarset_layout(ls) else {
                return Ok(Some("VIEW does not have a supported tuple scalarset layout".into()));
            };
            p.apply_with_layout(&view, &vl).map_err(|e| ModelError::new(e.to_string()))?.unwrap_or(view)
        } else {
            p.apply(&view).map_err(|e| ModelError::new(e.to_string()))?.unwrap_or(view)
        };
        if image != m.projected_value(v, &ps.vals, ps.level).map_err(|e| m.error(e))? {
            return Ok(Some("VIEW does not commute with the permutation: V(p(s)) != p(V(s))".into()));
        }
    }
    for (i, e) in m.constraints.iter().enumerate() {
        if m.check_constraint(s, i)? != m.check_constraint(ps, i)? {
            return Ok(Some(format!("state constraint {} differs", expr_name(m, e))));
        }
    }
    if !m.live.is_empty() {
        for (i, sa) in m.live.state_atoms.iter().enumerate() {
            if matches!(sa, liveness::StateAtom::Pred(_)) {
                let a = m.live.eval_state_atom(&m.ip, i, &s.vals, s.level).map_err(|e| m.error(e))?;
                let b = m.live.eval_state_atom(&m.ip, i, &ps.vals, ps.level).map_err(|e| m.error(e))?;
                if a != b {
                    return Ok(Some(format!("temporal state atom {i} differs")));
                }
            }
        }
    }
    Ok(None)
}

fn expr_name(m: &InterpModel, e: &Expr) -> String {
    match &*e.kind {
        ExprKind::Apply { op: OpRef::Def(d), .. } => m.ip.prog.defs[d.idx()].name.to_string(),
        _ => "predicate".into(),
    }
}

/// How a state and its image under a permutation differ.
pub struct Mismatch {
    pub part: String,
    /// The image of the state.
    pub image: State,
    pub edge: Option<Edge>,
}

/// Compare state `s` of the unreduced model `m`, whose successors are
/// `ts`, with its image under `f`: membership in Init (`initial`), the
/// invariants, VIEW and state constraints, the successors (the image of
/// each successor of `s` must be a successor of the image, and the other
/// way round), and the action constraints and action properties of each
/// edge.
#[allow(clippy::too_many_arguments)] // passes unreduced model, state, successors, permutation, layout, tau count, and edge cap
fn compare(
    m: &InterpModel,
    s: &State,
    ts: &[(State, u32)],
    f: &symmetry::FastPerm,
    layouts: SymLayoutRef<'_>,
    initial: bool,
    tau_count: usize,
    edges: usize,
) -> Result<Option<Mismatch>, ModelError> {
    let ps = image(m, s, f, layouts.var_layouts)?;
    if let Some(part) = state_difference(m, s, &ps, f, layouts, initial)? {
        return Ok(Some(Mismatch { part, image: ps, edge: None }));
    }
    let check_live_actions = !m.live.is_empty() && !m.live.action_atoms.is_empty();
    if check_live_actions {
        let stutter_s = m.live.action_bits(&m.ip, &s.vals, &s.vals, s.level).map_err(|e| m.error(e))?;
        let stutter_ps = m.live.action_bits(&m.ip, &ps.vals, &ps.vals, ps.level).map_err(|e| m.error(e))?;
        if stutter_s != stutter_ps {
            return Ok(Some(Mismatch { part: "temporal action atom differs on stuttering step".into(), image: ps, edge: None }));
        }
    }
    let pts = ts.iter().map(|(t, a)| Ok((image(m, t, f, layouts.var_layouts)?, *a))).collect::<Result<Vec<_>, ModelError>>()?;
    let us = successors(m, &ps, edges)?;
    let actual: HashSet<_> = us.iter().map(|(u, _)| u.fp).collect();
    let expected: HashSet<_> = pts.iter().map(|(u, _)| u.fp).collect();
    let at_edge = |part: String, t: &State, pt: &State| Mismatch {
        part,
        image: ps.clone(),
        edge: Some(Edge::Images { original: t.clone(), image: pt.clone() }),
    };
    for ((t, a), (pt, _)) in ts.iter().zip(&pts) {
        let action = &m.action_names[*a as usize];
        // Check constraints on raw edges, including edges that the
        // constrained search will not admit.
        if let Some(part) = state_difference(m, t, pt, f, layouts, false)? {
            return Ok(Some(at_edge(format!("{part} at successor (action {action})"), t, pt)));
        }
        for (i, e) in m.action_constraints.iter().enumerate() {
            if m.check_action_constraint(s, t, i)? != m.check_action_constraint(&ps, pt, i)? {
                return Ok(Some(at_edge(format!("action constraint {} differs ({action})", expr_name(m, e)), t, pt)));
            }
        }
        for (i, name) in m.action_prop_names.iter().enumerate() {
            if m.check_action_property(s, t, i)? != m.check_action_property(&ps, pt, i)? {
                return Ok(Some(at_edge(format!("action property {name} differs ({action})"), t, pt)));
            }
        }
        if check_live_actions {
            let act_s = m.live.action_bits(&m.ip, &s.vals, &t.vals, s.level).map_err(|e| m.error(e))?;
            let act_ps = m.live.action_bits(&m.ip, &ps.vals, &pt.vals, ps.level).map_err(|e| m.error(e))?;
            if act_s != act_ps {
                return Ok(Some(at_edge(format!("temporal action atom differs ({action})"), t, pt)));
            }
        }
        if !actual.contains(&pt.fp) {
            return Ok(Some(at_edge(format!("successor of s has no permuted counterpart (action {action})"), t, pt)));
        }
    }
    if let Some((u, a)) = us.iter().find(|(u, _)| !expected.contains(&u.fp)) {
        let part = format!("successor of p(s) has no counterpart in p(Next(s)) (action {})", m.action_names[*a as usize]);
        // Only an actual successor of the image exists.
        return Ok(Some(Mismatch { part, image: ps, edge: Some(Edge::ExtraSuccessor(u.clone())) }));
    }
    if tau_count > 0 {
        let tau_actual: HashSet<_> = us.iter().filter(|(_, a)| (*a as usize) < tau_count).map(|(u, _)| u.fp).collect();
        let tau_expected: HashSet<_> = pts.iter().filter(|(_, a)| (*a as usize) < tau_count).map(|(u, _)| u.fp).collect();
        for ((t, a), (pt, _)) in ts.iter().zip(&pts) {
            if (*a as usize) < tau_count && !tau_actual.contains(&pt.fp) {
                let action = &m.action_names[*a as usize];
                return Ok(Some(at_edge(
                    format!("prioritized tau successor of s has no tau counterpart at p(s) (action {action})"),
                    t,
                    pt,
                )));
            }
        }
        if let Some((u, a)) = us.iter().find(|(u, a)| (*a as usize) < tau_count && !tau_expected.contains(&u.fp)) {
            let part =
                format!("prioritized tau successor of p(s) has no counterpart in p(tau(s)) (action {})", m.action_names[*a as usize]);
            return Ok(Some(Mismatch { part, image: ps, edge: Some(Edge::ExtraSuccessor(u.clone())) }));
        }
    }
    Ok(None)
}

/// Orbit-simulation counterpart of `compare`: verifies state predicates
/// commute under `f`, and that successor orbits under `canon_model`'s group
/// (and optional projected `VIEW`) match bijectively with matching state
/// predicates, action constraints, and action properties.
fn compare_orbit(
    m: &InterpModel,
    canon: &InterpModel,
    s: &State,
    ts: &[(State, u32)],
    f: &symmetry::FastPerm,
    initial: bool,
    edges: usize,
) -> Result<Option<Mismatch>, ModelError> {
    let ps = image(m, s, f, None)?;
    if let Some(part) = state_difference(m, s, &ps, f, SymLayoutRef::default(), initial)? {
        return Ok(Some(Mismatch { part, image: ps, edge: None }));
    }
    let us = successors(m, &ps, edges)?;
    let mut u_by_fp: HashMap<u64, Vec<&State>> = HashMap::new();
    for (u, _) in &us {
        let ofp = canon.orbit_fp(u).map_err(|e| m.error(e))?;
        u_by_fp.entry(ofp).or_default().push(u);
    }
    let mut t_fps: HashSet<u64> = HashSet::new();
    for (t, a) in ts {
        let ofp = canon.orbit_fp(t).map_err(|e| m.error(e))?;
        t_fps.insert(ofp);
        let action = &m.action_names[*a as usize];
        let Some(cands) = u_by_fp.get(&ofp) else {
            return Ok(Some(Mismatch {
                part: format!("successor of s has no orbit-equivalent counterpart at p(s) (action {action})"),
                image: ps,
                edge: Some(Edge::Images { original: t.clone(), image: image(m, t, f, None)? }),
            }));
        };
        let mut matched = false;
        for &u in cands {
            let mut ok = true;
            for i in 0..m.invariant_names.len() {
                if m.check_invariant(t, i)? != m.check_invariant(u, i)? {
                    ok = false;
                    break;
                }
            }
            if ok {
                for i in 0..m.constraints.len() {
                    if m.check_constraint(t, i)? != m.check_constraint(u, i)? {
                        ok = false;
                        break;
                    }
                }
            }
            if ok {
                for i in 0..m.action_constraints.len() {
                    if m.check_action_constraint(s, t, i)? != m.check_action_constraint(&ps, u, i)? {
                        ok = false;
                        break;
                    }
                }
            }
            if ok {
                for i in 0..m.action_prop_names.len() {
                    if m.check_action_property(s, t, i)? != m.check_action_property(&ps, u, i)? {
                        ok = false;
                        break;
                    }
                }
            }
            if ok {
                matched = true;
                break;
            }
        }
        if !matched {
            return Ok(Some(Mismatch {
                part: format!("orbit-equivalent successor differs on observation or constraint (action {action})"),
                image: ps,
                edge: Some(Edge::Images { original: t.clone(), image: image(m, t, f, None)? }),
            }));
        }
    }
    for (u, a) in &us {
        let ofp = canon.orbit_fp(u).map_err(|e| m.error(e))?;
        if !t_fps.contains(&ofp) {
            let part = format!("successor of p(s) has no orbit-equivalent counterpart in Next(s) (action {})", m.action_names[*a as usize]);
            return Ok(Some(Mismatch { part, image: ps, edge: Some(Edge::ExtraSuccessor(u.clone())) }));
        }
    }
    Ok(None)
}

/// Orbit-simulation counterpart of [`compare_state`].
pub(super) fn compare_state_orbit(
    m: &InterpModel,
    canon: &InterpModel,
    s: &State,
    perms: &[Perm],
    edges: usize,
) -> Result<Option<(String, Mismatch)>, ModelError> {
    let ts = successors(m, s, edges)?;
    for p in perms {
        if let Some(d) = compare_orbit(m, canon, s, &ts, &symmetry::FastPerm::new(p), s.level <= 1, edges)? {
            return Ok(Some((label(p), d)));
        }
    }
    Ok(None)
}

enum CrossCheckMode<'a> {
    Pointwise { layouts: SymLayoutRef<'a>, tau_count: usize },
    Orbit { canon: &'a InterpModel },
}

fn run_cross_check(target: &InterpModel, perms: Vec<Perm>, mode: CrossCheckMode<'_>, bounds: &Bounds) -> Result<Report, ModelError> {
    struct CrossCheckVisitor<'a> {
        started: std::time::Instant,
        mode: CrossCheckMode<'a>,
        perms: Vec<Perm>,
        fast: Vec<symmetry::FastPerm>,
        bounds: &'a Bounds,
        nodes: Vec<Node>,
        report: Report,
    }

    impl BfsVisitor for CrossCheckVisitor<'_> {
        fn on_candidate(
            &mut self,
            m: &InterpModel,
            parent: Option<(usize, &State, u32)>,
            s: &State,
            seen: &HashSet<u64>,
        ) -> Result<Admit, ModelError> {
            match parent {
                None => {
                    if seen.contains(&s.fp) {
                        return Ok(Admit::Skip);
                    }
                    if seen.len() >= self.bounds.states {
                        self.report.limited = true;
                        return Ok(Admit::StopEnum);
                    }
                    Ok(Admit::Enqueue)
                }
                Some((_, p, _)) => {
                    if !probe::state_admitted(m, Some(p), s)? || seen.contains(&s.fp) {
                        return Ok(Admit::Skip);
                    }
                    if p.level > self.bounds.depth || seen.len() >= self.bounds.states {
                        self.report.limited = true;
                        return Ok(Admit::Skip);
                    }
                    Ok(Admit::Enqueue)
                }
            }
        }

        fn on_enqueued(&mut self, idx: usize, parent: Option<(usize, u32)>, s: &State) {
            debug_assert_eq!(idx, self.nodes.len());
            self.nodes.push(Node { state: s.clone(), parent: parent.map(|(p, _)| p), action: parent.map(|(_, a)| a) });
        }

        fn on_visit(&mut self, m: &InterpModel, idx: usize, s: &State, _depth: u32, _seen_count: usize) -> Result<Visit, ModelError> {
            self.report.checked += 1;
            self.report.depth = self.report.depth.max(s.level - 1);
            if self.bounds.time.is_some_and(|t| self.started.elapsed() >= t) {
                self.report.limited = true;
                return Ok(Visit::Stop);
            }
            let ts = successors(m, s, self.bounds.edges)?;
            let is_initial = self.nodes[idx].parent.is_none();
            for (p, f) in self.perms.iter().zip(&self.fast) {
                let mismatch = match self.mode {
                    CrossCheckMode::Pointwise { layouts, tau_count } => {
                        compare(m, s, &ts, f, layouts, is_initial, tau_count, self.bounds.edges)?
                    }
                    CrossCheckMode::Orbit { canon } => compare_orbit(m, canon, s, &ts, f, is_initial, self.bounds.edges)?,
                };
                if let Some(d) = mismatch {
                    self.report.witness = Some(witness(&self.nodes, idx, p, d.image, d.part, d.edge));
                    return Ok(Visit::Stop);
                }
            }
            if m.constraint(s)? {
                Ok(Visit::ExpandGiven(ts))
            } else {
                Ok(Visit::Skip)
            }
        }
    }

    let fast: Vec<_> = perms.iter().map(symmetry::FastPerm::new).collect();
    let report = Report { checked: 0, permutations: perms.len(), depth: 0, limited: false, witness: None };
    let mut visitor = CrossCheckVisitor { started: std::time::Instant::now(), mode, perms, fast, bounds, nodes: Vec::new(), report };
    probe::bfs(target, FpMode::Plain, &mut visitor)?;
    Ok(visitor.report)
}

/// Bounded orbit-simulation cross-check for `GeneratedFreshAllocSymmetry`
/// groups/subgroups (including omitting reconstructible tuple `VIEW`s).
pub(crate) fn check_orbit_perms(model: &InterpModel, perms: Vec<Perm>, bounds: &Bounds) -> Result<Report, ModelError> {
    if bounds.states == 0 || bounds.edges == 0 {
        return Err(ModelError::new("symmetry limits must be positive"));
    }
    let mut canon = model.clone();
    canon.apply_symmetry(perms.clone()).map_err(|e| model.error(e))?;
    if matches!(canon.classify_view(), crate::model::ViewKind::OmittingTuple(_)) {
        canon.install_view_projection();
    }
    run_cross_check(model, perms, CrossCheckMode::Orbit { canon: &canon }, bounds)
}

/// `compare` of state `s` with its image under each permutation of `perms`
/// (`m` unreduced): the label of the first permutation that differs, and how.
pub(super) fn compare_state(
    m: &InterpModel,
    s: &State,
    perms: &[Perm],
    layouts: SymLayoutRef<'_>,
    tau_count: usize,
    edges: usize,
) -> Result<Option<(String, Mismatch)>, ModelError> {
    let ts = successors(m, s, edges)?;
    for p in perms {
        if let Some(d) = compare(m, s, &ts, &symmetry::FastPerm::new(p), layouts, s.level <= 1, tau_count, edges)? {
            return Ok(Some((label(p), d)));
        }
    }
    Ok(None)
}

/// Explore at most `states` unreduced states, checking every selected
/// permutation at each state. Successor comparisons always use complete
/// sets; an edge cap stops the check with an explicit incomplete error.
pub fn check(model: &InterpModel, bounds: &Bounds) -> Result<Report, ModelError> {
    if bounds.states == 0 || bounds.permutations == 0 || bounds.edges == 0 {
        return Err(ModelError::new("symmetry limits must be positive"));
    }
    let perms = permutations(model, bounds.permutations).map_err(|e| model.error(e))?;
    check_perms(model, perms, bounds)
}

/// `check` of the given permutations (generators of a group) instead of
/// the declared SYMMETRY.
pub fn check_perms(model: &InterpModel, perms: Vec<Perm>, bounds: &Bounds) -> Result<Report, ModelError> {
    check_perms_with_spec(model, perms, SymLayoutRef::default(), bounds)
}

/// Like [`check_perms`], using position-directed `ScalarsetLayout`s when `Int`
/// scalarsets are present. Runs under [`probe::ProbeScope`] so probing leaves
/// `ip.composed_states`, `ip.init_rejected`, and `-stats` counters unchanged.
pub fn check_perms_with_layout(
    model: &InterpModel,
    perms: Vec<Perm>,
    layouts: Option<&[ScalarsetLayout]>,
    bounds: &Bounds,
) -> Result<Report, ModelError> {
    check_perms_with_spec(model, perms, SymLayoutRef::from_var_layouts(layouts), bounds)
}

/// Like [`check_perms`], accepting both per-variable layouts and an optional
/// explicit transformed `VIEW` layout via [`SymLayoutRef`].
pub fn check_perms_with_spec(
    model: &InterpModel,
    perms: Vec<Perm>,
    layouts: SymLayoutRef<'_>,
    bounds: &Bounds,
) -> Result<Report, ModelError> {
    if bounds.states == 0 || bounds.edges == 0 {
        return Err(ModelError::new("symmetry limits must be positive"));
    }
    let tau_count = model.tau_action_count;
    let unprioritized = (tau_count > 0).then(|| InterpModel { tau_action_count: 0, ..model.clone() });
    let target = unprioritized.as_ref().unwrap_or(model);
    run_cross_check(target, perms, CrossCheckMode::Pointwise { layouts, tau_count }, bounds)
}

/// Explore at most `bounds.states` admitted states (filtered by state and
/// action constraints) and report, per generator group, whether any
/// generator in that group moves an admitted state, using per-group
/// position-directed layouts when `Int` scalarsets are present. Every group
/// is checked against the exact same bounded sample of admitted states.
///
/// This is the profitability probe of automatic symmetry: a proven group
/// that fixes every admitted state it reaches reduces nothing, and it must
/// not displace a group that does reduce. The answer is evidence, not a
/// proof; leaving a symmetry unapplied is always sound. Runs under
/// [`probe::ProbeScope`] so probing leaves `ip.composed_states`,
/// `ip.init_rejected`, and `-stats` counters unchanged.
pub fn probe_movement_with_layout(
    model: &InterpModel,
    groups: &[Vec<Perm>],
    group_layouts: Option<&[Option<&[ScalarsetLayout]>]>,
    bounds: &Bounds,
) -> Result<Vec<bool>, ModelError> {
    if bounds.states == 0 || bounds.edges == 0 {
        return Err(ModelError::new("symmetry limits must be positive"));
    }
    if groups.is_empty() {
        return Ok(Vec::new());
    }

    struct MovementVisitor<'a> {
        started: std::time::Instant,
        fast: Vec<Vec<symmetry::FastPerm>>,
        group_layouts: Option<&'a [Option<&'a [ScalarsetLayout]>]>,
        bounds: &'a Bounds,
        moved: Vec<bool>,
        edge_count: usize,
    }

    impl MovementVisitor<'_> {
        fn time_exceeded(&self) -> bool {
            self.bounds.time.is_some_and(|t| self.started.elapsed() >= t)
        }
    }

    impl BfsVisitor for MovementVisitor<'_> {
        fn on_candidate(
            &mut self,
            m: &InterpModel,
            parent: Option<(usize, &State, u32)>,
            s: &State,
            seen: &HashSet<u64>,
        ) -> Result<Admit, ModelError> {
            match parent {
                None => {
                    if self.time_exceeded() {
                        return Ok(Admit::StopEnum);
                    }
                    if !m.constraint(s)? || seen.contains(&s.fp) {
                        return Ok(Admit::Skip);
                    }
                }
                Some((_, p, _)) => {
                    if self.edge_count >= self.bounds.edges || self.time_exceeded() {
                        return Ok(Admit::StopEnum);
                    }
                    self.edge_count += 1;
                    if seen.contains(&s.fp) || !probe::state_admitted(m, Some(p), s)? {
                        return Ok(Admit::Skip);
                    }
                }
            }
            if seen.len() + 1 >= self.bounds.states {
                Ok(Admit::EnqueueStopEnum)
            } else {
                Ok(Admit::Enqueue)
            }
        }

        fn on_visit(&mut self, _m: &InterpModel, idx: usize, s: &State, _depth: u32, seen_count: usize) -> Result<Visit, ModelError> {
            if idx > 0 && self.time_exceeded() {
                return Ok(Visit::Stop);
            }
            for (i, gens) in self.fast.iter().enumerate() {
                if self.moved[i] {
                    continue;
                }
                let ls = self.group_layouts.and_then(|gl| gl.get(i).copied().flatten());
                for f in gens {
                    if moves_state(s, f, ls)? {
                        self.moved[i] = true;
                        break;
                    }
                }
            }
            if self.moved.iter().all(|&m| m) {
                return Ok(Visit::Stop);
            }
            if s.level <= self.bounds.depth && seen_count < self.bounds.states {
                self.edge_count = 0;
                Ok(Visit::Expand)
            } else {
                Ok(Visit::Skip)
            }
        }
    }

    let fast: Vec<Vec<_>> = groups.iter().map(|gs| gs.iter().map(symmetry::FastPerm::new).collect()).collect();
    let moved = vec![false; fast.len()];
    let mut visitor = MovementVisitor { started: std::time::Instant::now(), fast, group_layouts, bounds, moved, edge_count: 0 };
    probe::bfs(model, FpMode::Plain, &mut visitor)?;
    Ok(visitor.moved)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn load(spec: &str, cfg: &str) -> InterpModel {
        let dir = tlx_testkit::TempDir::with_spec("symcheck-temporal", spec, cfg);
        let prog = tlx_sema::Program::load(&dir.join("Spec.tla"), &[]).unwrap();
        let ip = Interp::new(prog, tlx_front::cfg::parse_cfg(cfg).unwrap()).unwrap();
        InterpModel::new(ip).unwrap()
    }

    fn p1_p2_swap() -> Vec<Perm> {
        let mv = |s: &str| tlx_value::SymAtom::Model(tlx_value::Sym::new(s));
        vec![HashMap::from([
            (mv("p1"), Value::ModelValue(tlx_value::Sym::new("p2"))),
            (mv("p2"), Value::ModelValue(tlx_value::Sym::new("p1"))),
        ])]
    }

    #[test]
    fn detects_asymmetric_temporal_state_and_action_atoms() {
        let base = r#"---- MODULE Spec ----
EXTENDS Naturals
CONSTANTS Proc, p1
VARIABLE pc
Init == pc = [p \in Proc |-> 0]
Step(p) == pc[p] = 0 /\ pc' = [pc EXCEPT ![p] = 1]
Next == (\E p \in Proc : Step(p)) \/ UNCHANGED pc
SymLive == []<>(\E p \in Proc : pc[p] = 1)
AsymState == []<>(pc[p1] = 1)
AsymAction == []<>(<<Step(p1)>>_pc)
====
"#;
        let cfg = |prop: &str| {
            format!("CONSTANTS\n  Proc = {{p1, p2}}\n  p1 = p1\nINIT Init\nNEXT Next\nPROPERTY {prop}\nCHECK_DEADLOCK FALSE\n")
        };

        let sym = load(base, &cfg("SymLive"));
        let r = check_perms(&sym, p1_p2_swap(), &Bounds::default()).unwrap();
        assert!(r.witness.is_none(), "symmetric temporal property must pass symcheck");

        let asym_state = load(base, &cfg("AsymState"));
        let r = check_perms(&asym_state, p1_p2_swap(), &Bounds::default()).unwrap();
        let w = r.witness.expect("asymmetric temporal state atom must be flagged");
        assert!(w.part.contains("temporal state atom"), "{}", w.part);

        let asym_act = load(base, &cfg("AsymAction"));
        let r = check_perms(&asym_act, p1_p2_swap(), &Bounds::default()).unwrap();
        let w = r.witness.expect("asymmetric temporal action atom must be flagged");
        assert!(w.part.contains("temporal action atom"), "{}", w.part);
    }

    #[test]
    fn detects_asymmetric_tau_prioritization_claim() {
        let spec = r#"---- MODULE Spec ----
EXTENDS Naturals
CONSTANTS Proc
VARIABLES pc, shared
Init == pc = [p \in Proc |-> "prep"] /\ shared = 0
Prep(p) == pc[p] = "prep" /\ pc' = [pc EXCEPT ![p] = "ready"] /\ UNCHANGED shared
Commit(p) == pc[p] = "ready" /\ shared' = (shared + 1) % 2 /\ pc' = [pc EXCEPT ![p] = "prep"]
Next == \E p \in Proc : Prep(p) \/ Commit(p)
Inv == shared < 2
====
"#;
        let cfg = "CONSTANTS\n  Proc = {p1, p2}\nINIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";
        let mut model = load(spec, cfg);
        assert!(model.apply_confluence().is_some(), "expected tau-confluence to install 2 Prep actions");
        assert_eq!(model.tau_action_count, 2);

        // Symmetric tau set (`tau_action_count = 2`) passes symcheck cleanly.
        let ok = check_perms_with_layout(&model, p1_p2_swap(), None, &Bounds::default()).unwrap();
        assert!(ok.witness.is_none(), "symmetric tau set must pass symcheck: {:?}", ok.witness.map(|w| w.part));

        // Artificially forcing an asymmetric tau prefix (`tau_action_count = 1`) must be caught.
        model.tau_action_count = 1;
        let bad = check_perms_with_layout(&model, p1_p2_swap(), None, &Bounds::default()).unwrap();
        let w = bad.witness.expect("asymmetric tau_count = 1 must be caught by symcheck");
        assert!(w.part.contains("prioritized tau successor"), "unexpected witness: {}", w.part);
    }

    #[test]
    fn check_perms_with_spec_validates_transformed_int_key_view_layout_and_plain_override() {
        let int_swap = vec![HashMap::from([(tlx_value::SymAtom::Int(1), Value::Int(2)), (tlx_value::SymAtom::Int(2), Value::Int(1))])];
        let var_layouts = vec![
            ScalarsetLayout::Func { dom: Box::new(ScalarsetLayout::IntKey), range: Box::new(ScalarsetLayout::Plain) },
            ScalarsetLayout::Plain,
        ];
        let rec_view_layout = ScalarsetLayout::Record(Box::from([
            (tlx_value::Sym::new("count"), ScalarsetLayout::Plain),
            (
                tlx_value::Sym::new("m"),
                ScalarsetLayout::Func { dom: Box::new(ScalarsetLayout::IntKey), range: Box::new(ScalarsetLayout::Plain) },
            ),
        ]))
        .normalize();

        let spec = r#"---- MODULE Spec ----
EXTENDS Naturals
CONSTANTS P
VARIABLES x, tag
Init == x \in [P -> {0, 1}] /\ tag \in {1, 2}
Next == (\E p \in P : x' = [x EXCEPT ![p] = 1 - x[p]] /\ UNCHANGED tag) \/ UNCHANGED <<x, tag>>
GoodRecView == [count |-> tag, m |-> x]
BadRecView == [count |-> x[1], m |-> x]
PlainSummaryView == IF x[1] = x[2] THEN 1 ELSE 2
====
"#;
        let cfg = |view: &str| format!("CONSTANTS\n  P = {{1, 2}}\nINIT Init\nNEXT Next\nVIEW {view}\nCHECK_DEADLOCK FALSE\n");

        // 1. Equivariant transformed record VIEW passes with explicit `view_layout`,
        //    and fails when `view_layout` is omitted (Plain fallback cannot match `p(x)`).
        let good = load(spec, &cfg("GoodRecView"));
        let with_vl = SymLayoutRef { var_layouts: Some(&var_layouts), view_layout: Some(&rec_view_layout) };
        let ok = check_perms_with_spec(&good, int_swap.clone(), with_vl, &Bounds::default()).unwrap();
        assert!(ok.witness.is_none(), "equivariant transformed VIEW with view_layout must pass: {:?}", ok.witness.map(|w| w.part));

        let without_vl = SymLayoutRef::from_var_layouts(Some(&var_layouts));
        let missing = check_perms_with_spec(&good, int_swap.clone(), without_vl, &Bounds::default()).unwrap();
        let w = missing.witness.expect("omitting view_layout on IntKey record VIEW must produce mismatch witness");
        assert!(w.part.contains("VIEW"), "unexpected witness: {}", w.part);

        // 2. Non-equivariant transformed record VIEW (`count |-> x[1]`) is caught even with `view_layout`.
        let bad = load(spec, &cfg("BadRecView"));
        let caught = check_perms_with_spec(&bad, int_swap.clone(), with_vl, &Bounds::default()).unwrap();
        let w_bad = caught.witness.expect("asymmetric transformed VIEW must be caught");
        assert!(w_bad.part.contains("VIEW"), "unexpected witness: {}", w_bad.part);

        // 3. Explicit `Some(Plain)` `view_layout` validates a plain-Int symmetric summary VIEW
        //    without permuting its integer result `1 <-> 2`.
        let plain_summary = load(spec, &cfg("PlainSummaryView"));
        let plain_vl = SymLayoutRef { var_layouts: Some(&var_layouts), view_layout: Some(&ScalarsetLayout::Plain) };
        let ok_plain = check_perms_with_spec(&plain_summary, int_swap, plain_vl, &Bounds::default()).unwrap();
        assert!(ok_plain.witness.is_none(), "Some(Plain) view_layout must pass symcheck: {:?}", ok_plain.witness.map(|w| w.part));
    }
}
