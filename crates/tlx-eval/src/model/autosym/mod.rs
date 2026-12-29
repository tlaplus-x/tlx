//! Automatic symmetry (docs/reductions.md §2.2): the sets of model
//! values the cfg binds to constants (candidates), a static proof of which
//! permutations of them are automorphisms of the checked state graph
//! (`analyze`: a scalarset analysis), and the resulting group.
//!
//! A candidate is a constant whose cfg value is a set of at least two
//! model values (`RM = {r1, r2, r3}`, or `RM <- Def` with a constant
//! definition of such a set). A transposition of two of its elements is
//! admitted when it maps every constant value the checked parts read to
//! itself (`Leader = r1` pins r1); the admitted transpositions generate
//! the group, a product of the full permutation groups of classes of
//! elements. A candidate is proven when no breaker applies to its
//! elements. The proof covers safety checking only: initial states,
//! successors, invariants, constraints, action constraints, action
//! properties and deadlock.

mod analyze;
mod augment;
pub(crate) mod aut;
mod driver;
mod product;
mod shape;
mod subgroup;

pub use aut::{SubgroupResult, MAX_SUBGROUP_ORDER, MAX_UNIVERSE};
pub use driver::{apply_reductions, Applied, CrossCheckFailure, ReductionKind, ReductionOptions, ReductionOutcome, ReductionReport};

use std::collections::{BTreeSet, HashMap, HashSet};
use std::fmt::Write as _;
use std::sync::Arc;
use std::time::{Duration, Instant};

use tlx_front::cfg::ConstBinding;
use tlx_sema::hir::*;
use tlx_sema::optimize::{SymGroup, SymGroupKind};
use tlx_value::{ops, SymAtom, Value};

use super::{behavior, Behavior, InterpModel};
use crate::env::Env;
use crate::interp::{ConstVal, Interp};
use shape::Mask;

/// A constant or 0-ary constant-level definition bound to a scalarset.
#[derive(Clone, Debug)]
pub struct Candidate {
    /// The constant or definition's name.
    pub name: String,
    /// Its elements, in TLC's value order.
    pub elems: Vec<Value>,
    /// Root definition id when discovered from a module-defined 0-ary
    /// constant integer interval/set (`None` for `.cfg` value bindings).
    pub def_id: Option<DefId>,
}

/// What the analysis concluded about a candidate.
#[derive(Clone, Debug)]
pub enum Verdict {
    /// The cfg's SYMMETRY already permutes its elements.
    Declared,
    /// Its elements never occur in a state (nothing to reduce).
    Unused,
    /// Not provable: `what` at `at` may depend on which element a value
    /// contains.
    Rejected { what: String, at: String },
    /// Provable: every permutation of each class (of at least two
    /// elements) is an automorphism. Fewer classes than the whole set when
    /// constants (`pinned_by`) single out elements.
    Proven { classes: Vec<Vec<Value>>, pinned_by: Vec<String> },
    /// Provable only for the identity: constants (`pinned_by`) single out
    /// every element.
    Pinned { pinned_by: Vec<String> },
}

#[derive(Clone, Debug)]
pub struct SetResult {
    pub candidate: Candidate,
    pub verdict: Verdict,
    /// When `verdict` is `Rejected { what: "CHOOSE", .. }` and no other
    /// breaker applied to this candidate, the verdict that atom partitioning
    /// produces if the `CHOOSE` expressions are separately certified.
    pub choose_verdict: Option<Verdict>,
}

/// The result of the analysis.
#[derive(Clone, Debug, Default)]
pub struct Analysis {
    pub sets: Vec<SetResult>,
    /// Non-trivial constant-stabilizing subgroup components (coupled multi-sort
    /// or cyclic/dihedral ring automorphisms) deduced by `aut::deduce_subgroups`,
    /// disjoint from every full-symmetric candidate in `sets`.
    pub subgroups: Vec<SubgroupResult>,
    /// Builtins whose results or side effects depend on the states explored
    /// (`Print at Spec.tla:10:3`): no count-changing reduction applies.
    pub effects: Vec<String>,
    /// The analysis gave up (the spec is too large for it): nothing is
    /// proven.
    pub incomplete: bool,
    /// If the declared `.cfg` `SYMMETRY` factors failed static equivariance
    /// checking (a breaker or pinned constant), the reason why they cannot be
    /// certified.
    pub(super) declared_broken: Option<String>,
    /// The candidates treated as proven by `force`.
    pub forced: Vec<String>,
    pub elapsed: Duration,
}

/// `file:line:col` of `sp`.
fn location(ip: &Interp, sp: Span) -> String {
    let path = &ip.prog.file(sp.file).path;
    let file = path.file_name().map_or_else(|| path.display().to_string(), |f| f.to_string_lossy().to_string());
    format!("{file}:{}:{}", sp.line, sp.col)
}

/// The elements of `v` if it is a homogeneous set of at least two model values
/// of the same model-value type, at least two strings, at least two `i32`
/// integers, or a small `i32` integer interval `lo..hi` (`2..=MAX_KEYS`).
fn scalarset_elems(v: &Value) -> Option<Vec<Value>> {
    match v {
        Value::Interval(lo, hi) => {
            let lo32 = i32::try_from(*lo).ok()?;
            let hi32 = i32::try_from(*hi).ok()?;
            if lo32 > hi32 {
                return None;
            }
            let len = i128::from(hi32) - i128::from(lo32) + 1;
            if !(2..=product::MAX_KEYS as i128).contains(&len) {
                return None;
            }
            Some((lo32..=hi32).map(|n| Value::Int(i64::from(n))).collect())
        }
        Value::Set(es) => {
            if es.len() < 2 {
                return None;
            }
            match &es[0] {
                Value::ModelValue(first) => {
                    let ty = first.model_value_type();
                    es.iter().all(|e| matches!(e, Value::ModelValue(m) if m.model_value_type() == ty)).then(|| es.to_vec())
                }
                Value::Str(_) => es.iter().all(|e| matches!(e, Value::Str(_))).then(|| es.to_vec()),
                Value::Int(_) => es.iter().all(|e| matches!(e, Value::Int(n) if i32::try_from(*n).is_ok())).then(|| es.to_vec()),
                _ => None,
            }
        }
        _ => None,
    }
}

/// Convert a non-empty homogeneous slice of `SymAtom` keys to a typed `SymGroup`.
pub fn sym_group_from_atoms(keys: &[SymAtom]) -> Option<SymGroup> {
    let first = *keys.first()?;
    let kind = match first {
        SymAtom::Model(_) => SymGroupKind::Model,
        SymAtom::Str(_) => SymGroupKind::Str,
        SymAtom::Int(_) => SymGroupKind::Int,
    };
    if !keys.iter().all(|k| {
        matches!(
            (first, *k),
            (SymAtom::Model(_), SymAtom::Model(_)) | (SymAtom::Str(_), SymAtom::Str(_)) | (SymAtom::Int(_), SymAtom::Int(_))
        )
    }) {
        return None;
    }
    Some(SymGroup { kind, keys: keys.iter().map(|m| m.label()).collect(), source_def: None })
}

/// Like [`sym_group_from_atoms`], attaching `source_def` when `cand` is backed
/// by a module-defined 0-ary `Int` constant definition.
pub(super) fn sym_group_from_candidate(ip: &Interp, cand: &Candidate, keys: &[SymAtom]) -> Option<SymGroup> {
    let mut g = sym_group_from_atoms(keys)?;
    if g.kind == SymGroupKind::Int {
        if let Some(d) = cand.def_id {
            g.source_def = Some(ip.prog.defs[d.idx()].name.to_string());
        }
    }
    Some(g)
}

/// The value the cfg gives the root constant or definition `name`, together
/// with the backing root `DefId` when substituted to an integer interval def.
fn cfg_bound_value(ip: &Arc<Interp>, name: &str) -> Option<(Value, Option<DefId>)> {
    if let Some(c) = ip.prog.consts.iter().position(|c| &*c.name == name && c.arity == 0) {
        return match &ip.consts[c] {
            Some(ConstVal::Value(v)) => Some((v.clone(), None)),
            Some(ConstVal::Def(d)) => {
                let d = ip.redirect_def(*d);
                if let Some(v) = ip.def_value.get(&d) {
                    return Some((v.clone(), None));
                }
                if !ip.is_const_def(d) {
                    return None;
                }
                let span = ip.prog.defs[d.idx()].span;
                let e = Expr::new(ExprKind::Apply { op: OpRef::Def(d), args: Vec::new() }, span);
                let v = ip.eval_pure_bounded(&e, &Env::default(), Interp::CONST_FOLD_EVAL_FUEL).ok()?;
                let src_def = matches!(v, Value::Interval(..)).then_some(d);
                Some((v, src_def))
            }
            _ => None,
        };
    }
    let d = ip.root_def(name)?;
    ip.def_value.get(&d).cloned().map(|v| (v, None))
}

/// The candidates, in the order the cfg binds them.
pub fn candidates(ip: &Arc<Interp>) -> Vec<Candidate> {
    let mut out: Vec<Candidate> = Vec::new();
    for b in &ip.cfg.constants {
        let name = match b {
            ConstBinding::Value { name, module: None, .. } | ConstBinding::Subst { name, module: None, .. } => name,
            _ => continue,
        };
        if out.iter().any(|c| &c.name == name) {
            continue;
        }
        if let Some((val, def_id)) = cfg_bound_value(ip, name) {
            if let Some(elems) = scalarset_elems(&val) {
                out.push(Candidate { name: name.clone(), elems, def_id });
            }
        }
    }
    out
}

/// Collect all `DefId`s and `ConstId`s syntactically referenced (transitively)
/// from `parts`.
fn collect_referenced_symbols(ip: &Interp, parts: &[Expr]) -> (Vec<DefId>, HashSet<ConstId>) {
    let mut seen_defs: HashSet<DefId> = HashSet::new();
    let mut seen_consts: HashSet<ConstId> = HashSet::new();
    let mut expr_stack: Vec<Expr> = parts.to_vec();
    let push_def = |d: DefId, seen: &mut HashSet<DefId>, stack: &mut Vec<Expr>| {
        let d = ip.redirect_def(d);
        if !seen.insert(d) || ip.def_value.contains_key(&d) {
            return;
        }
        match &ip.prog.defs[d.idx()].kind {
            DefKind::Op(body) => stack.push(body.clone()),
            DefKind::Fn { bounds, body } => {
                for b in bounds {
                    stack.push(b.set.clone());
                }
                stack.push(body.clone());
            }
            DefKind::Pending => {}
        }
    };
    while let Some(e) = expr_stack.pop() {
        match &*e.kind {
            ExprKind::Apply { op, .. } | ExprKind::OpArg(op) => match op {
                OpRef::Def(d) => push_def(*d, &mut seen_defs, &mut expr_stack),
                OpRef::Builtin(b) => {
                    if let Some(d) = ip.builtin_override(*b) {
                        push_def(d, &mut seen_defs, &mut expr_stack);
                    }
                }
                OpRef::Const(c) => {
                    seen_consts.insert(*c);
                    match &ip.consts[c.idx()] {
                        Some(ConstVal::Def(d)) | Some(ConstVal::Op(OpRef::Def(d))) => push_def(*d, &mut seen_defs, &mut expr_stack),
                        _ => {}
                    }
                }
                OpRef::Param(_) => {}
            },
            ExprKind::Builtin { op, .. } => {
                if let Some(d) = ip.builtin_override(*op) {
                    push_def(d, &mut seen_defs, &mut expr_stack);
                }
            }
            ExprKind::Const(c) => {
                seen_consts.insert(*c);
                match &ip.consts[c.idx()] {
                    Some(ConstVal::Def(d)) | Some(ConstVal::Op(OpRef::Def(d))) => push_def(*d, &mut seen_defs, &mut expr_stack),
                    _ => {}
                }
            }
            ExprKind::Let { defs, .. } => {
                for &d in defs {
                    push_def(d, &mut seen_defs, &mut expr_stack);
                }
            }
            _ => {}
        }
        tlx_sema::visit::children(&e, &mut |child| expr_stack.push(child.clone()));
    }
    let mut out: Vec<DefId> = seen_defs.into_iter().collect();
    out.sort_unstable();
    (out, seen_consts)
}

/// Whether the body of `d` transitively references any `Int` scalarset candidate
/// (`DefId`-backed or `.cfg`-bound `ConstId`).
pub(super) fn def_uses_int_cand(
    ip: &Interp,
    d: DefId,
    int_def_cands: &HashMap<DefId, (shape::Mask, Vec<Value>)>,
    int_const_cands: &HashSet<ConstId>,
) -> bool {
    let roots: Vec<Expr> = match &ip.prog.defs[d.idx()].kind {
        DefKind::Op(body) => vec![body.clone()],
        DefKind::Fn { bounds, body } => bounds.iter().map(|b| b.set.clone()).chain(std::iter::once(body.clone())).collect(),
        DefKind::Pending => return false,
    };
    let (defs, consts) = collect_referenced_symbols(ip, &roots);
    defs.iter().any(|id| int_def_cands.contains_key(id)) || consts.iter().any(|c| int_const_cands.contains(c))
}

/// All `.cfg` candidates plus module-defined 0-ary `Int` interval/set
/// definitions referenced by `parts`, skipping exact duplicates and overlapping
/// integer sets to preserve disjointness across `Int` candidates.
fn model_candidates(ip: &Arc<Interp>, parts: &[Expr]) -> Vec<Candidate> {
    let mut out = candidates(ip);
    let mut seen_names: HashSet<String> = out.iter().map(|c| c.name.clone()).collect();
    let mut used_ints: HashSet<i32> = HashSet::new();
    for c in &out {
        for e in &c.elems {
            if let Value::Int(n) = e {
                if let Ok(k) = i32::try_from(*n) {
                    used_ints.insert(k);
                }
            }
        }
    }
    let (referenced_defs, _) = collect_referenced_symbols(ip, parts);
    for d in referenced_defs {
        if d != ip.redirect_def(d) || ip.def_value.contains_key(&d) || ip.prog.def_is_let(d) {
            continue;
        }
        let def = &ip.prog.defs[d.idx()];
        if !def.params.is_empty()
            || def.builtin.is_some()
            || !matches!(def.kind, DefKind::Op(_))
            || ip.prog.file(def.span.file).origin != tlx_sema::ModuleOrigin::User
            || seen_names.contains(def.name.as_ref())
            || ip.prog.lookup_resolved_root(&def.name) != Some(RootSymbol::Def(d))
            || !ip.is_const_def(d)
        {
            continue;
        }
        let call = Expr::new(ExprKind::Apply { op: OpRef::Def(d), args: Vec::new() }, def.span);
        let Some(val) = ip.eval_pure_bounded(&call, &Env::default(), Interp::CONST_FOLD_EVAL_FUEL).ok() else {
            continue;
        };
        let is_bounded_int_set = match &val {
            Value::Interval(..) => true,
            Value::Set(es) => (2..=product::MAX_KEYS).contains(&es.len()) && es.iter().all(|e| matches!(e, Value::Int(_))),
            _ => false,
        };
        if !is_bounded_int_set {
            continue;
        }
        let Some(elems) = scalarset_elems(&val) else { continue };
        let ints: Vec<i32> = match elems
            .iter()
            .map(|e| match e {
                Value::Int(n) => i32::try_from(*n).ok(),
                _ => None,
            })
            .collect()
        {
            Some(ks) => ks,
            None => continue,
        };
        if ints.iter().any(|k| used_ints.contains(k)) {
            continue;
        }
        used_ints.extend(ints);
        seen_names.insert(def.name.to_string());
        out.push(Candidate { name: def.name.to_string(), elems, def_id: Some(d) });
    }
    out
}

/// The model values the declared SYMMETRY moves.
fn declared_support(model: &InterpModel) -> HashSet<SymAtom> {
    let mut out = model.group.moved_syms();
    if !out.is_empty() {
        return out;
    }
    let Some(name) = &model.ip.cfg.symmetry else { return out };
    let Ok(e) = super::def_ref(&model.ip, name) else { return out };
    let Ok(set) = model.ip.eval_pure_bounded(&e, &Env::default(), Interp::CONST_FOLD_EVAL_FUEL) else { return out };
    let _ = ops::for_each_element(&set, &mut |f| {
        if let Ok(keys) = ops::enumerate_normalized(&ops::domain(&f)?) {
            for k in keys {
                if let (Some(atom), Ok(img)) = (SymAtom::from_value(&k), ops::apply(&f, &k)) {
                    if img != k {
                        out.insert(atom);
                    }
                }
            }
        }
        Ok(out.len() < 100_000)
    });
    out
}

/// The expressions the model checks evaluate (safety checks plus reified
/// temporal atoms and fairness obligations when liveness is checked).
/// Returns `(parts, reify_failed)`: `reify_failed` is `true` if a temporal
/// atom's environment could not be closed into pure HIR.
fn checked_parts(model: &InterpModel) -> (Vec<Expr>, bool) {
    let ip = &model.ip;
    let mut out = vec![model.init.clone()];
    if let Ok(Behavior::Full { next, .. }) = behavior(ip, &ip.cfg) {
        out.push(next);
    }
    out.extend(model.invariants.iter().cloned());
    out.extend(model.constraints.iter().cloned());
    out.extend(model.action_constraints.iter().cloned());
    out.extend(model.action_props.iter().cloned());
    out.extend(model.init_props.iter().map(|(_, e)| e.clone()));
    let refer = |d: DefId| Expr::new(ExprKind::Apply { op: OpRef::Def(d), args: Vec::new() }, ip.prog.defs[d.idx()].span);
    out.extend(model.possible.iter().map(|p| refer(p.def)));
    out.extend(model.postconditions.iter().map(|(_, d)| refer(*d)));
    let mut reify_failed = false;
    if !model.live.is_empty() {
        match model.live.reify_temporal(ip) {
            Some(reified) => out.extend(reified.all_exprs().cloned()),
            None => reify_failed = true,
        }
    }
    (out, reify_failed)
}

#[derive(Clone, Copy)]
enum EffectPolicy {
    /// Runtime-history/volatile effects (`TLCExt!Trace`, non-`"level"`/`"config"`
    /// `TLCGet`, `TLCSet`, randomness, external I/O), excluding `Print`/`PrintT`
    /// (suppressed deterministically by `Interp::without_effects`). Optionally
    /// counts `TLCGet("level")`.
    Volatile { include_level: bool },
    /// Any exploration-order-dependent or stateful effect, including `Print`,
    /// `PrintT`, and `TLCGet("level")`.
    OrderSensitive,
}

fn has_effects_under_policy(model: &InterpModel, entries: &[Expr], policy: EffectPolicy) -> bool {
    if entries.is_empty() {
        return false;
    }
    let mask_of = |_: SymAtom| 0;
    let empty_defs = HashMap::new();
    let empty_consts = HashSet::new();
    let mut an = analyze::Analyzer::new(&model.ip, &mask_of, 0, 0, &[], &[], &empty_defs, &empty_consts);
    an.run(entries);
    if an.overflow {
        return true;
    }
    match policy {
        EffectPolicy::Volatile { include_level } => {
            (include_level && an.uses_level) || an.effects.iter().any(|e| !matches!(e.what.as_str(), "Print" | "PrintT"))
        }
        EffectPolicy::OrderSensitive => an.uses_level || !an.effects.is_empty(),
    }
}

/// Whether `entries` may evaluate a runtime-history/volatile operator
/// (`TLCExt!Trace`, non-`"level"`/`"config"` `TLCGet`, `TLCSet`,
/// randomness, or external I/O) or overflowed static effect analysis.
/// When `treat_level_as_volatile` is `true` (liveness lassos, where lasso
/// position `k + 1` need not equal BFS discovery depth), `TLCGet("level")` is
/// also treated as volatile. Pure output operators (`Print`, `PrintT`) are
/// excluded because `Interp::without_effects` suppresses their side effects
/// deterministically.
pub(super) fn has_volatile_effects(model: &InterpModel, entries: &[Expr], treat_level_as_volatile: bool) -> bool {
    has_effects_under_policy(model, entries, EffectPolicy::Volatile { include_level: treat_level_as_volatile })
}

/// Whether any checked expression in `model` (including `Init`, `Next`,
/// invariants, constraints, action constraints, properties, and `VIEW`)
/// transitively evaluates an exploration-order-dependent or stateful effect
/// (`TLCGet("level")`, `TLCGet`/`TLCSet`, `Print`/`PrintT`, randomness,
/// `Trace`, `JavaTime`, I/O), or overflows the interprocedural effect analysis.
pub(in crate::model) fn has_order_sensitive_effects(model: &InterpModel) -> bool {
    let (mut entries, reify_failed) = checked_parts(model);
    if reify_failed {
        return true;
    }
    if let Some(v) = model.view_expr() {
        entries.push(v.clone());
    }
    has_effects_under_policy(model, &entries, EffectPolicy::OrderSensitive)
}

/// Reuse the interprocedural effect analysis only after a coarse trace fails.
/// Trace itself has a reconstructed path; other effects can change generation,
/// admission or the terminal predicate when the stopped search is replayed.
pub(super) fn trace_replay_limit(model: &InterpModel) -> Option<&'static str> {
    let impure = |entries: &[Expr]| {
        let mask_of = |_: SymAtom| 0;
        let empty_defs = HashMap::new();
        let empty_consts = HashSet::new();
        let mut an = analyze::Analyzer::new(&model.ip, &mask_of, 0, 0, &[], &[], &empty_defs, &empty_consts);
        an.run(entries);
        (an.effects.iter().any(|e| e.what != "Trace"), an.overflow)
    };
    let view = model.view.is_some();
    let note = |part, entries: &[Expr]| {
        let (effects, overflow) = impure(entries);
        if overflow {
            Some("trace cannot be reconstructed: effect analysis of replayed predicates was incomplete")
        } else if effects {
            Some(match (view, part) {
                (true, 0) => "trace cannot be reconstructed: Next depends on run-time counters (TLCGet/TLCSet/Random) under VIEW",
                (false, 0) => "trace cannot be reconstructed: Next depends on run-time counters (TLCGet/TLCSet/Random) under SYMMETRY",
                (true, 1) => "trace cannot be reconstructed: Init depends on run-time counters (TLCGet/TLCSet/Random) under VIEW",
                (false, 1) => "trace cannot be reconstructed: Init depends on run-time counters (TLCGet/TLCSet/Random) under SYMMETRY",
                (true, _) => "trace cannot be reconstructed: a replayed predicate depends on run-time counters, registers, randomness or I/O under VIEW",
                (false, _) => "trace cannot be reconstructed: a replayed predicate depends on run-time counters, registers, randomness or I/O under SYMMETRY",
            })
        } else {
            None
        }
    };
    if let Ok(Behavior::Full { next, .. }) = behavior(&model.ip, &model.ip.cfg) {
        if let Some(reason) = note(0, &[next]) {
            return Some(reason);
        }
    }
    if let Some(reason) = note(1, std::slice::from_ref(&model.init)) {
        return Some(reason);
    }
    let (mut parts, _) = checked_parts(model);
    parts.extend(model.view.iter().cloned());
    note(2, &parts)
}

/// Analyze the candidates of `model`.
pub fn analyze(model: &InterpModel) -> Analysis {
    let started = Instant::now();
    let ip = &model.ip;
    let (parts, reify_failed) = if model.has_behavior {
        let (mut ps, rf) = checked_parts(model);
        if !rf {
            ps.extend(model.view.iter().cloned());
        }
        (ps, rf)
    } else {
        (Vec::new(), false)
    };
    let cands = ip.with_eval_fuel(Interp::PROBE_PASS_FUEL, || {
        if model.has_behavior && !reify_failed {
            model_candidates(ip, &parts)
        } else {
            candidates(ip)
        }
    });
    let declared = declared_support(model);
    let declared_factors: Vec<Vec<SymAtom>> =
        model.symmetry_factors().map_or_else(Vec::new, |fs| fs.into_iter().map(<[SymAtom]>::to_vec).collect());
    // (At most 64 bits in `Mask`: non-declared candidates first, then declared factors.)
    let analyzed: Vec<usize> = (0..cands.len()).filter(|&i| !cands[i].elems.iter().all(|e| is_declared(e, &declared))).take(64).collect();
    let check_declared = !declared_factors.is_empty() && analyzed.len() + declared_factors.len() <= 64;
    let mut masks: HashMap<SymAtom, Mask> = HashMap::new();
    let mut string_mask: Mask = 0;
    let mut int_mask: Mask = 0;
    let mut int_cands: Vec<(Mask, BTreeSet<i32>)> = Vec::new();
    let mut cfg_int_cands: Vec<(Mask, BTreeSet<i32>)> = Vec::new();
    let mut int_def_cands: HashMap<DefId, (Mask, Vec<Value>)> = HashMap::new();
    let mut int_const_cands: HashSet<ConstId> = HashSet::new();
    for (bit, &i) in analyzed.iter().enumerate() {
        let bit_mask: Mask = 1 << bit;
        let mut int_set = BTreeSet::new();
        for e in &cands[i].elems {
            if let Some(atom) = SymAtom::from_any_value(e) {
                *masks.entry(atom).or_default() |= bit_mask;
                match atom {
                    SymAtom::Str(_) => string_mask |= bit_mask,
                    SymAtom::Int(n) => {
                        int_mask |= bit_mask;
                        int_set.insert(n);
                    }
                    SymAtom::Model(_) => {}
                }
            }
        }
        if !int_set.is_empty() {
            int_cands.push((bit_mask, int_set.clone()));
            if let Some(d) = cands[i].def_id {
                int_def_cands.insert(d, (bit_mask, cands[i].elems.clone()));
                if let Some(copies) = ip.prog.resolved_def_copies(d) {
                    for copy in copies {
                        if copy != d && copy == ip.redirect_def(copy) && !ip.def_value.contains_key(&copy) {
                            let call = Expr::new(ExprKind::Apply { op: OpRef::Def(copy), args: Vec::new() }, ip.prog.defs[copy.idx()].span);
                            if let Ok(val) = ip.eval_pure_bounded(&call, &Env::default(), Interp::CONST_FOLD_EVAL_FUEL) {
                                if scalarset_elems(&val).as_deref() == Some(cands[i].elems.as_slice()) {
                                    int_def_cands.insert(copy, (bit_mask, cands[i].elems.clone()));
                                }
                            }
                        }
                    }
                }
            } else {
                cfg_int_cands.push((bit_mask, int_set));
                for (cid, c) in ip.prog.consts.iter().enumerate() {
                    if c.name.as_ref() == cands[i].name {
                        int_const_cands.insert(ConstId(cid as u32));
                    }
                }
            }
        }
    }
    if check_declared {
        for (offset, keys) in declared_factors.iter().enumerate() {
            let bit_mask: Mask = 1 << (analyzed.len() + offset);
            for &atom in keys {
                *masks.entry(atom).or_default() |= bit_mask;
            }
        }
    }
    let mask_of = |a: SymAtom| masks.get(&a).copied().unwrap_or(0);
    let mut an = analyze::Analyzer::new(ip, &mask_of, string_mask, int_mask, &int_cands, &cfg_int_cands, &int_def_cands, &int_const_cands);
    if (!analyzed.is_empty() || model.ip.cfg.symmetry.is_some()) && model.has_behavior {
        // The declared `VIEW` shapes the reduced fingerprint, so its own
        // effects and (non-)equivariance are part of the reduction: a view that
        // reads run-time counters or breaks the group makes the orbit quotient
        // unsound and must refuse automatic symmetry.
        if reify_failed {
            an.overflow = true;
        } else {
            ip.with_eval_fuel(Interp::PROBE_PASS_FUEL, || an.run(&parts));
        }
    }
    let state_mask = an.vars.iter().fold(0, |a, s| a | s.mask());
    let mut sets = Vec::new();
    for (i, c) in cands.iter().enumerate() {
        let (verdict, choose_verdict) = match analyzed.iter().position(|&j| j == i) {
            None if c.elems.iter().all(|e| is_declared(e, &declared)) => (Verdict::Declared, None),
            None => (Verdict::Rejected { what: "too many candidate sets".into(), at: String::new() }, None),
            Some(bit) => {
                let bit: Mask = 1 << bit;
                if an.overflow {
                    (Verdict::Rejected { what: "the analysis (the spec is too large for it)".into(), at: String::new() }, None)
                } else if let Some(b) =
                    an.breakers.iter().filter(|b| b.mask & bit != 0).min_by_key(|b| (b.what == "CHOOSE", b.span.file.0, b.span.start))
                {
                    let choose_verdict = if b.what == "CHOOSE" {
                        if state_mask & bit == 0 || !model.has_behavior {
                            Some(Verdict::Unused)
                        } else {
                            Some(classes(ip, c, &an.atoms))
                        }
                    } else {
                        None
                    };
                    (Verdict::Rejected { what: b.what.clone(), at: location(ip, b.span) }, choose_verdict)
                } else if state_mask & bit == 0 || !model.has_behavior {
                    (Verdict::Unused, None)
                } else {
                    (classes(ip, c, &an.atoms), None)
                }
            }
        };
        sets.push(SetResult { candidate: c.clone(), verdict, choose_verdict });
    }
    let subgroups = if an.overflow || !model.has_behavior {
        Vec::new()
    } else {
        let mut excluded: HashSet<SymAtom> = declared.clone();
        for s in &sets {
            if matches!(s.verdict, Verdict::Declared | Verdict::Rejected { .. }) || s.full() {
                for e in &s.candidate.elems {
                    if let Some(a) = SymAtom::from_any_value(e) {
                        excluded.insert(a);
                    }
                }
            }
        }
        let non_full: Vec<(usize, &Candidate)> = sets
            .iter()
            .enumerate()
            .filter_map(|(idx, s)| {
                let eligible = matches!(s.verdict, Verdict::Pinned { .. } | Verdict::Proven { .. }) && !s.full();
                eligible.then_some((idx, &s.candidate))
            })
            .collect();
        aut::deduce_subgroups(&non_full, &excluded, &an.atoms)
    };
    let declared_broken = if declared_factors.is_empty() || !model.has_behavior {
        None
    } else if !check_declared {
        Some("too many candidate sets to check the declared SYMMETRY".into())
    } else if an.overflow {
        Some("the analysis is incomplete".into())
    } else {
        declared_breaker(ip, &declared_factors, analyzed.len(), &an)
    };
    let mut effects: Vec<String> = an.effects.iter().map(|e| format!("{} at {}", e.what, location(ip, e.span))).collect();
    effects.dedup();
    Analysis { sets, subgroups, effects, incomplete: an.overflow, declared_broken, forced: Vec::new(), elapsed: started.elapsed() }
}

fn is_declared(e: &Value, declared: &HashSet<SymAtom>) -> bool {
    SymAtom::from_any_value(e).is_some_and(|a| declared.contains(&a))
}

/// First static symmetry breaker or pinned constant atom that violates any
/// declared `.cfg` `SYMMETRY` factor analyzed at bit offset `base_bit`.
fn declared_breaker(ip: &Interp, factors: &[Vec<SymAtom>], base_bit: usize, an: &analyze::Analyzer<'_>) -> Option<String> {
    for (offset, keys) in factors.iter().enumerate() {
        let bit_mask: Mask = 1 << (base_bit + offset);
        if let Some(b) = an.breakers.iter().find(|b| b.mask & bit_mask != 0) {
            return Some(format!("the declared SYMMETRY is broken by {} at {}", b.what, location(ip, b.span)));
        }
        for pair in keys.windows(2) {
            if let Some(at) = an.atoms.iter().find(|at| shape::fixed_by_with_layout(&at.value, &at.layout, pair[0], pair[1]) != Some(true))
            {
                let place = at.at.map_or_else(|| "the cfg".to_string(), |sp| location(ip, sp));
                return Some(format!("the declared SYMMETRY is broken by pinned constant {} ({place})", at.name));
            }
        }
    }
    None
}

/// The classes of the elements of `c` that transpositions fixing every
/// atom connect.
fn classes(ip: &Interp, c: &Candidate, atoms: &[analyze::Atom]) -> Verdict {
    let n = c.elems.len();
    let mut parent: Vec<usize> = (0..n).collect();
    fn root(p: &mut [usize], mut x: usize) -> usize {
        while p[x] != x {
            p[x] = p[p[x]];
            x = p[x];
        }
        x
    }
    let mut pinned_by = BTreeSet::new();
    for x in 0..n {
        for y in x + 1..n {
            let (Some(a), Some(b)) = (SymAtom::from_any_value(&c.elems[x]), SymAtom::from_any_value(&c.elems[y])) else { continue };
            match atoms.iter().find(|at| shape::fixed_by_with_layout(&at.value, &at.layout, a, b) != Some(true)) {
                None => {
                    let (rx, ry) = (root(&mut parent, x), root(&mut parent, y));
                    parent[rx] = ry;
                }
                Some(at) => {
                    let place = at.at.map_or_else(|| "the cfg".to_string(), |sp| location(ip, sp));
                    pinned_by.insert(format!("{} ({place})", at.name));
                }
            }
        }
    }
    let mut groups: HashMap<usize, Vec<Value>> = HashMap::new();
    for x in 0..n {
        let r = root(&mut parent, x);
        groups.entry(r).or_default().push(c.elems[x].clone());
    }
    let mut classes: Vec<Vec<Value>> = groups.into_values().filter(|g| g.len() >= 2).collect();
    classes.sort_by(|a, b| tlx_value::order::cmp_tlc(&a[0], &b[0]).unwrap_or(std::cmp::Ordering::Equal));
    let pinned_by: Vec<String> = if classes.len() == 1 && classes[0].len() == n { Vec::new() } else { pinned_by.into_iter().collect() };
    if classes.is_empty() {
        Verdict::Pinned { pinned_by }
    } else {
        Verdict::Proven { classes, pinned_by }
    }
}

impl SetResult {
    /// Whether every permutation of the whole set is proven.
    pub fn full(&self) -> bool {
        matches!(&self.verdict, Verdict::Proven { classes, .. } if classes.len() == 1 && classes[0].len() == self.candidate.elems.len())
    }

    /// The proven group of this set, as TLA+ text (`Permutations(RM)`, or
    /// `Permutations(RM \ {r1})` and products), `None` if nothing is proven.
    pub fn group_text(&self) -> Option<String> {
        let Verdict::Proven { classes, .. } = &self.verdict else { return None };
        let name = &self.candidate.name;
        if self.full() {
            return Some(format!("Permutations({name})"));
        }
        let parts: Vec<String> = classes
            .iter()
            .map(|cl| {
                let rest: Vec<String> = self.candidate.elems.iter().filter(|e| !cl.contains(e)).map(|e| e.to_string()).collect();
                if rest.len() < cl.len() {
                    format!("Permutations({name} \\ {{{}}})", rest.join(", "))
                } else {
                    format!("Permutations({{{}}})", cl.iter().map(|e| e.to_string()).collect::<Vec<_>>().join(", "))
                }
            })
            .collect();
        Some(parts.join(" x "))
    }

    /// The order of the proven group.
    pub fn group_order(&self) -> u128 {
        match &self.verdict {
            Verdict::Proven { classes, .. } => classes.iter().map(|c| factorial(c.len())).product(),
            _ => 1,
        }
    }

    /// Generators of the proven group: adjacent transpositions of each class.
    pub fn generators(&self) -> Vec<HashMap<SymAtom, Value>> {
        let Verdict::Proven { classes, .. } = &self.verdict else { return Vec::new() };
        classes.iter().flat_map(|cl| transpositions(cl)).collect()
    }

    /// Why it is not proven (for `-stats`), `None` if it is.
    pub fn reason(&self) -> Option<String> {
        Some(match &self.verdict {
            Verdict::Declared => "covered by the declared SYMMETRY".into(),
            Verdict::Unused => "its elements never occur in a state".into(),
            Verdict::Rejected { what, at } if at.is_empty() => format!("not provable ({what})"),
            Verdict::Rejected { what, at } => format!("not provable ({what} at {at})"),
            Verdict::Pinned { pinned_by } => format!("not provable (every element is singled out by {})", pinned_by.join(", ")),
            Verdict::Proven { .. } => return None,
        })
    }
}

/// Adjacent transpositions of `elems`: generators of all their permutations.
pub fn transpositions(elems: &[Value]) -> Vec<HashMap<SymAtom, Value>> {
    let mut out = Vec::new();
    for pair in elems.windows(2) {
        let (Some(a), Some(b)) = (SymAtom::from_any_value(&pair[0]), SymAtom::from_any_value(&pair[1])) else { continue };
        if !matches!(
            (a, b),
            (SymAtom::Model(_), SymAtom::Model(_)) | (SymAtom::Str(_), SymAtom::Str(_)) | (SymAtom::Int(_), SymAtom::Int(_))
        ) {
            continue;
        }
        out.push(HashMap::from([(a, pair[1].clone()), (b, pair[0].clone())]));
    }
    out
}

fn factorial(n: usize) -> u128 {
    (1..=n as u128).fold(1u128, |a, k| a.saturating_mul(k))
}

impl Analysis {
    /// The sets with a proven group.
    pub fn proven(&self) -> impl Iterator<Item = &SetResult> {
        self.sets.iter().filter(|s| matches!(s.verdict, Verdict::Proven { .. }))
    }

    /// Whether candidate `s` is already superseded by a deduced subgroup component.
    fn covered_by_subgroup(&self, s: &SetResult) -> bool {
        !s.full() && self.subgroups.iter().any(|sub| sub.candidates.iter().any(|c| c == &s.candidate.name))
    }

    /// The proven group as text (`Permutations(RM) x Permutations(Acceptor)`).
    pub fn group_text(&self) -> String {
        self.proven()
            .filter(|s| !self.covered_by_subgroup(s))
            .filter_map(|s| s.group_text())
            .chain(self.subgroups.iter().map(SubgroupResult::group_text))
            .collect::<Vec<_>>()
            .join(" x ")
    }

    /// A SYMMETRY definition of the proven group, to paste into the spec
    /// (`Permutations(RM) \cup Permutations(Acceptor)`), `None` when a
    /// class cannot be named in TLA+ (it leaves out elements no constant
    /// names), when a coupled/ring subgroup is present, or when any proven set
    /// contains `Value::Str` elements (which manual `.cfg` `SYMMETRY` cannot
    /// permute).
    pub fn symmetry_definition(&self) -> Option<String> {
        if !self.subgroups.is_empty() {
            return None;
        }
        let mut parts = Vec::new();
        for s in self.proven() {
            if !s.full() || s.candidate.elems.iter().any(|e| matches!(e, Value::Str(_) | Value::Int(_))) {
                return None;
            }
            parts.push(format!("Permutations({})", s.candidate.name));
        }
        (!parts.is_empty()).then(|| parts.join(" \\cup "))
    }

    /// The order of the proven group.
    pub fn group_order(&self) -> u128 {
        self.proven()
            .filter(|s| !self.covered_by_subgroup(s))
            .map(|s| s.group_order())
            .chain(self.subgroups.iter().map(|s| s.order))
            .fold(1u128, |a, b| a.saturating_mul(b))
    }

    /// The suggestion line: the proven group, if any. `advice` says how to
    /// use it: `Some(true)` by running without `-tlc` (or declaring it),
    /// `Some(false)` by declaring it, `None` not at all (the run checks
    /// temporal properties, which a reduction can falsify).
    pub fn suggestion(&self, advice: Option<bool>) -> Option<String> {
        let g = self.group_text();
        if g.is_empty() {
            return None;
        }
        self.suggestion_for(advice.map(|ok| ok.then_some(g.as_str())))
    }

    /// Like [`Self::suggestion`], naming the exact `certified` group text when
    /// default mode certifies a proper subset of `self.group_text()`.
    pub fn suggestion_for(&self, certified: Option<Option<&str>>) -> Option<String> {
        let g = self.group_text();
        if g.is_empty() {
            return None;
        }
        let mut s = format!("Symmetry: {g} is provable for safety checking and not declared");
        let declare = self.symmetry_definition().map(|d| format!("define Perms == {d} and add \"SYMMETRY Perms\" to the cfg"));
        match (certified, declare) {
            (Some(Some(cg)), Some(d)) if cg == g => {
                let _ = write!(s, "; to use it, run without -tlc, or {d}.");
            }
            (Some(Some(cg)), Some(d)) => {
                let _ = write!(s, "; run without -tlc to use {cg}, or {d} for the full group.");
            }
            (Some(Some(cg)), None) if cg == g => s.push_str("; to use it, run without -tlc."),
            (Some(Some(cg)), None) => {
                let _ = write!(s, "; run without -tlc to use {cg}.");
            }
            (Some(None), Some(d)) => {
                let _ = write!(s, "; to use it, {d}.");
            }
            (None, _) => {
                s.push_str(" (not for the temporal properties this run checks: under SYMMETRY, TLC can miss or invent their violations).")
            }
            (Some(None), None) => s.push('.'),
        }
        Some(s)
    }

    /// Treat the candidates named in `names` as proven for all their
    /// permutations, whatever the analysis found: a deliberately wrong
    /// proof, to test the checks of an applied symmetry
    /// (`TLX_AUTOSYM_FORCE`).
    pub fn force(&mut self, names: &[&str]) {
        for s in &mut self.sets {
            if names.contains(&s.candidate.name.as_str()) && !matches!(s.verdict, Verdict::Declared) {
                s.verdict = Verdict::Proven { classes: vec![s.candidate.elems.clone()], pinned_by: Vec::new() };
                self.forced.push(s.candidate.name.clone());
            }
        }
    }

    /// The proven sets to apply: by group order, largest first, as long as
    /// the order of the product stays at most `max_order` (the search
    /// tries every element of the group on each state); and the proven
    /// sets left out.
    pub fn select(&self, max_order: u128) -> (Vec<&SetResult>, Vec<&SetResult>) {
        let mut sets: Vec<&SetResult> = self.proven().collect();
        sets.sort_by_key(|s| std::cmp::Reverse(s.group_order()));
        let (mut chosen, mut skipped, mut order) = (Vec::new(), Vec::new(), 1u128);
        for s in sets {
            let o = order.saturating_mul(s.group_order());
            if o <= max_order {
                order = o;
                chosen.push(s);
            } else {
                skipped.push(s);
            }
        }
        // (In the order the cfg binds them.)
        let at = |x: &&SetResult| self.sets.iter().position(|y| std::ptr::eq(y, *x));
        chosen.sort_by_key(at);
        skipped.sort_by_key(at);
        (chosen, skipped)
    }

    /// A line per candidate that is not proven, with the reason.
    pub fn rejections(&self) -> Vec<String> {
        self.sets.iter().filter_map(|s| s.reason().map(|r| format!("{}: {r}", s.candidate.name))).collect()
    }
}
