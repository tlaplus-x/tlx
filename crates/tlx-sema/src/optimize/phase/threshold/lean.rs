//! Connected rule-IR certificate emitter for threshold-counter saturation,
//! plus the leaf-parametric lowering core shared with `threshold/sym`.
//!
//! Retained state `C` stays exact; every projected scalar counter or fixed-domain
//! map slot maps to `Fin SlotCount` with per-slot cap `cap : Fin SlotCount → Nat`.
//! Semantic leaves (`sem.test`, `sem.observe`, `sem.actionTest`) never receive
//! any projected counter value.

use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::fmt::Write;

use tlx_front::cfg::Config;

use crate::{builtins::Builtin as B, hir::*, optimize::lean::literal, visit, Program};

use super::{
    required_cap,
    shape::{self, MapSeedShape, MapTransferShape, SeedShape, SlotUpdate},
    CounterKind, CounterSpec,
};
use crate::optimize::phase::{
    binding, collect_unchanged_excluding,
    domain::{Atom, Domains},
    ordinary_unchanged,
    sym_norm::opaque_recursive_def_vars,
    variable, Branch, CheckSpec, OpenCert,
};

pub(super) const MAX_LOWER_WORK: usize = 200_000;

/// Shared lowering environment for both plain (`ThresholdCounterRule`) and
/// symmetry-composed (`ThresholdSymRule`) threshold certificate emitters.
pub(super) struct LowerEnv<'a> {
    pub(super) program: &'a Program,
    pub(super) cfg: &'a Config,
    pub(super) domains: &'a Domains,
    pub(super) counters: &'a BTreeMap<VarId, CounterSpec>,
    pub(super) opaque_cache: &'a mut HashMap<DefId, Option<BTreeSet<VarId>>>,
    pub(super) remaining: usize,
}

impl LowerEnv<'_> {
    pub(super) fn tick(&mut self, cost: usize) -> Option<()> {
        self.remaining = self.remaining.checked_sub(cost.max(1))?;
        Some(())
    }

    /// True iff `e` does not depend on any projected counter value.
    /// Plain `ThresholdCounter` permits `DOMAIN map_counter` as a fixed atom
    /// (`allow_map_domain = true`), whereas `ThresholdSym` requires core-variable
    /// `LowerCtx` expressions (`allow_map_domain = false`).
    pub(super) fn independent(&mut self, e: &Expr, allow_map_domain: bool) -> bool {
        match &*e.kind {
            ExprKind::Var(v) => return !self.counters.contains_key(v),
            ExprKind::Builtin { op: B::Domain, args } if args.len() == 1 => {
                if let Some(v) = variable(&args[0], false) {
                    if matches!(self.counters.get(&v).map(|c| &c.kind), Some(CounterKind::Map(_))) {
                        return allow_map_domain;
                    }
                }
            }
            ExprKind::Apply { op: OpRef::Def(id), args } => {
                let Some(vars) = opaque_recursive_def_vars(self.program, self.cfg, *id, self.opaque_cache) else {
                    return false;
                };
                if vars.iter().any(|v| self.counters.contains_key(v)) {
                    return false;
                }
                return args.iter().all(|a| self.independent(a, allow_map_domain));
            }
            _ => {}
        }
        let mut ok = true;
        visit::children(e, &mut |c| {
            if ok {
                ok &= self.independent(c, allow_map_domain);
            }
        });
        ok
    }
}

pub(super) enum CheckedCmp {
    Const(bool),
    Cmp(&'static str, i128),
}

pub(super) fn check_cmp_cap(env: &mut LowerEnv<'_>, cap: i128, op: B, thresh: i128) -> Option<CheckedCmp> {
    env.tick(1)?;
    if thresh < 0 {
        return Some(CheckedCmp::Const(matches!(op, B::Gt | B::Ge | B::Neq)));
    }
    let req = required_cap(op, thresh, false)?;
    if req > cap {
        return None;
    }
    Some(CheckedCmp::Cmp(cmp_ctor_name(op)?, thresh))
}

pub(super) fn cmp_ctor_name(op: B) -> Option<&'static str> {
    match op {
        B::Lt => Some("Cmp.lt"),
        B::Le => Some("Cmp.le"),
        B::Eq => Some("Cmp.eq"),
        B::Neq => Some("Cmp.ne"),
        B::Gt => Some("Cmp.gt"),
        B::Ge => Some("Cmp.ge"),
        _ => None,
    }
}

/// Leaf-level backend parameterized between plain `ThresholdCounterRule` atoms
/// and `ThresholdSymRule` `EquivRule` terms/formulas.
pub(super) trait ThresholdBackend {
    const ALLOW_MAP_DOMAIN: bool;
    const TEST_PREFIX: &'static str;
    const TRANSFER_PREFIX: &'static str;
    const TRUE_ATOM: &'static str;
    const FALSE_ATOM: &'static str;

    fn seed_const(&self, n: i128) -> String;
    fn seed_ite(&self, c: &str, t: &str, f: &str) -> String;
    fn pure_form(&mut self, env: &mut LowerEnv<'_>, e: &Expr, flag: bool) -> Option<String>;
    fn lower_quant(&mut self, env: &mut LowerEnv<'_>, kind: QuantKind, bounds: &[Bound], body: &Expr, flag: bool) -> Option<String>;
    fn lower_scalar_cmp(&mut self, env: &mut LowerEnv<'_>, var: VarId, op: B, thresh: i128) -> Option<String>;
    fn lower_map_cmp(&mut self, env: &mut LowerEnv<'_>, var: VarId, idx: &Expr, op: B, thresh: i128, flag: bool) -> Option<String>;
    fn lower_scalar_membership(&mut self, env: &mut LowerEnv<'_>, var: VarId, set: &Expr) -> Option<String>;
    fn lower_whole_map_membership(&mut self, env: &mut LowerEnv<'_>, var: VarId, domain: &Expr, range: &Expr) -> Option<String>;
    fn lower_map_entry_membership(&mut self, env: &mut LowerEnv<'_>, var: VarId, idx: &Expr, set: &Expr, flag: bool) -> Option<String>;
}

pub(super) fn pure_bool<Backend: ThresholdBackend>(truth: bool) -> String {
    let atom = if truth { Backend::TRUE_ATOM } else { Backend::FALSE_ATOM };
    format!("({}.pure {atom})", Backend::TEST_PREFIX)
}

pub(super) fn fold_test<Backend: ThresholdBackend>(tests: Vec<String>, op: &str, identity: bool) -> String {
    let mut it = tests.into_iter();
    let Some(first) = it.next() else {
        return pure_bool::<Backend>(identity);
    };
    it.fold(first, |acc, t| format!("({}.{op} {acc} {t})", Backend::TEST_PREFIX))
}

pub(super) fn lower_init_terms<Backend: ThresholdBackend>(
    env: &mut LowerEnv<'_>,
    backend: &mut Backend,
    b: &Branch,
    out: &mut Vec<String>,
) -> Option<()> {
    for term in &b.terms {
        if matches!(
            &*term.kind,
            ExprKind::Builtin { op: B::Eq, args }
                if args.len() == 2 && variable(&args[0], false).is_some_and(|v| env.counters.contains_key(&v))
        ) {
            continue;
        }
        out.push(backend.pure_form(env, term, false)?);
    }
    Some(())
}

pub(super) fn lower_step_terms<Backend: ThresholdBackend>(
    env: &mut LowerEnv<'_>,
    backend: &mut Backend,
    b: &Branch,
    guards: &mut Vec<String>,
    flag: bool,
) -> Option<()> {
    for term in &b.terms {
        if matches!(
            &*term.kind,
            ExprKind::Builtin { op: B::Eq, args }
                if args.len() == 2 && variable(&args[0], true).is_some_and(|v| env.counters.contains_key(&v))
        ) {
            continue;
        }
        if let ExprKind::Builtin { op: B::Unchanged, args } = &*term.kind {
            if args.len() == 1 && ordinary_unchanged(&args[0]) {
                let mut retained = Vec::new();
                collect_unchanged_excluding(&args[0], &mut |v| env.counters.contains_key(&v), &mut retained)?;
                for v_expr in retained {
                    let frame = Expr::new(ExprKind::Builtin { op: B::Unchanged, args: vec![v_expr] }, term.span);
                    guards.push(format!("({}.pure {})", Backend::TEST_PREFIX, backend.pure_form(env, &frame, flag)?));
                }
                continue;
            }
        }
        guards.push(lower_test(env, backend, term, flag)?);
    }
    Some(())
}

pub(super) fn lower_scalar_seed<Backend: ThresholdBackend>(env: &mut LowerEnv<'_>, backend: &mut Backend, rhs: &Expr) -> Option<String> {
    env.tick(1)?;
    match shape::seed_shape(env.domains, rhs)? {
        SeedShape::Const(n) => Some(backend.seed_const(n)),
        SeedShape::Ite { cond, then, els } => {
            let c = backend.pure_form(env, cond, false)?;
            let t = lower_scalar_seed(env, backend, then)?;
            let f = lower_scalar_seed(env, backend, els)?;
            Some(backend.seed_ite(&c, &t, &f))
        }
    }
}

pub(super) fn lower_slot_update<Backend: ThresholdBackend>(
    env: &mut LowerEnv<'_>,
    backend: &mut Backend,
    update: SlotUpdate<'_>,
    step_flag: bool,
    recurse: &mut impl FnMut(&mut LowerEnv<'_>, &mut Backend, &Expr) -> Option<String>,
) -> Option<String> {
    let pfx = Backend::TRANSFER_PREFIX;
    match update {
        SlotUpdate::Keep => Some(format!("{pfx}.keep")),
        SlotUpdate::Reset(r) => Some(format!("({pfx}.reset {r})")),
        SlotUpdate::Add(d) => Some(format!("({pfx}.add {d})")),
        SlotUpdate::Ite { cond, then, els } => {
            let c = lower_test(env, backend, cond, step_flag)?;
            let t = recurse(env, backend, then)?;
            let f = recurse(env, backend, els)?;
            env.tick(c.len() + t.len() + f.len())?;
            Some(format!("({pfx}.ite {c} {t} {f})"))
        }
    }
}

pub(super) fn lower_scalar_transfer<Backend: ThresholdBackend>(
    env: &mut LowerEnv<'_>,
    backend: &mut Backend,
    var: VarId,
    rhs: &Expr,
    step_flag: bool,
) -> Option<String> {
    env.tick(1)?;
    let update = shape::scalar_update(env.domains, var, rhs)?;
    lower_slot_update(env, backend, update, step_flag, &mut |env, backend, sub| lower_scalar_transfer(env, backend, var, sub, step_flag))
}

pub(super) fn lower_test<Backend: ThresholdBackend>(env: &mut LowerEnv<'_>, backend: &mut Backend, e: &Expr, flag: bool) -> Option<String> {
    env.tick(1)?;
    let pfx = Backend::TEST_PREFIX;
    if env.independent(e, Backend::ALLOW_MAP_DOMAIN) {
        return Some(format!("({pfx}.pure {})", backend.pure_form(env, e, flag)?));
    }
    match &*e.kind {
        ExprKind::And(es) | ExprKind::Or(es) => {
            let is_and = matches!(&*e.kind, ExprKind::And(_));
            let parts = es.iter().map(|x| lower_test(env, backend, x, flag)).collect::<Option<Vec<_>>>()?;
            Some(fold_test::<Backend>(parts, if is_and { "conj" } else { "disj" }, is_and))
        }
        ExprKind::If { cond, then, els } => {
            let c = lower_test(env, backend, cond, flag)?;
            let t = lower_test(env, backend, then, flag)?;
            let f = lower_test(env, backend, els, flag)?;
            env.tick(c.len() * 2 + t.len() + f.len())?;
            Some(format!("({pfx}.disj ({pfx}.conj {c} {t}) ({pfx}.conj ({pfx}.neg {c}) {f}))"))
        }
        ExprKind::Quant { kind, bounds, body } => backend.lower_quant(env, *kind, bounds, body, flag),
        ExprKind::Builtin { op, args } => match (op, args.as_slice()) {
            (B::Not, [p]) => Some(format!("({pfx}.neg {})", lower_test(env, backend, p, flag)?)),
            (B::Implies, [p, q]) => {
                Some(format!("({pfx}.disj ({pfx}.neg {}) {})", lower_test(env, backend, p, flag)?, lower_test(env, backend, q, flag)?))
            }
            (B::Equiv, [p, q]) => {
                let lp = lower_test(env, backend, p, flag)?;
                let lq = lower_test(env, backend, q, flag)?;
                env.tick(lp.len() * 2 + lq.len() * 2)?;
                Some(format!("({pfx}.disj ({pfx}.conj {lp} {lq}) ({pfx}.conj ({pfx}.neg {lp}) ({pfx}.neg {lq})))"))
            }
            (B::Lt | B::Le | B::Gt | B::Ge | B::Eq | B::Neq, [a, b]) => {
                if let Some(cmp) = lower_comparison(env, backend, *op, a, b, flag) {
                    return Some(cmp);
                }
                if matches!(op, B::Eq | B::Neq) {
                    let neg = *op == B::Neq;
                    if env.independent(a, Backend::ALLOW_MAP_DOMAIN) && matches!(&*b.kind, ExprKind::If { .. }) {
                        let eq = lower_eq_if(env, backend, a, b, false, flag)?;
                        return Some(if neg { format!("({pfx}.neg {eq})") } else { eq });
                    }
                    if env.independent(b, Backend::ALLOW_MAP_DOMAIN) && matches!(&*a.kind, ExprKind::If { .. }) {
                        let eq = lower_eq_if(env, backend, b, a, true, flag)?;
                        return Some(if neg { format!("({pfx}.neg {eq})") } else { eq });
                    }
                }
                None
            }
            (B::In | B::NotIn, [a, b]) => {
                let mem = lower_membership(env, backend, a, b, flag)?;
                Some(if *op == B::NotIn { format!("({pfx}.neg {mem})") } else { mem })
            }
            _ => None,
        },
        _ => None,
    }
}

fn lower_eq_if<Backend: ThresholdBackend>(
    env: &mut LowerEnv<'_>,
    backend: &mut Backend,
    other: &Expr,
    expr: &Expr,
    other_on_right: bool,
    flag: bool,
) -> Option<String> {
    env.tick(1)?;
    let pfx = Backend::TEST_PREFIX;
    if let ExprKind::If { cond, then, els } = &*expr.kind {
        let c = lower_test(env, backend, cond, flag)?;
        let t = lower_eq_if(env, backend, other, then, other_on_right, flag)?;
        let f = lower_eq_if(env, backend, other, els, other_on_right, flag)?;
        env.tick(c.len() * 2 + t.len() + f.len())?;
        Some(format!("({pfx}.disj ({pfx}.conj {c} {t}) ({pfx}.conj ({pfx}.neg {c}) {f}))"))
    } else {
        let args = if other_on_right { vec![expr.clone(), other.clone()] } else { vec![other.clone(), expr.clone()] };
        let eq = Expr::new(ExprKind::Builtin { op: B::Eq, args }, expr.span);
        Some(format!("({pfx}.pure {})", backend.pure_form(env, &eq, flag)?))
    }
}

fn lower_comparison<Backend: ThresholdBackend>(
    env: &mut LowerEnv<'_>,
    backend: &mut Backend,
    op: B,
    a: &Expr,
    b: &Expr,
    flag: bool,
) -> Option<String> {
    for (slot_e, const_e, rev) in [(a, b, false), (b, a, true)] {
        let Some(Atom::Num(thresh)) = env.domains.atom_value(const_e) else { continue };
        let norm_op = if rev {
            match op {
                B::Lt => B::Gt,
                B::Le => B::Ge,
                B::Gt => B::Lt,
                B::Ge => B::Le,
                x => x,
            }
        } else {
            op
        };
        if let Some(v) = variable(slot_e, false) {
            if matches!(env.counters.get(&v).map(|c| &c.kind), Some(CounterKind::Scalar)) {
                return backend.lower_scalar_cmp(env, v, norm_op, thresh);
            }
        }
        if let ExprKind::FnApp { func, args } = &*slot_e.kind {
            if args.len() == 1 {
                if let Some(v) = variable(func, false) {
                    if matches!(env.counters.get(&v).map(|c| &c.kind), Some(CounterKind::Map(_))) {
                        return backend.lower_map_cmp(env, v, &args[0], norm_op, thresh, flag);
                    }
                }
            }
        }
    }
    None
}

fn lower_membership<Backend: ThresholdBackend>(
    env: &mut LowerEnv<'_>,
    backend: &mut Backend,
    elem: &Expr,
    set: &Expr,
    flag: bool,
) -> Option<String> {
    if let Some(v) = variable(elem, false) {
        if let Some(spec) = env.counters.get(&v) {
            match &spec.kind {
                CounterKind::Scalar => return backend.lower_scalar_membership(env, v, set),
                CounterKind::Map(_) => {
                    if let ExprKind::FnSet { domain, range } = &*set.kind {
                        return backend.lower_whole_map_membership(env, v, domain, range);
                    }
                }
            }
        }
    }
    if let ExprKind::FnApp { func, args } = &*elem.kind {
        if args.len() == 1 {
            if let Some(v) = variable(func, false) {
                if matches!(env.counters.get(&v).map(|c| &c.kind), Some(CounterKind::Map(_))) {
                    return backend.lower_map_entry_membership(env, v, &args[0], set, flag);
                }
            }
        }
    }
    None
}

pub(super) fn lower_nat_set_with<Backend: ThresholdBackend>(
    env: &mut LowerEnv<'_>,
    set: &Expr,
    mut emit_cmp: impl FnMut(&mut LowerEnv<'_>, B, i128) -> Option<String>,
) -> Option<String> {
    let pfx = Backend::TEST_PREFIX;
    match &*set.kind {
        ExprKind::Builtin { op: B::Nat | B::Int, args } if args.is_empty() => Some(pure_bool::<Backend>(true)),
        ExprKind::Builtin { op: B::DotDot, args } if args.len() == 2 => {
            let (Atom::Num(lo), Atom::Num(hi)) = (env.domains.atom_value(&args[0])?, env.domains.atom_value(&args[1])?) else {
                return None;
            };
            if lo > hi || hi < 0 {
                return Some(pure_bool::<Backend>(false));
            }
            let lo_cmp = emit_cmp(env, B::Ge, lo.max(0))?;
            let hi_cmp = emit_cmp(env, B::Le, hi)?;
            Some(format!("({pfx}.conj {lo_cmp} {hi_cmp})"))
        }
        ExprKind::SetEnum(es) => {
            let mut eqs = Vec::new();
            for item in es {
                let Atom::Num(n) = env.domains.atom_value(item)? else { return None };
                if n >= 0 {
                    eqs.push(emit_cmp(env, B::Eq, n)?);
                }
            }
            Some(fold_test::<Backend>(eqs, "disj", false))
        }
        _ => None,
    }
}

#[derive(Clone, Debug)]
enum SlotKind {
    Scalar { var: VarId, cap: i128 },
    Map { var: VarId, key: Atom, cap: i128 },
}

impl SlotKind {
    fn var(&self) -> VarId {
        match self {
            Self::Scalar { var, .. } | Self::Map { var, .. } => *var,
        }
    }

    fn cap(&self) -> i128 {
        match self {
            Self::Scalar { cap, .. } | Self::Map { cap, .. } => *cap,
        }
    }
}

pub(super) struct EmitInput<'a> {
    pub program: &'a Program,
    pub cfg: &'a Config,
    pub domains: &'a Domains,
    pub counters: &'a [CounterSpec],
    pub initial: &'a [Branch],
    pub steps: &'a [Branch],
    pub spec: CheckSpec<'a>,
}

pub(super) fn emit(input: EmitInput<'_>, opaque_cache: &mut HashMap<DefId, Option<BTreeSet<VarId>>>) -> Option<OpenCert> {
    let EmitInput { program, cfg, domains, counters, initial, steps, spec } = input;
    let mut slots = Vec::new();
    let mut counter_map = BTreeMap::new();
    for c in counters {
        counter_map.insert(c.var, c.clone());
        match &c.kind {
            CounterKind::Scalar => slots.push(SlotKind::Scalar { var: c.var, cap: c.cap }),
            CounterKind::Map(keys) => {
                for key in keys {
                    slots.push(SlotKind::Map { var: c.var, key: key.clone(), cap: c.cap });
                }
            }
        }
    }
    if slots.is_empty() || slots.len() > 256 {
        return None;
    }

    let mut env = LowerEnv { program, cfg, domains, counters: &counter_map, opaque_cache, remaining: MAX_LOWER_WORK };
    let mut backend = PlainBackend { slots, atoms: Vec::new(), scope: Vec::new() };

    // Lower Init branches: pure initial predicate + per-slot Nat seed.
    let mut init_preds = Vec::new();
    let mut init_seeds = Vec::new();
    for branch in initial {
        let (pred, seeds) = backend.init_branch(&mut env, branch)?;
        init_preds.push(pred);
        init_seeds.push(seeds);
    }

    // Lower Next branches: Test cap guard + per-slot Transfer cap.
    let mut step_guards = Vec::new();
    let mut step_transfers = Vec::new();
    for branch in steps {
        let (guard, transfers) = backend.step_branch(&mut env, branch)?;
        step_guards.push(guard);
        step_transfers.push(transfers);
    }

    // Lower state & action observations / constraints.
    let observations = spec.invariants.iter().map(|p| lower_test(&mut env, &mut backend, p, true)).collect::<Option<Vec<_>>>()?;
    let init_obs = spec.init_props.iter().map(|p| lower_test(&mut env, &mut backend, p, true)).collect::<Option<Vec<_>>>()?;
    let constraints = spec.constraints.iter().map(|p| lower_test(&mut env, &mut backend, p, true)).collect::<Option<Vec<_>>>()?;
    let action_constraints = spec.action_constraints.iter().map(|p| backend.action_test(&mut env, p)).collect::<Option<Vec<_>>>()?;
    let action_obs = spec.action_props.iter().map(|p| backend.action_test(&mut env, p)).collect::<Option<Vec<_>>>()?;
    let constrained = spec.is_constrained();

    let mut out = String::from(include_str!("../../ThresholdCounterCertificate.lean"));
    out.push_str(
        "\nnamespace TlxOptimization.GeneratedThresholdCounter\n\
         open TlxOptimization ThresholdCounterRule\n\
         noncomputable section\n\
         set_option linter.unusedVariables false\n\
         attribute [local instance] Classical.propDecidable\n",
    );
    writeln!(out, "abbrev SlotCount : Nat := {}", backend.slots.len()).unwrap();
    out.push_str("def cap (k : Fin SlotCount) : Nat :=\n  match k.val with\n");
    for (k, slot) in backend.slots.iter().enumerate() {
        writeln!(out, "  | {k} => {}", slot.cap()).unwrap();
    }
    out.push_str("  | _ => 0\n\n");
    out.push_str(
        "-- C contains exactly retained state; W supplies branch-local choices.\n\
         -- Semantic leaves never receive any projected counter value.\n\
         structure Semantics (C W : Type) where\n\
         \x20 test : Nat → C → C → W → Prop\n\
         \x20 observe : Nat → C → Prop\n\
         \x20 actionTest : Nat → C → C → Prop\n",
    );
    for (k, slot) in backend.slots.iter().enumerate() {
        let desc = match slot {
            SlotKind::Scalar { var, cap } => format!("slot {k}: scalar {} (cap {cap})", program.vars[var.idx()].name),
            SlotKind::Map { var, key, cap } => format!("slot {k}: map {}[{key:#?}] (cap {cap})", program.vars[var.idx()].name),
        };
        writeln!(out, "def slot{k}Desc : String := {}", literal(&desc)).unwrap();
    }
    for (i, atom) in backend.atoms.iter().enumerate() {
        writeln!(out, "def atom{i}HIR : String := {}", literal(atom)).unwrap();
    }

    let params = "{C W : Type} (sem : Semantics C W)";
    out.push_str("\nvariable {C W : Type} (sem : Semantics C W)\n");

    writeln!(out, "def initial {params} (c : C) (choice : Nat × W) : Prop :=\n  let d := c\n  match choice.1 with").unwrap();
    for (i, pred) in init_preds.iter().enumerate() {
        writeln!(out, "  | {i} => {pred}").unwrap();
    }
    out.push_str("  | _ => False\n");

    writeln!(out, "def seed {params} (c : C) (choice : Nat × W) (k : Fin SlotCount) : Nat :=\n  let d := c\n  match choice.1 with")
        .unwrap();
    for (i, seeds) in init_seeds.iter().enumerate() {
        writeln!(out, "  | {i} => match k.val with").unwrap();
        for (k, seed_expr) in seeds.iter().enumerate() {
            writeln!(out, "    | {k} => {seed_expr}").unwrap();
        }
        out.push_str("    | _ => 0\n");
    }
    out.push_str("  | _ => 0\n");

    writeln!(out, "def guard {params} (c d : C) (choice : Nat × W) : Test cap :=\n  match choice.1 with").unwrap();
    for (i, guard) in step_guards.iter().enumerate() {
        writeln!(out, "  | {i} => {guard}").unwrap();
    }
    out.push_str("  | _ => Test.pure False\n");

    writeln!(out, "def transfer {params} (c d : C) (choice : Nat × W) (k : Fin SlotCount) : Transfer cap :=\n  match choice.1 with")
        .unwrap();
    for (i, transfers) in step_transfers.iter().enumerate() {
        writeln!(out, "  | {i} => match k.val with").unwrap();
        for (k, tr) in transfers.iter().enumerate() {
            writeln!(out, "    | {k} => {tr}").unwrap();
        }
        out.push_str("    | _ => Transfer.keep\n");
    }
    out.push_str("  | _ => Transfer.keep\n");

    writeln!(out, "def observe {params} (c : C) : Test cap := {}", fold_test::<PlainBackend>(observations, "conj", true)).unwrap();
    if constrained {
        writeln!(out, "def initObserve {params} (c : C) : Test cap := {}", fold_test::<PlainBackend>(init_obs, "conj", true)).unwrap();
        writeln!(out, "def constraint {params} (c : C) : Test cap := {}", fold_test::<PlainBackend>(constraints, "conj", true)).unwrap();
        writeln!(out, "def actionConstraint {params} (c d : C) : Prop := {}", fold_prop(action_constraints)).unwrap();
        writeln!(out, "def actionObserve {params} (c d : C) : Prop := {}", fold_prop(action_obs)).unwrap();
    }

    out.push_str(
        "def model : ThresholdCounterRule.Model C (Nat × W) SlotCount where\n\
         \x20 cap := cap\n\
         \x20 initial := initial sem\n\
         \x20 seed := seed sem\n\
         \x20 guard := guard sem\n\
         \x20 transfer := transfer sem\n\
         \x20 observe := observe sem\n",
    );
    if constrained {
        out.push_str(
            "  initObserve := initObserve sem\n\
             \x20 constraint := constraint sem\n\
             \x20 actionConstraint := actionConstraint sem\n\
             \x20 actionObserve := actionObserve sem\n",
        );
    }

    Some(OpenCert::new(out, include_str!("certificate.lean"), "GeneratedThresholdCounter", constrained, false, false))
}

struct PlainBackend {
    slots: Vec<SlotKind>,
    atoms: Vec<String>,
    scope: Vec<(LocalId, Atom)>,
}

impl PlainBackend {
    fn atom(&mut self, env: &mut LowerEnv<'_>, e: &Expr, observation: bool) -> Option<String> {
        env.tick(1)?;
        if !env.independent(e, Self::ALLOW_MAP_DOMAIN) {
            return None;
        }
        let id = self.atoms.len();
        if self.scope.is_empty() {
            self.atoms.push(format!("{e:#?}"));
        } else {
            self.atoms.push(format!("{e:#?}\nBound atoms: {:?}", self.scope));
        }
        Some(if observation { format!("sem.observe {id} c") } else { format!("sem.test {id} c d choice.2") })
    }

    fn action_test(&mut self, env: &mut LowerEnv<'_>, e: &Expr) -> Option<String> {
        env.tick(1)?;
        if !env.independent(e, Self::ALLOW_MAP_DOMAIN) {
            return None;
        }
        let id = self.atoms.len();
        self.atoms.push(format!("{e:#?}"));
        Some(format!("(sem.actionTest {id} c d)"))
    }

    fn slot_index_eq(&mut self, env: &mut LowerEnv<'_>, index: &Expr, key: &Atom, observation: bool) -> Option<String> {
        env.tick(1)?;
        if !env.independent(index, Self::ALLOW_MAP_DOMAIN) {
            return None;
        }
        let id = self.atoms.len();
        self.atoms.push(format!("Slot equality: index {index:#?} = atom {key:?}\nBound atoms: {:?}", self.scope));
        Some(if observation { format!("sem.observe {id} c") } else { format!("sem.test {id} c d choice.2") })
    }

    fn resolve_known_atom(&self, env: &LowerEnv<'_>, e: &Expr) -> Option<Atom> {
        if let ExprKind::Local(id) = &*e.kind {
            if let Some((_, a)) = self.scope.iter().rev().find(|(l, _)| l == id) {
                return Some(a.clone());
            }
        }
        env.domains.atom_value(e)
    }

    fn lower_branch_bounds(&mut self, env: &mut LowerEnv<'_>, bounds: &[Bound]) -> Option<Vec<String>> {
        let mut out = Vec::new();
        for bound in bounds {
            if !env.independent(&bound.set, Self::ALLOW_MAP_DOMAIN) {
                return None;
            }
            let span = bound.set.span;
            match &bound.vars {
                BoundVars::Many(ids) => {
                    for &l in ids {
                        let mem = Expr::new(
                            ExprKind::Builtin { op: B::In, args: vec![Expr::new(ExprKind::Local(l), span), bound.set.clone()] },
                            span,
                        );
                        out.push(self.atom(env, &mem, false)?);
                    }
                }
                BoundVars::Tuple(ids) => {
                    let elems = ids.iter().map(|&l| Expr::new(ExprKind::Local(l), span)).collect();
                    let mem = Expr::new(
                        ExprKind::Builtin { op: B::In, args: vec![Expr::new(ExprKind::Tuple(elems), span), bound.set.clone()] },
                        span,
                    );
                    out.push(self.atom(env, &mem, false)?);
                }
            }
        }
        Some(out)
    }

    fn with_map_ctor_slot<T>(&mut self, local: LocalId, slot_key: &Atom, f: impl FnOnce(&mut Self) -> Option<T>) -> Option<T> {
        self.scope.push((local, slot_key.clone()));
        let res = f(self);
        self.scope.pop();
        res
    }

    fn init_branch(&mut self, env: &mut LowerEnv<'_>, b: &Branch) -> Option<(String, Vec<String>)> {
        let mut preds: Vec<String> = self.lower_branch_bounds(env, &b.bounds)?.into_iter().map(|a| format!("({a})")).collect();
        lower_init_terms(env, self, b, &mut preds)?;

        let mut seeds = Vec::with_capacity(self.slots.len());
        let slots_snapshot = self.slots.clone();
        for slot in &slots_snapshot {
            let rhs = binding(b, slot.var(), false)?;
            let seed_expr = match slot {
                SlotKind::Scalar { .. } => lower_scalar_seed(env, self, &rhs)?,
                SlotKind::Map { key, .. } => self.lower_map_init(env, key, &rhs)?,
            };
            seeds.push(seed_expr);
        }
        Some((fold_prop(preds), seeds))
    }

    fn lower_map_init(&mut self, env: &mut LowerEnv<'_>, slot_key: &Atom, rhs: &Expr) -> Option<String> {
        env.tick(1)?;
        match shape::map_seed_shape(rhs)? {
            MapSeedShape::FnConstruct { local, body, .. } => {
                self.with_map_ctor_slot(local, slot_key, |this| lower_scalar_seed(env, this, body))
            }
            MapSeedShape::Ite { cond, then, els } => {
                let c = self.pure_form(env, cond, false)?;
                let t = self.lower_map_init(env, slot_key, then)?;
                let f = self.lower_map_init(env, slot_key, els)?;
                Some(self.seed_ite(&c, &t, &f))
            }
        }
    }

    fn step_branch(&mut self, env: &mut LowerEnv<'_>, b: &Branch) -> Option<(String, Vec<String>)> {
        let mut guards: Vec<String> = self.lower_branch_bounds(env, &b.bounds)?.into_iter().map(|a| format!("(Test.pure ({a}))")).collect();
        lower_step_terms(env, self, b, &mut guards, false)?;

        let mut transfers = Vec::with_capacity(self.slots.len());
        let slots_snapshot = self.slots.clone();
        for slot in &slots_snapshot {
            let rhs = binding(b, slot.var(), true)?;
            let tr = match slot {
                SlotKind::Scalar { var, .. } => lower_scalar_transfer(env, self, *var, &rhs, false)?,
                SlotKind::Map { var, key, .. } => self.lower_map_transfer(env, *var, key, &rhs)?,
            };
            transfers.push(tr);
        }

        Some((fold_test::<Self>(guards, "conj", true), transfers))
    }

    fn lower_map_transfer(&mut self, env: &mut LowerEnv<'_>, var: VarId, slot_key: &Atom, rhs: &Expr) -> Option<String> {
        env.tick(1)?;
        match shape::map_transfer_shape(var, rhs)? {
            MapTransferShape::Keep => Some("Transfer.keep".into()),
            MapTransferShape::FnConstruct { local, body, .. } => self.with_map_ctor_slot(local, slot_key, |this| {
                let idx = Expr::new(ExprKind::Local(local), body.span);
                this.lower_map_slot_transfer(env, var, &idx, body)
            }),
            MapTransferShape::Except(updates) => {
                let mut result = "Transfer.keep".to_owned();
                for (idx, val) in updates {
                    if let Some(known) = self.resolve_known_atom(env, idx) {
                        if known == *slot_key {
                            result = self.lower_map_slot_transfer(env, var, idx, val)?;
                        }
                    } else {
                        let upd = self.lower_map_slot_transfer(env, var, idx, val)?;
                        let cond = self.slot_index_eq(env, idx, slot_key, false)?;
                        env.tick(cond.len() + upd.len() + result.len())?;
                        result = format!("(Transfer.ite (Test.pure ({cond})) {upd} {result})");
                    }
                }
                Some(result)
            }
            MapTransferShape::Ite { cond, then, els } => {
                let c = lower_test(env, self, cond, false)?;
                let t = self.lower_map_transfer(env, var, slot_key, then)?;
                let f = self.lower_map_transfer(env, var, slot_key, els)?;
                env.tick(c.len() + t.len() + f.len())?;
                Some(format!("(Transfer.ite {c} {t} {f})"))
            }
        }
    }

    fn lower_map_slot_transfer(&mut self, env: &mut LowerEnv<'_>, var: VarId, idx: &Expr, val: &Expr) -> Option<String> {
        env.tick(1)?;
        let update = shape::map_slot_update(env.domains, var, idx, val)?;
        lower_slot_update(env, self, update, false, &mut |env, this, sub| this.lower_map_slot_transfer(env, var, idx, sub))
    }

    fn emit_slot_cmp(&self, env: &mut LowerEnv<'_>, k: usize, op: B, thresh: i128) -> Option<String> {
        match check_cmp_cap(env, self.slots[k].cap(), op, thresh)? {
            CheckedCmp::Const(truth) => Some(pure_bool::<Self>(truth)),
            CheckedCmp::Cmp(ctor, t) => Some(format!("(Test.cmp ⟨{k}, by decide⟩ {ctor} {t} (by decide))")),
        }
    }

    fn lower_slot_nat_set(&self, env: &mut LowerEnv<'_>, k: usize, set: &Expr) -> Option<String> {
        lower_nat_set_with::<Self>(env, set, |env, op, thresh| self.emit_slot_cmp(env, k, op, thresh))
    }

    fn map_slots_for(&self, var: VarId) -> Vec<(usize, Atom)> {
        self.slots
            .iter()
            .enumerate()
            .filter_map(|(k, s)| match s {
                SlotKind::Map { var: v, key, .. } if *v == var => Some((k, key.clone())),
                _ => None,
            })
            .collect()
    }

    fn expand_quant(
        &mut self,
        env: &mut LowerEnv<'_>,
        rest: &[(LocalId, Vec<Atom>)],
        body: &Expr,
        observation: bool,
        out: &mut Vec<String>,
    ) -> Option<()> {
        let Some(((id, atoms), tail)) = rest.split_first() else {
            out.push(lower_test(env, self, body, observation)?);
            return Some(());
        };
        for atom in atoms {
            self.scope.push((*id, atom.clone()));
            let res = self.expand_quant(env, tail, body, observation, out);
            self.scope.pop();
            res?;
        }
        Some(())
    }
}

impl ThresholdBackend for PlainBackend {
    const ALLOW_MAP_DOMAIN: bool = true;
    const TEST_PREFIX: &'static str = "Test";
    const TRANSFER_PREFIX: &'static str = "Transfer";
    const TRUE_ATOM: &'static str = "True";
    const FALSE_ATOM: &'static str = "False";

    fn seed_const(&self, n: i128) -> String {
        n.to_string()
    }

    fn seed_ite(&self, c: &str, t: &str, f: &str) -> String {
        format!("(if {c} then {t} else {f})")
    }

    fn pure_form(&mut self, env: &mut LowerEnv<'_>, e: &Expr, observation: bool) -> Option<String> {
        Some(format!("({})", self.atom(env, e, observation)?))
    }

    fn lower_quant(&mut self, env: &mut LowerEnv<'_>, kind: QuantKind, bounds: &[Bound], body: &Expr, observation: bool) -> Option<String> {
        let mut flat: Vec<(LocalId, Vec<Atom>)> = Vec::new();
        for b in bounds {
            let BoundVars::Many(ids) = &b.vars else { return None };
            let atoms: Vec<Atom> = env.domains.exact_set(&b.set)?.into_iter().collect();
            for &id in ids {
                flat.push((id, atoms.clone()));
            }
        }
        let mut results = Vec::new();
        self.expand_quant(env, &flat, body, observation, &mut results)?;
        let is_all = matches!(kind, QuantKind::Forall);
        Some(fold_test::<Self>(results, if is_all { "conj" } else { "disj" }, is_all))
    }

    fn lower_scalar_cmp(&mut self, env: &mut LowerEnv<'_>, var: VarId, op: B, thresh: i128) -> Option<String> {
        let k = self.slots.iter().position(|s| matches!(s, SlotKind::Scalar { var: v, .. } if *v == var))?;
        self.emit_slot_cmp(env, k, op, thresh)
    }

    fn lower_map_cmp(&mut self, env: &mut LowerEnv<'_>, var: VarId, idx: &Expr, op: B, thresh: i128, observation: bool) -> Option<String> {
        if let Some(known) = self.resolve_known_atom(env, idx) {
            let k = self.slots.iter().position(|s| matches!(s, SlotKind::Map { var: v, key, .. } if *v == var && *key == known))?;
            return self.emit_slot_cmp(env, k, op, thresh);
        }
        let matching = self.map_slots_for(var);
        if matching.is_empty() {
            return None;
        }
        let mut alts = Vec::with_capacity(matching.len());
        for (k, key) in matching {
            let eq = self.slot_index_eq(env, idx, &key, observation)?;
            let cmp = self.emit_slot_cmp(env, k, op, thresh)?;
            alts.push(format!("(Test.conj (Test.pure ({eq})) {cmp})"));
        }
        Some(fold_test::<Self>(alts, "disj", false))
    }

    fn lower_scalar_membership(&mut self, env: &mut LowerEnv<'_>, var: VarId, set: &Expr) -> Option<String> {
        let k = self.slots.iter().position(|s| matches!(s, SlotKind::Scalar { var: v, .. } if *v == var))?;
        self.lower_slot_nat_set(env, k, set)
    }

    fn lower_whole_map_membership(&mut self, env: &mut LowerEnv<'_>, var: VarId, _domain: &Expr, range: &Expr) -> Option<String> {
        let ks: Vec<usize> = self.slots.iter().enumerate().filter_map(|(k, s)| (s.var() == var).then_some(k)).collect();
        let parts = ks.into_iter().map(|k| self.lower_slot_nat_set(env, k, range)).collect::<Option<Vec<_>>>()?;
        Some(fold_test::<Self>(parts, "conj", true))
    }

    fn lower_map_entry_membership(
        &mut self,
        env: &mut LowerEnv<'_>,
        var: VarId,
        idx: &Expr,
        set: &Expr,
        observation: bool,
    ) -> Option<String> {
        if let Some(known) = self.resolve_known_atom(env, idx) {
            let k = self.slots.iter().position(|s| matches!(s, SlotKind::Map { var: v, key, .. } if *v == var && *key == known))?;
            return self.lower_slot_nat_set(env, k, set);
        }
        let matching = self.map_slots_for(var);
        let mut alts = Vec::with_capacity(matching.len());
        for (k, key) in matching {
            let eq = self.slot_index_eq(env, idx, &key, observation)?;
            let mem = self.lower_slot_nat_set(env, k, set)?;
            alts.push(format!("(Test.conj (Test.pure ({eq})) {mem})"));
        }
        Some(fold_test::<Self>(alts, "disj", false))
    }
}

fn fold_prop(props: Vec<String>) -> String {
    props.into_iter().rev().fold("True".to_owned(), |tail, head| format!("({head} ∧ {tail})"))
}
