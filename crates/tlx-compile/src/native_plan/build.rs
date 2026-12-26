//! Emission-independent pre-emission planner (`ARCH-08`).
//!
//! Walks the verified IR once without formatting C text to compute the
//! immutable [`NativePlan`] (native function masks, mixed-mode host regions,
//! call sites, and per-predicate emission modes) consumed identically by both
//! `cgen` and `jit`.

use std::collections::HashSet;
use std::sync::Arc;

use tlx_base::diag::{self, Topic};
use tlx_layout::layout::{bitset_universe, MapDims, SortedMapDims};
use tlx_layout::Shape;

use super::{plan_unrank, Mixed, NativePlan, NativeSet, PredMode, PredPrefix, PrefixCutoff, ProgramIdentity, RegionBuilder};
use crate::enc::mixed::{Region, RegionCtx, RegionInfo};
use crate::exec::refops::RefOpTable;
use crate::inplace::Plan;
use crate::ir::*;
use crate::types::Typing;

/// Why an IR construct cannot compile natively.
pub(super) struct Unsupported(pub(super) String);

impl From<&'static str> for Unsupported {
    fn from(msg: &'static str) -> Self {
        Self(msg.into())
    }
}

pub(super) type R<T> = Result<T, Unsupported>;

pub(super) fn no<T>(msg: impl Into<String>) -> R<T> {
    Err(Unsupported(msg.into()))
}

/// Walk every leaf expression evaluated by an in-place [`Plan`] in exact
/// evaluation order, enforcing the shared structural admission checks
/// (`Copy`/`Bits` encoded operands, `Let` value type under `mixing`,
/// `AtIndex` index-map argument type, `If` boolean condition).
///
/// Shared by [`Planner::plan_into`] and the Cranelift JIT preflight
/// (`jit::Gen::can_plan_into`) so both visit the exact same leaves under
/// identical type rules (`ARCH-08`, `CODE-08`).
pub(crate) fn visit_plan_leaves<'a, E: From<&'static str>>(
    p: &Plan<'a>,
    mixing: bool,
    visit: &mut impl FnMut(&'a Expr) -> Result<(), E>,
) -> Result<(), E> {
    match p {
        Plan::Keep => Ok(()),
        Plan::Copy(e) => {
            if !matches!(e.ty, Ty::Enc(_)) {
                return Err(E::from("boxed update"));
            }
            visit(e)
        }
        Plan::Let { value, body, .. } => {
            if value.ty == Ty::Val && !mixing {
                return Err(E::from("boxed value"));
            }
            visit(value)?;
            visit_plan_leaves(body, mixing, visit)
        }
        Plan::LetHere { value, body, .. } => {
            visit_plan_leaves(value, mixing, visit)?;
            visit_plan_leaves(body, mixing, visit)
        }
        Plan::At { base, update } => {
            visit_plan_leaves(base, mixing, visit)?;
            match update {
                crate::inplace::AtUpdate::Word { value, .. } => visit_plan_leaves(value, mixing, visit),
                crate::inplace::AtUpdate::Bits { value: Some(ve), .. } => visit(ve),
                crate::inplace::AtUpdate::Bits { value: None, .. } => Ok(()),
            }
        }
        Plan::AtIndex { base, arg, map, update } => {
            visit_plan_leaves(base, mixing, visit)?;
            match map {
                IndexMap::IntRange { .. } if arg.ty != Ty::Int => return Err(E::from("non-integer operand")),
                IndexMap::Table(_) if !matches!(arg.ty, Ty::Enc(_)) => return Err(E::from("boxed function argument")),
                IndexMap::IntRange { .. } | IndexMap::Table(_) => visit(arg)?,
            }
            match update {
                crate::inplace::IndexUpdate::Words { value, .. } => visit_plan_leaves(value, mixing, visit),
                crate::inplace::IndexUpdate::Bits { value: Some(ve), .. } => visit(ve),
                crate::inplace::IndexUpdate::Bits { value: None, .. } => Ok(()),
            }
        }
        Plan::If { cond, then, els } => {
            if cond.ty != Ty::Bool {
                return Err(E::from("non-boolean condition"));
            }
            visit(cond)?;
            visit_plan_leaves(then, mixing, visit)?;
            visit_plan_leaves(els, mixing, visit)
        }
        Plan::Concat(parts) => {
            for (_, part) in parts {
                visit_plan_leaves(part, mixing, visit)?;
            }
            Ok(())
        }
        Plan::Insert { set, elem, .. } => {
            visit_plan_leaves(set, mixing, visit)?;
            visit(elem)
        }
        Plan::Bits { a, b, .. } => {
            visit_plan_leaves(a, mixing, visit)?;
            if !matches!(b.ty, Ty::Enc(_)) {
                return Err(E::from("boxed set"));
            }
            visit(b)
        }
    }
}

/// Checked per-function stack-frame byte accounting shared by the planner
/// and `CGen` so stack-budget rejection rules have a single owner (`CODE-08`).
#[derive(Clone, Copy, Debug)]
pub(crate) struct StackBudget {
    bytes: usize,
    limit: usize,
}

impl StackBudget {
    pub(crate) fn new(limit: usize) -> Self {
        Self { bytes: 0, limit }
    }

    pub(crate) fn bytes(&self) -> usize {
        self.bytes
    }

    pub(crate) fn reset(&mut self, limit: usize) {
        self.bytes = 0;
        self.limit = limit;
    }

    pub(crate) fn restore(&mut self, bytes: usize) {
        self.bytes = bytes;
    }

    pub(crate) fn charge_bytes(&mut self, bytes: usize) -> Result<(), String> {
        let Some(next) = self.bytes.checked_add(bytes) else {
            return Err("native stack frame exceeds budget".into());
        };
        if next > self.limit {
            return Err("native stack frame exceeds budget".into());
        }
        self.bytes = next;
        Ok(())
    }

    pub(crate) fn charge_words(&mut self, words: usize) -> Result<(), String> {
        let Some(bytes) = words.checked_mul(8) else {
            return Err("native stack frame exceeds budget".into());
        };
        self.charge_bytes(bytes)
    }

    pub(crate) fn charge_buf(&mut self, words: usize) -> Result<(), String> {
        self.charge_words(words.max(1))
    }
}

/// Validate bitset-element unranking via the shared `plan_unrank` description
/// and charge its scratch words on `budget`, returning the buffer width (`>= 1`).
pub(super) fn check_unrank(ty: &Typing, elem: &Shape, budget: &mut StackBudget) -> Result<usize, String> {
    let plan = plan_unrank(ty, elem)?;
    if plan.scratch_words > 0 {
        budget.charge_words(plan.scratch_words)?;
    }
    Ok(plan.buf_words())
}

/// Build the immutable [`NativePlan`] for `verified` without emitting C text.
pub fn build_plan(verified: &crate::verify::Program<'_>, refops: Option<&RefOpTable>, mixed: Option<&Mixed<'_>>) -> NativePlan {
    let mut p = Planner::new(verified, refops, mixed);
    p.run()
}

pub(super) struct Snapshot {
    stack_bytes: usize,
    regions: usize,
    loop_region: bool,
}

pub(super) struct Planner<'a> {
    pub(super) ty: &'a Typing,
    verified: &'a crate::verify::Program<'a>,
    pub(super) refops: Option<&'a RefOpTable>,
    mixed: Option<&'a Mixed<'a>>,
    pub(super) stack: StackBudget,
    pub(super) temps: Vec<Ty>,
    pub(super) in_enabled: bool,
    in_count: bool,
    pub(super) fn_native: Vec<bool>,
    pub(super) in_fn: bool,
    regions: RegionBuilder,
    pub(super) mixing: bool,
    fn_name: Arc<str>,
    fn_temps: Arc<[Ty]>,
    pub(super) rctx: RegionCtx,
    pub(super) assigned: Vec<bool>,
    nforce: u64,
    mixed_fns: usize,
    stmt_loops: Vec<HashSet<Temp>>,
    loop_region: bool,
}

impl<'a> Planner<'a> {
    fn new(verified: &'a crate::verify::Program<'a>, refops: Option<&'a RefOpTable>, mixed: Option<&'a Mixed<'a>>) -> Self {
        Self {
            ty: verified.typing(),
            verified,
            refops,
            mixed,
            stack: StackBudget::new(crate::MAX_NATIVE_STACK_BYTES),
            temps: Vec::new(),
            in_enabled: false,
            in_count: false,
            fn_native: Vec::new(),
            in_fn: false,
            regions: RegionBuilder::default(),
            mixing: false,
            fn_name: Arc::from(""),
            fn_temps: Arc::from([]),
            rctx: RegionCtx::Action,
            assigned: Vec::new(),
            nforce: 0,
            mixed_fns: 0,
            stmt_loops: Vec::new(),
            loop_region: false,
        }
    }

    fn run(&mut self) -> NativePlan {
        self.plan_functions();
        let mut native = NativeSet::default();

        let (init_ok, init_mixed, init_mixing) = match self.verified.init() {
            Some(f) => self.plan_action(f, RegionCtx::Init, || "Init".into()),
            None => {
                diag::emit_with(Topic::Cgen, || "Init not native: not lowered".to_string());
                (false, false, false)
            }
        };
        native.init = init_ok;
        native.mixed_init = init_mixed;

        let actions = self.verified.actions();
        let mut template_native = Vec::with_capacity(actions.len());
        let mut template_mixed = Vec::with_capacity(actions.len());
        let mut action_mixing = Vec::with_capacity(actions.len());
        for (i, a) in actions.iter().enumerate() {
            let (ok, mixed, mixing) = match a {
                Some(f) => self.plan_action(f, RegionCtx::Action, || format!("action {}", f.name)),
                None => {
                    diag::emit_with(Topic::Cgen, || format!("action #{i} not native: not lowered"));
                    (false, false, false)
                }
            };
            template_native.push(ok);
            template_mixed.push(mixed);
            action_mixing.push(mixing);
        }
        let n_logical = self.verified.logical_action_count();
        native.actions = Vec::with_capacity(n_logical);
        native.mixed_actions = Vec::with_capacity(n_logical);
        for i in 0..n_logical {
            let (ok, mixed) = match self.verified.logical_action_template(i) {
                Some((t, _)) => (template_native[t], template_mixed[t]),
                None => (false, false),
            };
            native.actions.push(ok);
            native.mixed_actions.push(mixed);
        }

        let invariants = self.verified.predicates();
        let mut inv_modes = Vec::with_capacity(invariants.len());
        for p in invariants {
            let (mode, mixed) = self.plan_pred(p, RegionCtx::StatePred, || format!("invariant {}", p.name));
            native.invariants.push(mode != PredMode::Unsupported);
            native.mixed_invariants.push(mixed);
            inv_modes.push(mode);
        }

        let aprops = self.verified.transitions();
        let mut aprop_modes = Vec::with_capacity(aprops.len());
        for p in aprops {
            let (mode, mixed) = self.plan_pred(p, RegionCtx::TransPred, || format!("action property {}", p.name));
            native.action_properties.push(mode != PredMode::Unsupported);
            native.mixed_action_properties.push(mixed);
            aprop_modes.push(mode);
        }

        native.mixed = self.mixed_fns;
        let (regions, sites) = self.regions.finish(self.ty);
        NativePlan {
            native,
            regions,
            sites,
            fn_native: std::mem::take(&mut self.fn_native),
            init_mixing,
            template_native,
            template_mixed,
            action_mixing,
            inv_modes,
            aprop_modes,
            program: Some(ProgramIdentity::of(self.verified)),
        }
    }

    fn plan_functions(&mut self) {
        let n = self.ty.funcs.len();
        self.fn_native = vec![true; n];
        crate::exec::fast::rejection_fixpoint(|| {
            let mut changed = false;
            for i in 0..n {
                if !self.fn_native[i] {
                    continue;
                }
                if let Err(Unsupported(why)) = self.check_function(i) {
                    diag::emit(Topic::Cgen, format_args!("function {} not native: {why}", self.ty.funcs[i].name));
                    self.fn_native[i] = false;
                    changed = true;
                }
            }
            changed
        });
    }

    fn check_function(&mut self, i: usize) -> R<()> {
        let f = self.ty.funcs[i].clone();
        for p in &f.params {
            self.c_ty(f.temps[*p as usize])?;
        }
        if f.ret == Ty::Val {
            return no("boxed result");
        }
        self.reset_with_limit(&f.temps, crate::MAX_NATIVE_FN_STACK_BYTES);
        self.in_fn = true;
        let r = self.expr(&f.body);
        self.in_fn = false;
        r
    }

    fn plan_action(&mut self, f: &ActionFn, ctx: RegionCtx, what: impl FnOnce() -> String) -> (bool, bool, bool) {
        let init = matches!(ctx, RegionCtx::Init);
        let mixing = self.mixed.is_some_and(|m| if init { m.oracle.mixes_action(f) } else { m.oracle.mixes_next(f) });
        let start = self.begin_fn(&f.name, &f.temps, ctx, mixing);
        let r = f
            .params
            .iter()
            .try_for_each(|&p| {
                let ty = f.temps[p as usize];
                if ty == Ty::Val {
                    no("boxed action parameter")
                } else {
                    self.c_ty(ty)
                }
            })
            .and_then(|()| self.charge_stack_words(self.ty.layout.words.max(1)))
            .and_then(|()| self.stmt(&f.body))
            .and_then(|()| self.check_loop_regions());
        let ok = r.is_ok();
        let mixed = ok && self.regions.len() > start;
        self.end_fn(start, ok);
        if let Err(Unsupported(why)) = r {
            diag::emit_with(Topic::Cgen, || format!("{} not native: {why}", what()));
        }
        (ok, mixed, ok && mixing)
    }

    fn plan_pred(&mut self, p: &PredFn, ctx: RegionCtx, what: impl FnOnce() -> String) -> (PredMode, bool) {
        if self.mixed.is_some_and(|m| m.oracle.mixes_pred(p)) {
            let start = self.begin_fn(&p.name, &p.temps, ctx, true);
            let r = self.bool_expr(&p.body).and_then(|()| self.check_loop_regions());
            let ok = r.is_ok();
            let mixed = ok && self.regions.len() > start;
            self.end_fn(start, ok);
            match r {
                Ok(()) => return (PredMode::Mixed, mixed),
                Err(Unsupported(why)) => diag::emit(Topic::Cgen, format_args!("predicate {} not mixed: {why}", p.name)),
            }
        }
        self.reset(&p.temps);
        match self.bool_expr(&p.body) {
            Ok(()) => return (PredMode::Whole, false),
            Err(Unsupported(why)) => diag::emit(Topic::Cgen, format_args!("predicate {} only partly native: {why}", p.name)),
        }
        self.reset(&p.temps);
        match self.pred_prefix(&p.body, 0) {
            Ok(prefix) => (PredMode::Prefix(prefix), false),
            Err(Unsupported(why)) => {
                diag::emit_with(Topic::Cgen, || format!("{} not native: {why}", what()));
                (PredMode::Unsupported, false)
            }
        }
    }

    fn pred_prefix(&mut self, e: &Expr, let_depth: usize) -> R<PredPrefix> {
        let snap = self.snapshot();
        if self.bool_expr(e).is_ok() {
            return Ok(PredPrefix { let_depth, cutoff: PrefixCutoff::Whole });
        }
        self.rollback(snap);
        match &*e.kind {
            ExprKind::And(xs) | ExprKind::Or(xs) => {
                let mut decided = 0;
                for x in xs {
                    let snap = self.snapshot();
                    if self.bool_expr(x).is_ok() {
                        decided += 1;
                    } else {
                        self.rollback(snap);
                        break;
                    }
                }
                if decided == 0 {
                    return no("predicate without a native prefix");
                }
                Ok(PredPrefix { let_depth, cutoff: PrefixCutoff::Leading(decided) })
            }
            ExprKind::Let { value, body, .. } => {
                self.c_ty(value.ty)?;
                self.expr(value)?;
                self.pred_prefix(body, let_depth + 1)
            }
            _ => no("predicate without a native prefix"),
        }
    }

    fn reset(&mut self, temps: &[Ty]) {
        self.reset_with_limit(temps, crate::MAX_NATIVE_STACK_BYTES);
    }

    fn reset_with_limit(&mut self, temps: &[Ty], limit: usize) {
        self.stack.reset(limit);
        self.temps = temps.to_vec();
        self.assigned = vec![false; self.ty.layout.vars.len()];
    }

    fn begin_fn(&mut self, name: &Arc<str>, temps: &[Ty], ctx: RegionCtx, mixing: bool) -> usize {
        self.reset(temps);
        self.mixing = mixing;
        self.loop_region = false;
        self.fn_name = name.clone();
        self.fn_temps = temps.into();
        self.rctx = ctx;
        self.regions.len()
    }

    fn end_fn(&mut self, start: usize, native: bool) {
        if !native {
            self.regions.truncate(start);
        } else if self.regions.len() > start {
            self.mixed_fns += 1;
        }
        self.mixing = false;
    }

    fn check_loop_regions(&self) -> R<()> {
        let init = matches!(self.rctx, RegionCtx::Init);
        if self.loop_region && self.mixed.is_some_and(|m| (!m.loops || init) && m.force == 0) {
            return no("a region in a statement loop depends on the element");
        }
        Ok(())
    }

    pub(super) fn snapshot(&self) -> Snapshot {
        Snapshot { stack_bytes: self.stack.bytes(), regions: self.regions.len(), loop_region: self.loop_region }
    }

    pub(super) fn rollback(&mut self, s: Snapshot) {
        self.stack.restore(s.stack_bytes);
        self.regions.truncate(s.regions);
        self.loop_region = s.loop_region;
    }

    fn charge_stack_bytes(&mut self, bytes: usize) -> R<()> {
        self.stack.charge_bytes(bytes).map_err(Unsupported)
    }

    pub(super) fn charge_stack_words(&mut self, words: usize) -> R<()> {
        self.stack.charge_words(words).map_err(Unsupported)
    }

    pub(super) fn buf(&mut self, words: usize) -> R<()> {
        self.stack.charge_buf(words).map_err(Unsupported)
    }

    pub(super) fn result_buf(&mut self, ty: Ty, what: &str) -> R<usize> {
        let Ty::Enc(sid) = ty else { return no(what) };
        let n = self.words(sid);
        self.buf(n)?;
        Ok(n)
    }

    pub(super) fn words(&self, sid: ShapeId) -> usize {
        self.ty.words(sid) as usize
    }

    pub(super) fn find_sid(&self, s: &Shape) -> R<ShapeId> {
        self.ty.lookup(s).ok_or_else(|| Unsupported("unregistered shape".into()))
    }

    pub(super) fn c_ty(&self, t: Ty) -> R<()> {
        match t {
            Ty::Bool | Ty::Int | Ty::Enc(_) => Ok(()),
            Ty::Val if self.mixing => Ok(()),
            Ty::Val => no("boxed value"),
        }
    }

    pub(super) fn universe(&self, ty: Ty) -> R<u64> {
        let Ty::Enc(sid) = ty else { return no("boxed set") };
        match self.ty.shape(sid) {
            Shape::Set { elem, .. } => bitset_universe(elem).ok_or_else(|| Unsupported("not a bitset".into())),
            _ => no("not a set shape"),
        }
    }

    pub(super) fn map_dims(&self, ty: Ty) -> R<MapDims> {
        let Ty::Enc(sid) = ty else { return no("boxed map") };
        crate::types::map_dims(self.ty.shape(sid)).ok_or_else(|| Unsupported("not a map shape".into()))
    }

    pub(super) fn sorted_map_dims(&self, ty: Ty) -> R<SortedMapDims> {
        let Ty::Enc(sid) = ty else { return no("boxed map") };
        crate::types::sorted_map_dims(self.ty.shape(sid)).ok_or_else(|| Unsupported("not a sorted map shape".into()))
    }

    pub(super) fn is_packed_var(&self, x: &Expr) -> bool {
        let idx = match &*x.kind {
            ExprKind::Var(i) | ExprKind::NextVar(i) => *i as usize,
            _ => return false,
        };
        matches!(self.ty.var_loc(idx), FieldLoc::Bits(_))
    }

    pub(super) fn force_now(&mut self, e: &Expr) -> bool {
        let k = self.mixed.map_or(0, |m| m.force);
        if k == 0 || matches!(&*e.kind, ExprKind::ConstElems { .. } | ExprKind::IntRange(..)) {
            return false;
        }
        self.nforce += 1;
        self.nforce.is_multiple_of(k as u64)
    }

    pub(super) fn loop_start(&self, set: &Expr) -> R<()> {
        if !set.is_typed_source() {
            return no("iteration over a boxed set");
        }
        Ok(())
    }

    fn loop_body(&mut self, bind: Temp, body: &Stmt, f: impl FnOnce(&mut Self) -> R<()>) -> R<()> {
        if !self.mixing {
            return f(self);
        }
        let mut bound = HashSet::from([bind]);
        crate::lower::stmt_bound_temps(body, &mut bound);
        self.stmt_loops.push(bound);
        let r = f(self);
        self.stmt_loops.pop();
        r
    }

    pub(super) fn region_at(&mut self, e: &Expr, call_site: usize) -> R<()> {
        if matches!(&*e.kind, ExprKind::ConstElems { .. } | ExprKind::IntRange(..)) {
            return no("iteration source outside iteration");
        }
        let inputs = crate::lower::free_temps(e);
        if inputs.iter().any(|t| self.stmt_loops.iter().any(|b| b.contains(t))) {
            self.loop_region = true;
        }
        let oracle = self.mixed.expect("regions in mixed mode only").oracle;
        let enabled = self.in_enabled;
        let ctx = if enabled { RegionCtx::Action } else { self.rctx };
        let info = RegionInfo { func: self.fn_name.clone(), enabled, pure: !oracle.expr_volatile(e), reads: oracle.reads(e) };
        let region = Region {
            expr: e.clone(),
            temps: self.fn_temps.clone(),
            inputs: inputs.clone(),
            ctx,
            assigned: self.assigned.as_slice().into(),
            info,
        };
        crate::verify::enforce(crate::verify::region(self.ty, &region)).map_err(Unsupported)?;
        crate::verify::enforce(crate::verify::region_call(&region, &self.temps, e.ty, ctx)).map_err(Unsupported)?;
        self.regions.push(region, call_site);
        if !inputs.is_empty() {
            self.charge_stack_words(inputs.len())?;
        }
        if let Ty::Enc(sid) = e.ty {
            self.buf(self.words(sid))?;
        }
        Ok(())
    }

    pub(super) fn stmt(&mut self, s: &Stmt) -> R<()> {
        match s {
            Stmt::Compose { .. } => return no("action composition uses the compiled executor"),
            Stmt::Stop | Stmt::Emit | Stmt::Error(_) | Stmt::Count(_) => {}
            Stmt::Branches(bs) => {
                for b in bs {
                    self.stmt(b)?;
                }
            }
            Stmt::Guard { cond, then } => {
                self.bool_expr(cond)?;
                self.stmt(then)?;
            }
            Stmt::If { cond, then, els } => {
                self.bool_expr(cond)?;
                self.stmt(then)?;
                self.stmt(els)?;
            }
            Stmt::Then { first, paths } => {
                self.stmt(first)?;
                for path in paths {
                    let outer_assigned = self.assigned.clone();
                    for (a, b) in self.assigned.iter_mut().zip(&path.assigned) {
                        *a |= *b;
                    }
                    let r = self.stmt(&path.rest);
                    self.assigned = outer_assigned;
                    r?;
                }
            }
            Stmt::Let { value, body, .. } => {
                self.expr(value)?;
                self.c_ty(value.ty)?;
                self.stmt(body)?;
            }
            Stmt::ForEach { bind, set, iter, body } => {
                let mode = if self.in_count { None } else { Some(false) };
                let sorted = match iter {
                    IterMode::Enumerate | IterMode::Bound => mode,
                    IterMode::Normalized => return no("streaming normalized enumeration"),
                };
                self.loop_body(*bind, body, |p| p.stmt(body))?;
                self.foreach(*bind, set, sorted)?;
            }
            Stmt::Assign { var, value, body } => {
                if let Some(run) = crate::types::collect_unchanged_run(self.ty, s, |_| false) {
                    let saved: Vec<(usize, bool)> = run.vars.iter().map(|&v| (v, std::mem::replace(&mut self.assigned[v], true))).collect();
                    let r = self.stmt(run.rest);
                    for (v, was) in saved {
                        self.assigned[v] = was;
                    }
                    return r;
                }
                let i = *var as usize;
                let sid = self.ty.var_sid[i];
                match self.ty.var_loc(i) {
                    FieldLoc::Words(_) => {
                        let planned = if value.ty == Ty::Enc(sid) {
                            let snap = self.snapshot();
                            let r = self.plan_into(&crate::inplace::plan(value, self.ty));
                            if r.is_err() {
                                self.rollback(snap);
                            }
                            r.is_ok()
                        } else {
                            false
                        };
                        if !planned {
                            self.encoded(value, sid)?;
                        }
                    }
                    FieldLoc::Bits(_) => match (value.ty, self.ty.shape(sid)) {
                        (Ty::Int, Shape::Int { .. }) | (Ty::Bool, Shape::Bool) => self.expr(value)?,
                        _ => self.encoded(value, sid)?,
                    },
                }
                let was = std::mem::replace(&mut self.assigned[i], true);
                let r = self.stmt(body);
                self.assigned[i] = was;
                r?;
            }
            Stmt::Repeat { bind, set, body, rest, .. } => {
                let saved_count = std::mem::replace(&mut self.in_count, true);
                let body_res = self.loop_body(*bind, body, |p| p.stmt(body));
                self.in_count = saved_count;
                body_res?;
                self.foreach(*bind, set, None)?;
                self.stmt(rest)?;
            }
        }
        Ok(())
    }

    pub(super) fn plan_into(&mut self, p: &Plan) -> R<()> {
        visit_plan_leaves(p, self.mixing, &mut |e| self.expr(e))
    }

    pub(super) fn foreach(&mut self, bind: Temp, set: &Expr, sorted: Option<bool>) -> R<()> {
        if let ExprKind::RefElems(x) = &*set.kind {
            if self.in_fn {
                return no("value store iteration in a compiled function");
            }
            if self.refops.is_none() {
                return no("no value store operation table");
            }
            return self.expr(x);
        }
        if !set.is_typed_source() || sorted == Some(true) {
            if !self.mixing || sorted.is_none() || set.ty != Ty::Val || self.temps[bind as usize] != Ty::Val {
                return no(if sorted == Some(true) { "sorted enumeration" } else { "iteration over a boxed set" });
            }
            return self.expr(set);
        }
        match &*set.kind {
            ExprKind::SortedMapKeys { map, plan } => {
                let Ty::Enc(sid) = map.ty else { return no("sorted map keys of boxed value") };
                let Some(d) = crate::types::sorted_map_dims(self.ty.shape(sid)) else { return no("not a sorted map") };
                self.expr(map)?;
                if plan.is_some() {
                    self.charge_stack_words(d.max_card.max(1))?;
                }
                Ok(())
            }
            ExprKind::OrderedSet { set, .. } => {
                let Ty::Enc(sid) = set.ty else { return no("ordered boxed set") };
                let Shape::Set { elem, max_card, .. } = self.ty.shape(sid).clone() else { return no("ordered non-set") };
                if let Some(u) = bitset_universe(&elem) {
                    self.expr(set)?;
                    let en = check_unrank(self.ty, &elem, &mut self.stack).map_err(Unsupported)?;
                    let u_usize = usize::try_from(u).map_err(|_| Unsupported("native stack frame exceeds budget".into()))?;
                    self.charge_stack_words(u_usize.max(1))?;
                    self.charge_stack_words(en)?;
                    return Ok(());
                }
                self.charge_stack_words(max_card.max(1))?;
                self.expr(set)
            }
            ExprKind::ConstElems { .. } => Ok(()),
            ExprKind::IntRange(lo, hi) => {
                self.int_expr(lo)?;
                self.int_expr(hi)
            }
            ExprKind::Subsets { set: x, .. } => {
                let Ty::Enc(sid) = x.ty else { return no("subsets of a boxed set") };
                let n = self.words(sid);
                self.charge_stack_bytes(64 * 4 * 2)?;
                self.charge_stack_words(n.max(1))?;
                self.expr(x)
            }
            _ => {
                let Ty::Enc(sid) = set.ty else { return no("iteration over a boxed set") };
                let Shape::Set { elem, .. } = self.ty.shape(sid).clone() else { return no("iteration over a non-set") };
                self.expr(set)?;
                if bitset_universe(&elem).is_some() {
                    let kk = check_unrank(self.ty, &elem, &mut self.stack).map_err(Unsupported)?;
                    self.charge_stack_words(kk)?;
                } else {
                    self.find_sid(&elem)?;
                }
                Ok(())
            }
        }
    }
}
