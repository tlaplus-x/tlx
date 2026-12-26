//! Pre-emission native plan of a model (`ARCH-08`): which functions are
//! native, which of them call host regions (mixed mode,
//! `docs/mixed-mode.md` §4), and where those regions are called from.
//!
//! [`build_plan`] constructs a [`NativePlan`] directly over the verified IR
//! without formatting C text. Both the C generator (`cgen`) and the
//! Cranelift JIT (`jit`) then consume `&NativePlan` immutably through a
//! [`RegionCursor`], guaranteeing that both backends share identical native
//! sets and interchangeable region tables while allowing `Jit::Only`
//! (`TLX_JIT=1`) to skip C generation completely. `cgen` traverses loop bodies
//! before loop set expressions (matching `Planner`) and checks exact global
//! plan order via [`RegionCursor::finish_exact_order`]; `jit` emits loop
//! headers before loop bodies and checks per-site FIFO order and full region
//! exhaustion via [`RegionCursor::finish`].
//!
//! The decisions shared by the backends live here: which functions may
//! call regions at all (`RegionOracle::mixes_action`/`mixes_pred`), the
//! identity of a call site (`site`), the stack-frame budget (`StackBudget`),
//! and the mixed-mode settings (`Mixed`).

mod build;
mod expr;
mod unrank;

use std::collections::{HashMap, VecDeque};

use crate::enc::mixed::{Reads, Region, RegionTable};
use crate::ir::*;
use crate::lower::Lowerer;
use crate::types::Typing;

pub use build::build_plan;
#[cfg(feature = "jit")]
pub(crate) use build::visit_plan_leaves;
pub(crate) use build::StackBudget;
pub(crate) use expr::{encode_const_words, union_field_descs, union_field_int_descs, UnionFieldDescs};
pub(crate) use unrank::{plan_unrank, UnrankFieldTarget, UnrankKind, UnrankNode};

/// Which functions of a generated library are native (the others return
/// `TLX_UNSUPPORTED`).
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct NativeSet {
    pub init: bool,
    pub actions: Vec<bool>,
    pub invariants: Vec<bool>,
    pub action_properties: Vec<bool>,
    /// Number of native functions calling host regions.
    pub mixed: usize,
    /// Per function: native and calling host regions.
    pub mixed_init: bool,
    pub mixed_actions: Vec<bool>,
    pub mixed_invariants: Vec<bool>,
    pub mixed_action_properties: Vec<bool>,
}

impl NativeSet {
    /// Whether anything at all is native.
    pub fn any(&self) -> bool {
        self.init || [&self.actions, &self.invariants, &self.action_properties].iter().any(|v| v.contains(&true))
    }
}

/// Terminal decision at the end of a `Let`-binding chain in a partial-prefix
/// predicate (`PredMode::Prefix`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum PrefixCutoff {
    /// The entire expression after `let_depth` `Let` bindings compiles natively.
    Whole,
    /// Only the first `leading` (`>= 1`) operands of a top-level `And` / `Or`
    /// after `let_depth` `Let` bindings compile natively; remaining operands
    /// return `TLX_UNSUPPORTED`.
    Leading(usize),
}

/// Planned partial-prefix selection for a predicate: descend through exactly
/// `let_depth` nested `ExprKind::Let` bindings, then emit `cutoff`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct PredPrefix {
    pub(crate) let_depth: usize,
    pub(crate) cutoff: PrefixCutoff,
}

/// Validated terminal body of a [`PredPrefix`] after unwrapping its `Let` chain.
pub(crate) enum PredPrefixTarget<'a> {
    Whole(&'a Expr),
    Leading { and: bool, arms: &'a [Expr] },
}

impl PredPrefix {
    /// Unwrap `let_depth` nested `ExprKind::Let` bindings and validate `cutoff`,
    /// returning the ordered `(temp, value)` bindings and terminal target
    /// shared by both C and Cranelift JIT emitters (`ARCH-08`).
    pub(crate) fn unwrap_lets_and_arms<'a>(&self, mut e: &'a Expr) -> Result<(Vec<(Temp, &'a Expr)>, PredPrefixTarget<'a>), &'static str> {
        let mut lets = Vec::with_capacity(self.let_depth);
        for _ in 0..self.let_depth {
            let ExprKind::Let { temp, value, body } = &*e.kind else {
                return Err("planned predicate prefix expected Let");
            };
            lets.push((*temp, value));
            e = body;
        }
        let target = match self.cutoff {
            PrefixCutoff::Whole => PredPrefixTarget::Whole(e),
            PrefixCutoff::Leading(decided) => {
                let (and, xs) = match &*e.kind {
                    ExprKind::And(xs) => (true, xs),
                    ExprKind::Or(xs) => (false, xs),
                    _ => return Err("planned predicate prefix expected And/Or"),
                };
                if decided == 0 || decided > xs.len() {
                    return Err("planned predicate prefix cutoff out of range");
                }
                PredPrefixTarget::Leading { and, arms: &xs[..decided] }
            }
        };
        Ok((lets, target))
    }
}

/// How a predicate (invariant or action property) was planned for native emission.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum PredMode {
    /// Not natively compilable: emit an `UNSUPPORTED` stub.
    Unsupported,
    /// Whole predicate compiled with mixed-mode enabled (may call host regions).
    Mixed,
    /// Whole predicate compiled natively without mixed mode.
    Whole,
    /// Leading natively compilable prefix with exact planned cutoff.
    Prefix(PredPrefix),
}

/// Identity of the borrowed `verify::Program` whose `Expr` addresses appear in
/// [`NativePlan::sites`]. Checked before a backend consumes the plan so a plan
/// built for one program cannot be paired with another.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct ProgramIdentity {
    typing: usize,
    init: usize,
    actions: (usize, usize),
    dispatch: Option<(usize, usize, usize)>,
    predicates: (usize, usize),
    transitions: (usize, usize),
}

impl ProgramIdentity {
    pub(crate) fn of(p: &crate::verify::Program<'_>) -> Self {
        Self {
            typing: p.typing() as *const Typing as usize,
            init: p.init().map_or(0, |f| f as *const ActionFn as usize),
            actions: (p.actions().as_ptr() as usize, p.actions().len()),
            dispatch: p.dispatch().map(|d| (d.entries.as_ptr() as usize, d.entries.len(), d.param_words.as_ptr() as usize)),
            predicates: (p.predicates().as_ptr() as usize, p.predicates().len()),
            transitions: (p.transitions().as_ptr() as usize, p.transitions().len()),
        }
    }
}

/// The pre-emission plan of a library: its native functions, the host regions
/// they call (empty without mixed mode) and, per region, its call site.
///
/// `sites` stores tagged `&Expr` addresses (`site`) valid for the borrowed
/// `verify::Program` that built this plan; `program` pins that program
/// identity so backends (`cgen`, `jit`) refuse mismatched programs before
/// consulting `sites` (see `docs/unsafe-audit.md`).
pub struct NativePlan {
    pub native: NativeSet,
    pub regions: RegionTable,
    /// Per region: where it is called from (`site`), for backends to make
    /// the same calls in exact plan order.
    pub sites: Vec<usize>,
    /// Per compiled function (`Typing::funcs`): whether it is native.
    pub(crate) fn_native: Vec<bool>,
    /// Whether `init` was planned with mixed mode enabled.
    pub(crate) init_mixing: bool,
    /// Per action template (`Program::actions`): whether it is native.
    pub(crate) template_native: Vec<bool>,
    /// Per action template (`Program::actions`): whether it calls host regions.
    pub(crate) template_mixed: Vec<bool>,
    /// Per action template (`Program::actions`): whether it was planned with mixed mode enabled.
    pub(crate) action_mixing: Vec<bool>,
    /// Per invariant: emission mode selected by planning.
    pub(crate) inv_modes: Vec<PredMode>,
    /// Per action property: emission mode selected by planning.
    pub(crate) aprop_modes: Vec<PredMode>,
    /// Program whose IR node addresses are stored in `sites` (`None` only in
    /// synthetic unit tests).
    pub(crate) program: Option<ProgramIdentity>,
}

impl NativePlan {
    /// Verify that `verified` is the same program this plan was built for
    /// (and that its region table and site list agree).
    pub(crate) fn verify_for(&self, verified: &crate::verify::Program<'_>) -> Result<(), String> {
        if let Some(expected) = self.program {
            if expected != ProgramIdentity::of(verified) {
                return Err("native plan was built for a different verified program".into());
            }
        }
        crate::verify::enforce(self.regions.verify_typing(verified.typing()))?;
        if self.sites.len() != self.regions.len() {
            return Err("region plan site count mismatch".into());
        }
        Ok(())
    }

    /// Create a [`RegionCursor`] consuming this plan's regions immutably.
    pub(crate) fn cursor(&self) -> Option<RegionCursor<'_>> {
        (!self.regions.is_empty()).then(|| RegionCursor::from_table_and_sites(&self.regions, &self.sites))
    }
}

// Packing `convert as usize` into bit 0 of an `Expr` pointer requires `Expr`
// to be at least 2-byte aligned so bit 0 of every valid `&Expr` address is 0.
const _: () = assert!(std::mem::align_of::<Expr>() >= 2, "native_plan::site requires Expr alignment >= 2");

/// The call site of a region: the address of the IR node it evaluates
/// (valid while the lowered `ir::Program` owned across `build_plan` ->
/// `cgen`/`jit` lives), with bit 0 set for the encoding of the node's value
/// in another representation (`encoded`).
pub fn site(e: &Expr, convert: bool) -> usize {
    e as *const Expr as usize | convert as usize
}

/// What code generation needs to know about regions beyond their IR.
pub trait RegionOracle {
    /// The state variables region `e` reads (None: unknown).
    fn reads(&self, e: &Expr) -> Option<Reads>;
    /// Whether running `s` / evaluating `e` may evaluate a side-effecting
    /// or nondeterministic builtin (R4: such a function is not mixed, as a
    /// failed run is redone by the interpreter).
    fn stmt_volatile(&self, s: &Stmt) -> bool;
    fn expr_volatile(&self, e: &Expr) -> bool;
    /// `stmt_volatile`, not counting output (Print/PrintT): the host holds
    /// an action's output back until its native run succeeds.
    fn stmt_volatile_beyond_output(&self, s: &Stmt) -> bool {
        self.stmt_volatile(s)
    }

    /// Whether Init `f` may call regions.
    fn mixes_action(&self, f: &ActionFn) -> bool {
        !self.stmt_volatile(&f.body)
    }

    /// Whether an action `f` (not Init) may call regions: its regions may
    /// print (the host holds the output back until the run succeeds,
    /// `EncModel::run_action`).
    fn mixes_next(&self, f: &ActionFn) -> bool {
        !self.stmt_volatile_beyond_output(&f.body)
    }

    /// Whether a predicate `p` may call regions.
    fn mixes_pred(&self, p: &PredFn) -> bool {
        !self.expr_volatile(&p.body)
    }
}

impl RegionOracle for Lowerer<'_> {
    fn reads(&self, e: &Expr) -> Option<Reads> {
        self.expression_summary(e).reads
    }
    fn stmt_volatile(&self, s: &Stmt) -> bool {
        Lowerer::stmt_volatile(self, s)
    }
    fn expr_volatile(&self, e: &Expr) -> bool {
        self.expression_summary(e).effects.volatile
    }
    fn stmt_volatile_beyond_output(&self, s: &Stmt) -> bool {
        Lowerer::stmt_volatile_beyond_output(self, s)
    }
}

/// Mixed-mode planning settings.
pub struct Mixed<'a> {
    pub oracle: &'a dyn RegionOracle,
    /// Testing (`TLX_MIXED_FORCE=k`): also make every k-th expression that
    /// could compile natively a region (0: none), to exercise region calls on
    /// specs that are natively compilable.
    pub force: u32,
    /// Also mix functions with regions in statement loops that depend on
    /// the element (see `Planner::check_loop_regions`; the compiled tier
    /// always does).
    pub loops: bool,
}

/// The regions of a plan being made, with their call sites (kept in
/// step: region `i` is called from `sites[i]`).
#[derive(Default)]
pub(crate) struct RegionBuilder {
    regions: Vec<Region>,
    sites: Vec<usize>,
}

impl RegionBuilder {
    pub(crate) fn len(&self) -> usize {
        self.regions.len()
    }

    /// Add a region called from `site`; returns its id.
    pub(crate) fn push(&mut self, region: Region, site: usize) -> usize {
        self.regions.push(region);
        self.sites.push(site);
        self.regions.len() - 1
    }

    /// Drop the regions made since there were `len`.
    pub(crate) fn truncate(&mut self, len: usize) {
        self.regions.truncate(len);
        self.sites.truncate(len);
    }

    /// The region table and the call sites.
    pub(crate) fn finish(&mut self, ty: &Typing) -> (RegionTable, Vec<usize>) {
        (RegionTable::new(ty, std::mem::take(&mut self.regions)), std::mem::take(&mut self.sites))
    }
}

/// The regions of a plan not called yet, by call site: both C and JIT backends
/// take each region where they reach its call site, and must take all of them
/// in exact plan order.
pub(crate) struct RegionCursor<'t> {
    pub(crate) table: &'t RegionTable,
    /// The regions not called yet, by call site (in region id order).
    at: HashMap<usize, VecDeque<u32>>,
    /// Regions taken so far, in order, so speculative emission can roll back.
    taken: Vec<(usize, u32)>,
}

impl<'t> RegionCursor<'t> {
    fn from_table_and_sites(table: &'t RegionTable, sites: &[usize]) -> RegionCursor<'t> {
        let mut at: HashMap<usize, VecDeque<u32>> = HashMap::new();
        for (rid, site) in sites.iter().enumerate() {
            at.entry(*site).or_default().push_back(rid as u32);
        }
        RegionCursor { table, at, taken: Vec::with_capacity(sites.len()) }
    }

    /// Region calls made so far.
    pub(crate) fn calls(&self) -> usize {
        self.taken.len()
    }

    /// Record a rollback mark for speculative emission (`CGen::snapshot`).
    pub(crate) fn checkpoint(&self) -> usize {
        self.taken.len()
    }

    /// Restore all regions taken since `mark` back to the front of their queues.
    pub(crate) fn rollback(&mut self, mark: usize) {
        while self.taken.len() > mark {
            let (site, rid) = self.taken.pop().expect("taken length checked");
            self.at.entry(site).or_default().push_front(rid);
        }
    }

    /// Whether a region (still) has its call site at `site`.
    pub(crate) fn has(&self, site: usize) -> bool {
        self.at.get(&site).is_some_and(|q| !q.is_empty())
    }

    /// Whether a region (still) is called at `e` (either site of it).
    #[cfg(any(feature = "jit", test))]
    pub(crate) fn has_at(&self, e: &Expr) -> bool {
        self.has(site(e, false)) || self.has(site(e, true))
    }

    /// The next region called at `site` (`has`).
    pub(crate) fn take(&mut self, site: usize) -> u32 {
        let rid = self.at.get_mut(&site).and_then(VecDeque::pop_front).expect("a region at the site");
        self.taken.push((site, rid));
        rid
    }

    /// Err unless every region of the plan was called exactly once at its
    /// planned call site (in FIFO order per site).
    pub(crate) fn finish(&self, backend: &str) -> Result<(), String> {
        let left: usize = self.at.values().map(VecDeque::len).sum();
        if left > 0 || self.calls() != self.table.len() {
            return Err(format!("the {backend} code calls {} of the {} planned host regions", self.calls(), self.table.len()));
        }
        Ok(())
    }

    /// Like [`Self::finish`], and also requires regions to have been visited
    /// in exact global plan order (`0..table.len()`), as `CGen` does.
    pub(crate) fn finish_exact_order(&self, backend: &str) -> Result<(), String> {
        self.finish(backend)?;
        for (expected, &(_, rid)) in self.taken.iter().enumerate() {
            if rid as usize != expected {
                return Err(format!("the {backend} code called planned host region {rid} where region {expected} was expected"));
            }
        }
        Ok(())
    }
}

#[cfg(test)]
#[path = "native_plan_tests.rs"]
mod tests;
