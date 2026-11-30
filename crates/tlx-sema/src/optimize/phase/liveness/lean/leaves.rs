//! Replace or clean managed reads while recording actor/global slot reads and
//! phase-indexed observations. Shared between plain `FieldCertificate` (which
//! masks managed reads with fresh hole locals) and `FieldSymCertificate` (which
//! preserves managed AST nodes while stripping proved memberships).

use std::collections::BTreeSet;
use std::sync::Arc;

use super::super::super::max_local;
use super::super::{ActionRead, Analysis, Atom, Control, ObsContext, ObsSink, Slot};
use super::{Emitter, Reads};
use crate::{builtins::Builtin as B, hir::*, visit};

/// Replace the single index argument inside a keyed control/slot read
/// (including optional `Prime` wrappers) with `index`.
pub(in crate::optimize::phase::liveness) fn replace_indexed_arg(e: &Expr, index: Option<Expr>) -> Expr {
    let mut out = e.clone();
    if let Some(idx) = index {
        replace_key_arg_in_place(&mut out, idx);
    }
    out
}

fn replace_key_arg_in_place(e: &mut Expr, idx: Expr) {
    match &mut *Arc::make_mut(&mut e.kind) {
        ExprKind::Builtin { op: B::Prime, args } if args.len() == 1 => replace_key_arg_in_place(&mut args[0], idx),
        ExprKind::Field { record, .. } => replace_key_arg_in_place(record, idx),
        ExprKind::FnApp { args, .. } if args.len() == 1 => {
            args[0] = idx;
        }
        _ => {}
    }
}

pub(in crate::optimize::phase::liveness) trait ManagedExprHandler {
    fn fixed_domain(&mut self, e: &Expr) -> Option<Expr>;
    fn control_read(&mut self, e: &Expr, index: Option<Expr>, actor_read: bool) -> Option<Expr>;
    fn slot_read(&mut self, e: &Expr, field: usize, index: Option<Expr>, actor_read: bool) -> Option<Expr>;
    fn control_map(&mut self, e: &Expr) -> Option<Expr>;
}

/// Walk an Init/Next expression, recording actor/global slot reads in `reads`,
/// replacing `is_proved_membership` with `Bool(true)`, failing closed on bare
/// projected or primed managed variables, and delegating leaf rewriting to `h`.
pub(in crate::optimize::phase::liveness) fn walk_managed_expr(
    a: &Analysis<'_>,
    fields: &[Slot],
    e: &Expr,
    allow_managed: bool,
    actor: Option<LocalId>,
    reads: &mut Reads,
    h: &mut impl ManagedExprHandler,
) -> Option<Expr> {
    if a.is_proved_membership(e) {
        return Some(Expr::new(ExprKind::Bool(true), e.span));
    }
    if a.is_fixed_domain_read(e) {
        return allow_managed.then(|| h.fixed_domain(e))?;
    }
    if let Some(index) = a.control_read(e) {
        if !allow_managed {
            return None;
        }
        let actor_read = a.keys.is_none() || index.is_some_and(|i| matches!(&*i.kind, ExprKind::Local(l) if Some(*l) == actor));
        let index = match index {
            Some(idx) => Some(walk_managed_expr(a, fields, idx, allow_managed, actor, reads, h)?),
            None => None,
        };
        return h.control_read(e, index, actor_read);
    }
    if let Some((slot, index)) = a.slot_read(e) {
        if !allow_managed {
            return None;
        }
        let f = fields.iter().position(|x| x == &slot)?;
        let actor_read = a.keys.is_none() || index.is_some_and(|i| matches!(&*i.kind, ExprKind::Local(l) if Some(*l) == actor));
        if actor_read {
            reads.actor[f] = true;
        } else {
            reads.global[f] = true;
        }
        let index = match index {
            Some(idx) => Some(walk_managed_expr(a, fields, idx, allow_managed, actor, reads, h)?),
            None => None,
        };
        return h.slot_read(e, f, index, actor_read);
    }
    if matches!(&*e.kind, ExprKind::Var(v) if a.is_projected_var(*v))
        || matches!(&*e.kind, ExprKind::Builtin { op: B::Prime, .. } if a.mentions_any_managed(e))
    {
        return None;
    }
    if matches!(&*e.kind, ExprKind::Var(v) if matches!(&a.control, Control::Var { var } if *v == *var)) {
        return allow_managed.then(|| h.control_map(e))?;
    }
    let mut result = e.clone();
    let mut valid = true;
    visit::children_mut(&mut result, &mut |child| {
        if let Some(c) = walk_managed_expr(a, fields, child, allow_managed, actor, reads, h) {
            *child = c;
        } else {
            valid = false;
        }
    });
    valid.then_some(result)
}

pub(in crate::optimize::phase::liveness) trait ObsLeafHandler {
    fn fixed_domain(&mut self, e: &Expr) -> Option<Expr>;
    fn control_read(&mut self, e: &Expr, index: Option<Expr>) -> Option<Expr>;
    fn slot_read(&mut self, e: &Expr, field: usize, index: Option<Expr>, allowed: &BTreeSet<Atom>) -> Option<Expr>;
    fn bare_control_var(&mut self, e: &Expr) -> Option<Expr>;
}

/// Walk a state-level observation (`INVARIANT`, `init_props`, `CONSTRAINT`)
/// through `Analysis::walk_obs`, recording phase-narrowed reads in `observed`
/// and delegating leaf rewriting to `handler`.
pub(in crate::optimize::phase::liveness) fn walk_obs_expr<H: ObsLeafHandler>(
    a: &Analysis<'_>,
    fields: &[Slot],
    phases: &[Atom],
    e: &Expr,
    ctx: &ObsContext,
    observed: &mut [Vec<bool>],
    handler: &mut H,
) -> Option<Expr> {
    struct Bridge<'a, H> {
        fields: &'a [Slot],
        phases: &'a [Atom],
        observed: &'a mut [Vec<bool>],
        handler: &'a mut H,
    }
    impl<H: ObsLeafHandler> ObsSink for Bridge<'_, H> {
        fn proved_membership(&mut self, e: &Expr) -> Option<Option<Expr>> {
            Some(Some(Expr::new(ExprKind::Bool(true), e.span)))
        }
        fn fixed_domain(&mut self, e: &Expr) -> Option<Option<Expr>> {
            Some(Some(self.handler.fixed_domain(e)?))
        }
        fn control_read(&mut self, e: &Expr, index: Option<Expr>) -> Option<Option<Expr>> {
            Some(Some(self.handler.control_read(e, index)?))
        }
        fn slot_read(&mut self, e: &Expr, slot: &Slot, index: Option<Expr>, allowed: &BTreeSet<Atom>) -> Option<Option<Expr>> {
            let f = self.fields.iter().position(|x| x == slot)?;
            for (p_idx, p) in self.phases.iter().enumerate() {
                if allowed.contains(p) {
                    self.observed[p_idx][f] = true;
                }
            }
            Some(Some(self.handler.slot_read(e, f, index, allowed)?))
        }
        fn bare_projected_var(&mut self, _e: &Expr, _var: VarId) -> Option<Option<Expr>> {
            None
        }
        fn bare_control_var(&mut self, e: &Expr) -> Option<Option<Expr>> {
            Some(Some(self.handler.bare_control_var(e)?))
        }
    }
    let mut sink = Bridge { fields, phases, observed, handler };
    a.walk_obs(e, ctx, &mut sink, true)?
}

pub(in crate::optimize::phase::liveness) trait ActionExprHandler {
    fn slot_read(&mut self, e: &Expr, field: Option<usize>, key: Option<Expr>, primed: bool, key_scope: bool) -> Option<Expr>;
    fn fixed_domain(&mut self, e: &Expr) -> Option<Expr>;
    fn control_map(&mut self, e: &Expr, ambient: bool) -> Option<Expr>;
}

/// Walk an action-level check (`ACTION_CONSTRAINT` / action `PROPERTY`) using
/// `Analysis::classify_action_read`, recording globally-observed slots and
/// delegating leaf rewriting to `h`.
pub(in crate::optimize::phase::liveness) fn walk_action_expr(
    a: &Analysis<'_>,
    fields: &[Slot],
    e: &Expr,
    observed: &mut [Vec<bool>],
    ambient: bool,
    h: &mut impl ActionExprHandler,
) -> Option<Expr> {
    match a.classify_action_read(e) {
        ActionRead::Slot { slot, key, map_primed, key_primed } => {
            if map_primed && ambient {
                return None;
            }
            let primed = map_primed || ambient;
            let field = match slot {
                None => None,
                Some(slot) => {
                    let f = fields.iter().position(|x| x == &slot)?;
                    for row in observed.iter_mut() {
                        row[f] = true;
                    }
                    Some(f)
                }
            };
            let key_scope = ambient || key_primed;
            if key_primed && ambient {
                return None;
            }
            let key = match key {
                Some(key) => Some(walk_action_expr(a, fields, key, observed, key_scope, h)?),
                None => None,
            };
            h.slot_read(e, field, key, primed, key_scope)
        }
        ActionRead::ProvedMembership => Some(Expr::new(ExprKind::Bool(true), e.span)),
        ActionRead::FixedDomain => h.fixed_domain(e),
        ActionRead::ControlMap => h.control_map(e, ambient),
        ActionRead::BoxAction { action, sub } => {
            let action = walk_action_expr(a, fields, action, observed, ambient, h)?;
            Some(Expr::new(ExprKind::BoxAction { action, sub: sub.clone() }, e.span))
        }
        ActionRead::Unchanged(_) => Some(e.clone()),
        ActionRead::Unsupported => None,
        ActionRead::Recurse => {
            let mut result = e.clone();
            let mut valid = true;
            visit::children_mut(&mut result, &mut |child| {
                if let Some(c) = walk_action_expr(a, fields, child, observed, ambient, h) {
                    *child = c;
                } else {
                    valid = false;
                }
            });
            valid.then_some(result)
        }
    }
}

struct HoleBuilder {
    next: u32,
    holes: Vec<String>,
}

impl HoleBuilder {
    fn new(e: &Expr) -> Option<Self> {
        Some(Self { next: max_local(e).checked_add(1)?, holes: vec![] })
    }

    fn alloc(&mut self, span: Span, desc: String) -> Option<Expr> {
        let local = LocalId(self.next);
        self.next = self.next.checked_add(1)?;
        self.holes.push(format!("{local:?} = {desc}"));
        Some(Expr::new(ExprKind::Local(local), span))
    }
}

impl ManagedExprHandler for HoleBuilder {
    fn fixed_domain(&mut self, e: &Expr) -> Option<Expr> {
        self.alloc(e.span, "fixed domain".into())
    }
    fn control_read(&mut self, e: &Expr, index: Option<Expr>, actor_read: bool) -> Option<Expr> {
        self.alloc(e.span, format!("phase, source key {index:#?}; actor-relative={actor_read}"))
    }
    fn slot_read(&mut self, e: &Expr, field: usize, index: Option<Expr>, actor_read: bool) -> Option<Expr> {
        self.alloc(e.span, format!("data field {field}, source key {index:#?}; actor-relative={actor_read}"))
    }
    fn control_map(&mut self, e: &Expr) -> Option<Expr> {
        self.alloc(e.span, "phase map".into())
    }
}

impl ObsLeafHandler for HoleBuilder {
    fn fixed_domain(&mut self, e: &Expr) -> Option<Expr> {
        self.alloc(e.span, "fixed domain".into())
    }
    fn control_read(&mut self, e: &Expr, index: Option<Expr>) -> Option<Expr> {
        self.alloc(e.span, format!("phase, source key {index:#?}"))
    }
    fn slot_read(&mut self, e: &Expr, field: usize, index: Option<Expr>, allowed: &BTreeSet<Atom>) -> Option<Expr> {
        self.alloc(e.span, format!("data field {field}, source key {index:#?}; phase-guard={allowed:?}"))
    }
    fn bare_control_var(&mut self, e: &Expr) -> Option<Expr> {
        self.alloc(e.span, "phase map".into())
    }
}

impl ActionExprHandler for HoleBuilder {
    fn slot_read(&mut self, e: &Expr, field: Option<usize>, key: Option<Expr>, primed: bool, key_scope: bool) -> Option<Expr> {
        let hole_desc = match field {
            None => if primed { "phase'" } else { "phase" }.to_owned(),
            Some(f) => format!("data field {f}"),
        };
        self.alloc(e.span, format!("{hole_desc}, source key {key:#?}; primed={primed}; key primed={key_scope}"))
    }
    fn fixed_domain(&mut self, e: &Expr) -> Option<Expr> {
        self.alloc(e.span, "fixed domain".into())
    }
    fn control_map(&mut self, e: &Expr, ambient: bool) -> Option<Expr> {
        self.alloc(e.span, format!("phase map; primed={ambient}"))
    }
}

impl Emitter<'_, '_> {
    pub(super) fn leaf(&mut self, e: &Expr, kind: &str, actor: Option<LocalId>, reads: &mut Reads) -> Option<String> {
        let mut holes = HoleBuilder::new(e)?;
        let masked = walk_managed_expr(self.a, &self.fields, e, kind != "initial", actor, reads, &mut holes)?;
        let id = self.atoms.len();
        self.atoms.push(format!("{kind} HIR: {masked:#?}\nRecord holes: {:#?}", holes.holes));
        Some(match kind {
            "initial" => format!("(sem.initial {id} c choice.2)"),
            _ => format!("(sem.{kind} {id} c d choice.2 p input)"),
        })
    }

    pub(super) fn obs_leaf(&mut self, e: &Expr, kind: &str, ctx: &ObsContext, observed: &mut [Vec<bool>]) -> Option<String> {
        let mut holes = HoleBuilder::new(e)?;
        let masked = walk_obs_expr(self.a, &self.fields, &self.phases, e, ctx, observed, &mut holes)?;
        let id = self.atoms.len();
        self.atoms.push(format!("{kind} HIR: {masked:#?}\nRecord holes: {:#?}", holes.holes));
        Some(format!("(sem.observe {id} c p input)"))
    }

    pub(super) fn action_leaf(&mut self, e: &Expr, kind: &str, observed: &mut [Vec<bool>]) -> Option<String> {
        let mut holes = HoleBuilder::new(e)?;
        let masked = walk_action_expr(self.a, &self.fields, e, observed, false, &mut holes)?;
        let id = self.atoms.len();
        self.atoms.push(format!("{kind} HIR: {masked:#?}\nRecord holes: {:#?}", holes.holes));
        Some(format!("(sem.actionTest {id} c d p q input input')"))
    }
}
