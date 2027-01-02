//! `.cfg` constant-substitution and definition/builtin/value override
//! resolution, redirect tables, and [`CfgOverrideResolver`] used by
//! [`super::sym_norm::SymNormalizer`].

use std::collections::{BTreeMap, HashMap, HashSet};
use std::sync::Arc;

use tlx_front::cfg::{CfgValue, Config, ConstBinding};

use crate::hir::{ConstId, DefId, Expr, ExprKind, RootSymbol, Span};
use crate::{builtins::Builtin as B, Program};

use super::cert::OpenCert;
use super::const_subst::{attach_const_subst_obligation, canonical_expr_repr, cfg_value_repr};
use super::hir_util::def_is_recursive;

const MAX_REDIRECT_WORK: usize = 100_000;

/// Resolved target of a zero-arity `CONSTANT C <- target` `.cfg` substitution.
#[derive(Clone, Copy, Debug)]
pub(in crate::optimize::phase) enum ConstSubstTarget {
    PureBuiltin(B, Span),
    Def(DefId),
    Const(ConstId),
}

/// One `.cfg` definition, value, builtin, or parameterized-constant override
/// actually lowered: the optional `[Mod]` qualifier, replaced name, configured
/// replacement name, concrete argument tuple, and alpha-canonical HIR of the
/// expansion (cross-checked against an independent re-derivation from `cfg`).
pub(in crate::optimize::phase) struct AppliedOverride {
    pub(super) module: Option<String>,
    pub(super) name: String,
    pub(super) target: String,
    pub(super) args: Vec<Expr>,
    pub(super) applied: String,
}

impl AppliedOverride {
    pub(super) fn display_name(&self) -> String {
        match &self.module {
            Some(m) => format!("[{m}]{}", self.name),
            None => self.name.clone(),
        }
    }
}

type OverrideOrigin = (Option<String>, String);

/// The `.cfg` definition overrides a certified normalization must apply,
/// mirroring `bind_cfg` (`tlx-eval/src/interp/cfg.rs`): `F <- G` replaces every
/// definition SANY represents by `F`'s node (the copies of an `INSTANCE`d
/// module, but not an `I!F` entry node of its own, docs/compat.md D-23), while
/// module-scoped `F <- [M] G` and `F = [M] val` replace `F` in every context of
/// module `M` together with its entry definitions (`I!F`).
///
/// Every entry is strictly *single-hop*, matching TLC / `bind_cfg`: any target
/// that itself carries a definition, value, or builtin override would be
/// detached onto a fresh original-body clone at runtime, so `cfg_def_redirects`
/// declines (`None`) whenever a definition or constant substitution targets an
/// overridden definition or a top-level `.cfg` section carries a module-scoped
/// override. Also returns `None` for unresolved modules/symbols,
/// parameterized-instance overrides, arity mismatches, conflicting/ambiguous
/// bindings, redirect cycles, or impure/recursive replacement bodies.
pub(crate) struct CfgRedirects {
    /// Definitions replaced by `F <- G` or `F <- [M] G`.
    pub defs: HashMap<DefId, DefId>,
    /// Builtin operators replaced through the definition that carries them.
    /// HIR references to such an operator are `ExprKind::Builtin` /
    /// `OpRef::Builtin` nodes without a definition id, so the replacement has
    /// to be applied by operator as well as by node.
    pub builtins: HashMap<B, (DefId, DefId)>,
    /// Zero-arity definitions replaced by a configured literal (`Def = value`
    /// or `Def = [M] value`), keyed by every copy/entry the runtime binds.
    pub values: HashMap<DefId, Arc<CfgValue>>,
    /// Source `(module, name)` `.cfg` binding that owns each overridden `DefId`.
    origins: HashMap<DefId, OverrideOrigin>,
}

impl CfgRedirects {
    /// The configured literal a zero-arity use of `id` evaluates to, together
    /// with the definition that carries the binding. Because `cfg_def_redirects`
    /// declines whenever a redirect target is itself overridden, this lookup is
    /// strictly single-hop.
    pub(super) fn value_of(&self, id: DefId) -> Option<(DefId, &Arc<CfgValue>)> {
        self.values.get(&id).map(|v| (id, v))
    }

    /// Whether `target` carries a definition, value, or builtin override in this
    /// table (meaning `bind_cfg` would detach a substitution targeting it onto
    /// an un-overridden original-body clone).
    fn target_overridden(&self, program: &Program, target: DefId) -> bool {
        self.defs.contains_key(&target)
            || self.values.contains_key(&target)
            || program.defs[target.idx()].builtin.is_some_and(|b| self.builtins.contains_key(&b))
    }

    /// Whether a call of `id` runs a configured replacement instead of the
    /// definition's own body, so a syntactic rewrite of that body (`CHOOSE` or
    /// sum folds, opaque recursive walks) must not intercept it.
    pub(super) fn replaces_body(&self, id: DefId) -> bool {
        self.defs.contains_key(&id) || self.values.contains_key(&id)
    }
}

fn record_origin(origins: &mut HashMap<DefId, OverrideOrigin>, d: DefId, origin: &OverrideOrigin) -> Option<()> {
    match origins.insert(d, origin.clone()) {
        Some(prev) if prev != *origin => None,
        _ => Some(()),
    }
}

fn collect_subst_redirects(
    program: &Program,
    cfg: &Config,
    raw: &mut HashMap<DefId, DefId>,
    builtin_raw: &mut HashMap<B, (DefId, DefId)>,
    origins: &mut HashMap<DefId, OverrideOrigin>,
) -> Option<()> {
    for b in &cfg.constants {
        let ConstBinding::Subst { name, op, module } = b else { continue };
        let (targets, origin) = match module {
            Some(m) => (program.lookup_resolved_in_module(m, name)?, (Some(m.clone()), name.clone())),
            None => {
                let Some(RootSymbol::Def(lhs)) = program.lookup_resolved_root(name) else { continue };
                (program.resolved_def_copies(lhs)?, (None, name.clone()))
            }
        };
        let Some(RootSymbol::Def(target)) = program.lookup_resolved_root(op) else { return None };
        for d in targets {
            if program.def_inst_arity(d) != 0 {
                return None;
            }
            if let Some(bop) = program.defs[d.idx()].builtin {
                match builtin_raw.insert(bop, (d, target)) {
                    Some((_, prev_target)) if prev_target != target => return None,
                    Some(_) if module.is_none() => return None,
                    _ => {}
                }
            }
            match raw.insert(d, target) {
                // Two bindings of the same node must agree (`last wins` would
                // hide the earlier body from this analysis).
                Some(prev) if prev != target => return None,
                _ => {}
            }
            record_origin(origins, d, &origin)?;
        }
    }
    Some(())
}

fn collect_value_redirects(
    program: &Program,
    cfg: &Config,
    raw: &HashMap<DefId, DefId>,
    values: &mut HashMap<DefId, Arc<CfgValue>>,
    origins: &mut HashMap<DefId, OverrideOrigin>,
) -> Option<()> {
    // `Def = value` / `Def = [M] value`: the runtime binds the literal to the
    // OpDefNode every copy shares (`bind_cfg` -> `bind_value`), so a zero-arity
    // use evaluates to the literal instead of the source body. A definition
    // bound both ways is ambiguous (`def_value` and `def_redirect` are separate
    // maps in `bind_cfg`); the certified path refuses it rather than guess.
    for b in &cfg.constants {
        let ConstBinding::Value { name, value, module } = b else { continue };
        let (targets, origin) = match module {
            Some(m) => (program.lookup_resolved_in_module(m, name)?, (Some(m.clone()), name.clone())),
            None => {
                let Some(RootSymbol::Def(lhs)) = program.lookup_resolved_root(name) else { continue };
                (program.resolved_def_copies(lhs)?, (None, name.clone()))
            }
        };
        let value = Arc::new(value.clone());
        for d in targets {
            // A standard-module builtin definition (`Nat`, `Int`, `EmptyBag`, ...)
            // is referenced as `ExprKind::Builtin`, not `Apply{Def}`, so this
            // lowering could not splice the literal in and would silently certify
            // the un-overridden builtin. Refuse rather than certify the wrong model.
            if program.defs[d.idx()].builtin.is_some() || program.def_total_arity(d) != 0 || raw.contains_key(&d) {
                return None;
            }
            match values.insert(d, value.clone()) {
                Some(prev) if *prev != *value => return None,
                _ => {}
            }
            record_origin(origins, d, &origin)?;
        }
    }
    Some(())
}

pub(crate) fn cfg_def_redirects(program: &Program, cfg: &Config) -> Option<CfgRedirects> {
    use crate::builtins::Effect;
    let mut raw: HashMap<DefId, DefId> = HashMap::new();
    let mut builtin_raw: HashMap<B, (DefId, DefId)> = HashMap::new();
    let mut values: HashMap<DefId, Arc<CfgValue>> = HashMap::new();
    let mut origins: HashMap<DefId, OverrideOrigin> = HashMap::new();
    collect_subst_redirects(program, cfg, &mut raw, &mut builtin_raw, &mut origins)?;
    collect_value_redirects(program, cfg, &raw, &mut values, &mut origins)?;

    let target_overridden = |target: DefId| {
        raw.contains_key(&target)
            || values.contains_key(&target)
            || program.defs[target.idx()].builtin.is_some_and(|b| builtin_raw.contains_key(&b))
    };

    // Single-hop invariant (matching TLC / `bind_cfg`): decline whenever any
    // definition redirect targets a definition that is itself overridden (so
    // `bind_cfg` would detach it onto a fresh un-overridden original-body clone).
    let mut out: HashMap<DefId, DefId> = HashMap::with_capacity(raw.len());
    for (&lhs, &target) in &raw {
        if target_overridden(target) {
            return None;
        }
        let terminal = &program.defs[target.idx()];
        if program.def_inst_arity(target) != 0 || program.def_total_arity(target) != program.def_total_arity(lhs) {
            return None;
        }
        if let Some(op) = terminal.builtin {
            if op.metadata().effect != Effect::Pure {
                return None;
            }
        }
        out.insert(lhs, target);
    }

    // Same single-hop check for 0-ary and parameterized CONSTANT substitutions
    // (`CONSTANT C <- G` / `CONSTANT F(_) <- G`): if `G` carries any override,
    // `bind_cfg` detaches `C`/`F` onto `G`'s un-overridden original body, which
    // certified normalization over `&Program` cannot represent as `G`.
    for (lhs_name, rhs_name) in cfg.effective_plain_substs() {
        let Some(RootSymbol::Const(c)) = program.lookup_resolved_root(lhs_name) else { continue };
        match program.lookup_resolved_root(rhs_name) {
            Some(RootSymbol::Def(target)) if target_overridden(target) => return None,
            Some(RootSymbol::Const(_)) => {
                if let Some((_, terminal)) = resolve_const_subst_chain(program, cfg, c) {
                    match terminal {
                        ConstSubstTarget::Def(target) if target_overridden(target) => return None,
                        ConstSubstTarget::PureBuiltin(op, _) if builtin_raw.contains_key(&op) => return None,
                        _ => {}
                    }
                }
            }
            _ => {}
        }
    }

    // Top-level `.cfg` sections evaluate their original body directly when
    // carrying only a module-scoped override (`Interp::section_def`). Decline
    // reductions so certified normalization never splices the `[M]` override
    // into a top-level section.
    for sec_name in cfg.section_names() {
        let effective = cfg.last_constant_subst(sec_name).unwrap_or(sec_name);
        if let Some(RootSymbol::Def(sec_def)) = program.lookup_resolved_root(effective) {
            if origins.get(&sec_def).is_some_and(|(m, _)| m.is_some()) {
                return None;
            }
        }
    }

    let resolved = CfgRedirects { defs: out, builtins: builtin_raw, values, origins };
    let mut budget = MAX_REDIRECT_WORK;
    if !resolved.defs.values().all(|&target| super::sym_totality::def_is_pure(program, cfg, &resolved, target, &mut budget)) {
        return None;
    }
    for (op, &(_, target)) in &resolved.builtins {
        let arity = op.metadata().arity;
        // A variadic builtin, or one used at a different arity, cannot be
        // spliced for a call site without changing its meaning.
        if arity < 0 || program.defs[target.idx()].params.len() != arity as usize {
            return None;
        }
        if op.metadata().effect != Effect::Pure {
            return None;
        }
    }
    // A value-overridden body never runs, so only a redirect into a body that
    // does run can reintroduce a recursive replacement target.
    if resolved.defs.values().any(|&target| !resolved.values.contains_key(&target) && def_is_recursive(program, target)) {
        return None;
    }
    Some(resolved)
}

/// Resolve the RHS symbol name of a `.cfg` `<-` substitution into something a
/// normalizer can splice: a pure builtin, a non-`LET` root definition of any
/// arity, or a zero-arity constant. Arity agreement with the replaced symbol is
/// the caller's check; an operator itself is not a value here.
pub(in crate::optimize::phase) fn resolve_override_name(program: &Program, target: &str) -> Option<ConstSubstTarget> {
    match program.lookup_resolved_root(target)? {
        RootSymbol::Def(did) => {
            let d = &program.defs[did.idx()];
            if program.def_is_let(did) {
                return None;
            }
            if let Some(op) = d.builtin {
                (op.metadata().effect == crate::builtins::Effect::Pure).then_some(ConstSubstTarget::PureBuiltin(op, d.span))
            } else {
                Some(ConstSubstTarget::Def(did))
            }
        }
        RootSymbol::Const(other) if program.consts[other.idx()].arity == 0 => Some(ConstSubstTarget::Const(other)),
        _ => None,
    }
}

/// Resolve a `.cfg` substitution RHS symbol name into a pure zero-arity builtin,
/// non-`LET` zero-arity root definition, or zero-arity constant.
pub(in crate::optimize::phase) fn resolve_const_subst_name(program: &Program, target: &str) -> Option<ConstSubstTarget> {
    match resolve_override_name(program, target)? {
        ConstSubstTarget::Def(did) if !program.defs[did.idx()].params.is_empty() => None,
        target => Some(target),
    }
}

/// Resolve a zero-arity constant's last `.cfg` substitution target.
pub(in crate::optimize::phase) fn resolve_const_subst_target(program: &Program, cfg: &Config, c: ConstId) -> Option<ConstSubstTarget> {
    if program.consts[c.idx()].arity != 0 {
        return None;
    }
    let target = cfg.last_constant_subst(&program.consts[c.idx()].name)?;
    resolve_const_subst_name(program, target)
}

/// Follow a chain of zero-arity `CONSTANT C <- C2 <- ...` substitutions until a
/// terminal `PureBuiltin`, `Def`, or un-substituted `Const`, rejecting cycles.
pub(in crate::optimize::phase) fn resolve_const_subst_chain(
    program: &Program,
    cfg: &Config,
    c: ConstId,
) -> Option<(Vec<ConstId>, ConstSubstTarget)> {
    let mut seen = vec![c];
    let mut cur = c;
    loop {
        match resolve_const_subst_target(program, cfg, cur)? {
            ConstSubstTarget::Const(other) => {
                if seen.contains(&other) {
                    return None;
                }
                seen.push(other);
                if cfg.last_constant_subst(&program.consts[other.idx()].name).is_some() {
                    cur = other;
                } else {
                    return Some((seen, ConstSubstTarget::Const(other)));
                }
            }
            terminal => return Some((seen, terminal)),
        }
    }
}

/// Single source of truth for `.cfg` constant-substitution and definition,
/// builtin, and value override lookup, arity validation, site recording, and
/// certificate obligation attachment in [`super::sym_norm::SymNormalizer`].
pub(in crate::optimize::phase) struct CfgOverrideResolver<'a> {
    program: &'a Program,
    cfg: Option<&'a Config>,
    const_stack: Vec<ConstId>,
    expanded_substs: BTreeMap<ConstId, String>,
    /// `.cfg` definition, builtin, and value overrides the runtime would apply;
    /// `None` when `cfg` is absent or has an override the certified path refuses,
    /// in which case lowering an operator definition fails closed when `cfg` is present.
    redirect: Option<CfgRedirects>,
    expanded_overrides: Vec<AppliedOverride>,
    override_keys: HashSet<(Option<String>, String, Vec<String>)>,
}

impl<'a> CfgOverrideResolver<'a> {
    pub(in crate::optimize::phase) fn new(program: &'a Program, cfg: Option<&'a Config>) -> Self {
        Self {
            program,
            cfg,
            const_stack: Vec::new(),
            expanded_substs: BTreeMap::new(),
            redirect: cfg.and_then(|cfg| cfg_def_redirects(program, cfg)),
            expanded_overrides: Vec::new(),
            override_keys: HashSet::new(),
        }
    }

    pub(in crate::optimize::phase) fn cfg(&self) -> Option<&'a Config> {
        self.cfg
    }

    pub(in crate::optimize::phase) fn builtin_override(&self, op: B) -> Option<(DefId, DefId)> {
        self.redirect.as_ref()?.builtins.get(&op).copied()
    }

    /// The configured literal a zero-arity use of `id` evaluates to, with the
    /// definition that carries the binding.
    pub(in crate::optimize::phase) fn value_override(&self, id: DefId) -> Option<(DefId, Arc<CfgValue>)> {
        let (owner, value) = self.redirect.as_ref()?.value_of(id)?;
        Some((owner, value.clone()))
    }

    /// Look up a definition redirect for `id`. Returns `None` when `cfg` is
    /// present and contained an uncertifiable override (failing closed); returns
    /// `Some(target)` otherwise (with `target == id` when unredirected).
    pub(in crate::optimize::phase) fn resolve_def_target(&self, id: DefId) -> Option<DefId> {
        if self.cfg.is_none() {
            return Some(id);
        }
        let redirect = self.redirect.as_ref()?;
        Some(*redirect.defs.get(&id).unwrap_or(&id))
    }

    pub(in crate::optimize::phase) fn replaces_body(&self, id: DefId) -> bool {
        self.redirect.as_ref().is_some_and(|r| r.replaces_body(id))
    }

    /// Lower a zero-arity use of a definition the configuration binds to a
    /// literal (`Def = value` or `Def = [M] value`) to that literal and record
    /// the applied override.
    pub(in crate::optimize::phase) fn apply_value_def(
        &mut self,
        id: DefId,
        owner: DefId,
        value: Arc<CfgValue>,
        args: &[Expr],
    ) -> Option<Expr> {
        // The runtime returns the bound value for every call of the node, but
        // the certified path only models the zero-arity form.
        if !args.is_empty() {
            return None;
        }
        let leaf = Expr::new(ExprKind::CfgLiteral(value.clone()), self.program.defs[owner.idx()].span);
        let (module, name) = self.redirect.as_ref()?.origins.get(&id)?.clone();
        let target = if owner == id { cfg_value_repr(&value) } else { self.program.defs[owner.idx()].name.to_string() };
        self.record_override(module, name, target, args, &leaf)?;
        Some(leaf)
    }

    /// Resolve a parameterized `CONSTANT F(_, ...) <- Def` application and check
    /// arity agreement with the replacement definition, failing closed when the
    /// cfg has uncertifiable overrides or the target is itself overridden.
    pub(in crate::optimize::phase) fn resolve_param_const_override(&self, c: ConstId) -> Option<(String, DefId)> {
        let redirect = self.redirect.as_ref()?;
        let info = &self.program.consts[c.idx()];
        let name = info.name.to_string();
        let target_name = self.cfg?.last_constant_subst(&name)?;
        let ConstSubstTarget::Def(target) = resolve_override_name(self.program, target_name)? else {
            return None;
        };
        if redirect.target_overridden(self.program, target) || self.program.defs[target.idx()].params.len() != info.arity {
            return None;
        }
        Some((name, target))
    }

    pub(in crate::optimize::phase) fn has_const_subst(&self, c: ConstId) -> bool {
        let info = &self.program.consts[c.idx()];
        info.arity == 0 && self.cfg.is_some_and(|cfg| cfg.last_constant_subst(&info.name).is_some())
    }

    pub(in crate::optimize::phase) fn const_subst_target(&self, c: ConstId) -> Option<ConstSubstTarget> {
        let redirect = self.redirect.as_ref()?;
        let target = resolve_const_subst_target(self.program, self.cfg?, c)?;
        match target {
            ConstSubstTarget::Def(d) if redirect.target_overridden(self.program, d) => None,
            ConstSubstTarget::PureBuiltin(op, _) if redirect.builtins.contains_key(&op) => None,
            _ => Some(target),
        }
    }

    pub(in crate::optimize::phase) fn push_const(&mut self, c: ConstId) -> bool {
        if self.const_stack.contains(&c) {
            return false;
        }
        self.const_stack.push(c);
        true
    }

    pub(in crate::optimize::phase) fn pop_const(&mut self) {
        self.const_stack.pop();
    }

    pub(in crate::optimize::phase) fn extend_const_stack(&mut self, seen: &[ConstId]) {
        self.const_stack.extend_from_slice(seen);
    }

    /// Record one applied override use site, deduplicated by the optional
    /// `[Mod]` qualifier, replaced name, and canonical argument tuple.
    pub(in crate::optimize::phase) fn record_override(
        &mut self,
        module: Option<String>,
        name: String,
        target: String,
        args: &[Expr],
        result: &Expr,
    ) -> Option<()> {
        let key = (module.clone(), name.clone(), args.iter().map(|a| canonical_expr_repr(self.program, a)).collect::<Option<Vec<_>>>()?);
        if self.override_keys.insert(key) {
            let applied = canonical_expr_repr(self.program, result)?;
            self.expanded_overrides.push(AppliedOverride { module, name, target, args: args.to_vec(), applied });
        }
        Some(())
    }

    /// Record a definition-to-definition override (`lhs -> target`).
    pub(in crate::optimize::phase) fn record_def_override(
        &mut self,
        lhs: DefId,
        target: DefId,
        args: &[Expr],
        result: &Expr,
    ) -> Option<()> {
        let (module, name) = self.redirect.as_ref()?.origins.get(&lhs)?.clone();
        let target_name = self.program.defs[target.idx()].name.to_string();
        self.record_override(module, name, target_name, args, result)
    }

    /// Record one applied zero-arity `CONSTANT C <- target` canonical expansion.
    pub(in crate::optimize::phase) fn record_const_subst(&mut self, c: ConstId, res: &Expr) -> bool {
        let Some(repr) = canonical_expr_repr(self.program, res) else {
            return false;
        };
        match self.expanded_substs.get(&c) {
            Some(prev) => prev == &repr,
            None => {
                self.expanded_substs.insert(c, repr);
                true
            }
        }
    }

    /// Re-derive a zero-arity `Def = value` or `Def = [M] value` binding from
    /// the configuration alone: the canonical HIR of the configured literal, or
    /// `None` when the binding is not a value assignment on a zero-arity
    /// non-builtin definition.
    pub(in crate::optimize::phase) fn expand_declared_value_override(
        program: &Program,
        cfg: &Config,
        module: Option<&str>,
        name: &str,
        args: &[Expr],
    ) -> Option<String> {
        if !args.is_empty() {
            return None;
        }
        let value = cfg.last_def_value_in(module, name)?;
        match module {
            Some(m) => {
                let ds = program.lookup_resolved_in_module(m, name)?;
                if ds.iter().any(|&d| program.defs[d.idx()].builtin.is_some() || program.def_total_arity(d) != 0) {
                    return None;
                }
            }
            None => {
                let Some(RootSymbol::Def(d)) = program.lookup_resolved_root(name) else { return None };
                if program.defs[d.idx()].builtin.is_some() || !program.defs[d.idx()].params.is_empty() {
                    return None;
                }
            }
        }
        Some(cfg_value_repr(value))
    }

    /// Re-derive a `.cfg` definition or parameterized-constant override from
    /// the configuration alone using the caller's fresh normalizer callback.
    pub(in crate::optimize::phase) fn expand_declared_override(
        program: &Program,
        cfg: &Config,
        module: Option<&str>,
        name: &str,
        args: &[Expr],
        apply_fresh_def: impl FnOnce(DefId, &[Expr]) -> Option<Expr>,
    ) -> Option<String> {
        let redirect = cfg_def_redirects(program, cfg)?;
        if let Some(repr) = Self::expand_declared_value_override(program, cfg, module, name, args) {
            return Some(repr);
        }
        let target = cfg.last_subst_in(module, name)?;
        let ConstSubstTarget::Def(target) = resolve_override_name(program, target)? else { return None };
        if redirect.target_overridden(program, target) {
            return None;
        }
        if let Some(m) = module {
            let ds = program.lookup_resolved_in_module(m, name)?;
            let target_arity = program.def_total_arity(target);
            if ds.iter().any(|&d| program.def_inst_arity(d) != 0 || program.def_total_arity(d) != target_arity) {
                return None;
            }
        }
        let expanded = apply_fresh_def(target, args)?;
        canonical_expr_repr(program, &expanded)
    }

    /// Re-derive a zero-arity `CONSTANT C <- target` chain from `cfg` + `program`
    /// using the caller's fresh normalizer callbacks for builtin and def terminals.
    pub(in crate::optimize::phase) fn expand_declared_const_subst(
        program: &Program,
        cfg: &Config,
        c: ConstId,
        expand_builtin: impl FnOnce(&[ConstId], B, Span) -> Option<Expr>,
        expand_def: impl FnOnce(&[ConstId], DefId) -> Option<Expr>,
    ) -> Option<String> {
        let (seen, terminal) = resolve_const_subst_chain(program, cfg, c)?;
        let resolved = match terminal {
            ConstSubstTarget::PureBuiltin(op, span) => expand_builtin(&seen, op, span)?,
            ConstSubstTarget::Const(other) => Expr::new(ExprKind::Const(other), Span::default()),
            ConstSubstTarget::Def(id) => expand_def(&seen, id)?,
        };
        canonical_expr_repr(program, &resolved)
    }

    /// Validate all recorded `.cfg` constant substitutions and overrides against
    /// independent re-derivations from `cfg` + `program`, append structured Lean
    /// obligations to `cert`, and close the certificate namespace once.
    pub(in crate::optimize::phase) fn attach_const_subst(
        &self,
        cert: OpenCert,
        declare: impl Fn(ConstId) -> Option<String>,
        declare_override: impl Fn(Option<&str>, &str, &[Expr]) -> Option<String>,
    ) -> Option<String> {
        attach_const_subst_obligation(
            self.program,
            self.cfg?,
            &self.expanded_substs,
            &self.expanded_overrides,
            declare,
            declare_override,
            cert,
        )
    }
}
