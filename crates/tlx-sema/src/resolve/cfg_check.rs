//! Semantic validation of TLC `.cfg` constants, substitutions and names.
//!
//! These checks mirror TLC's `SpecProcessor` and live here so the core
//! resolver stays focused on module and definition resolution.

use crate::hir::RootSymbol;

use super::Program;

/// What is wrong with a configuration `<-` substitution (TLC's
/// `SpecProcessor.processSpec` checks; the codes are in the CLI's `out::code`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum CfgSubstError {
    /// TLC_CONFIG_RHS_ID_APPEARED_AFTER_LHS_ID: the right-hand side is also
    /// substituted for.
    RhsAppearedAfterLhs(String),
    /// TLC_CONFIG_WRONG_SUBSTITUTION: the right-hand side is not defined.
    WrongSubstitution { lhs: String, rhs: String },
    /// TLC_CONFIG_WRONG_SUBSTITUTION_NUMBER_OF_ARGS.
    WrongNumberOfArgs { lhs: String, rhs: String },
    /// TLC_CONFIG_ID_DOES_NOT_APPEAR_IN_SPEC: the left-hand side is not a
    /// root constant, a root operator definition, or (module-scoped) an
    /// operator definition of the module.
    IdDoesNotAppear(String),
    /// TLC_NO_MODULES: a module the configuration substitutes in is not part
    /// of the specification.
    NoModules(String),
}

/// What is wrong with a name a configuration section refers to (TLC's
/// `SpecProcessor.processConfig` checks).
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum CfgNameError {
    /// TLC_CONFIG_SPECIFIED_NOT_DEFINED: the spec does not define the name.
    NotDefined { what: &'static str, name: String },
    /// TLC_CONFIG_ID_REQUIRES_NO_ARG: the name takes arguments.
    RequiresNoArg { what: &'static str, name: String },
    /// TLC_CONFIG_ID_HAS_VALUE (an invariant or a specification name), or
    /// TLC_CONFIG_ID_MUST_NOT_BE_CONSTANT (an initial predicate or a
    /// next-state action): the name is a constant with a value.
    IsConstant { what: &'static str, name: String },
    /// TLC_CONFIG_NOT_BOTH_SPEC_AND_INIT: a SPECIFICATION and an INIT/NEXT.
    NotBothSpecAndInit,
}

impl Program {
    /// TLC's check that the configuration assigns a value (or a `<-`
    /// substitution) to every constant the specification declares: the ones of
    /// the root module and of the modules it extends (SANY's
    /// `ModuleNode.getConstantDecls`); the constants of an INSTANCEd module are
    /// substituted at the INSTANCE, so they are not the configuration's
    /// business. Returns the name of the first constant the configuration does
    /// not bind, in declaration order — TLC
    /// (`SpecProcessor.processConfig`) reports one and stops
    /// (EC.TLC_CONFIG_VALUE_NOT_ASSIGNED_TO_CONSTANT_PARAM). A module-scoped
    /// form (`N = [M] v`, `N <- [M] G`) never binds a root constant.
    pub fn check_cfg_constants(&mut self, cfg: &tlx_front::cfg::Config) -> Option<String> {
        let mut bound = vec![false; self.consts.len()];
        for b in &cfg.constants {
            let (name, module) = match b {
                tlx_front::cfg::ConstBinding::Value { name, module, .. } | tlx_front::cfg::ConstBinding::Subst { name, module, .. } => {
                    (name, module)
                }
                tlx_front::cfg::ConstBinding::OpValue { name, .. } => (name, &None),
            };
            if module.is_some() {
                continue;
            }
            if let Some(RootSymbol::Const(c)) = self.lookup_root(name) {
                bound[c.idx()] = true;
            }
        }
        self.consts.iter().zip(&bound).find(|(_, b)| !**b).map(|(c, _)| c.name.to_string())
    }

    /// TLC's checks of the configuration's `<-` substitutions
    /// (`SpecProcessor.processSpec`): the left-hand side must name a root
    /// constant or operator definition (or, module-scoped, an operator
    /// definition of a module the specification uses), the right-hand side
    /// must be defined by the spec, the two must take the same number of
    /// arguments, and the right-hand side must not itself be substituted for.
    /// Returns the first error, in TLC's order (a `NoModules` only after the
    /// other module-scoped errors).
    pub fn check_cfg_substitutions(&mut self, cfg: &tlx_front::cfg::Config) -> Option<CfgSubstError> {
        use tlx_front::cfg::ConstBinding;
        // The names a plain `<-` binds: TLC's `overrides` keys.
        let plain: Vec<(String, String)> = cfg
            .constants
            .iter()
            .filter_map(|b| match b {
                ConstBinding::Subst { name, op, module: None } => Some((name.clone(), op.clone())),
                _ => None,
            })
            .collect();
        let mods: Vec<(String, String, String)> = cfg
            .constants
            .iter()
            .filter_map(|b| match b {
                ConstBinding::Subst { name, op, module: Some(m) } => Some((m.clone(), name.clone(), op.clone())),
                _ => None,
            })
            .collect();
        // The root constants the configuration assigns a value (they are in
        // TLC's `defns` and can be a right-hand side).
        let mut valued: Vec<String> = Vec::new();
        for b in &cfg.constants {
            if let ConstBinding::Value { name, module: None, .. } = b {
                if matches!(self.lookup_root(name), Some(RootSymbol::Const(_))) {
                    valued.push(name.clone());
                }
            }
        }
        // Plain substitutions: TLC walks the root constants, then the root
        // operator definitions, so a left-hand side that is neither is only
        // reported once the walk is over.
        let mut unmatched: Option<String> = None;
        for (lhs, rhs) in &plain {
            let Some(lhs_arity) = self.lhs_arity(lhs) else {
                unmatched.get_or_insert_with(|| lhs.clone());
                continue;
            };
            if plain.iter().any(|(l, _)| l == rhs) {
                return Some(CfgSubstError::RhsAppearedAfterLhs(rhs.clone()));
            }
            match self.defns_arity(rhs, &valued) {
                None => return Some(CfgSubstError::WrongSubstitution { lhs: lhs.clone(), rhs: rhs.clone() }),
                Some(rhs_arity) => {
                    if lhs_arity != rhs_arity {
                        return Some(CfgSubstError::WrongNumberOfArgs { lhs: lhs.clone(), rhs: rhs.clone() });
                    }
                }
            }
        }
        if let Some(lhs) = unmatched {
            return Some(CfgSubstError::IdDoesNotAppear(lhs));
        }
        // Module-scoped substitutions: only the operator definitions of a
        // module the specification loaded can be substituted for.
        let mut unknown: Option<String> = None;
        for (m, lhs, rhs) in &mods {
            if !self.has_module(m) {
                unknown.get_or_insert_with(|| m.clone());
                continue;
            }
            let ds = self.lookup_in_module(m, lhs);
            if ds.is_empty() {
                return Some(CfgSubstError::IdDoesNotAppear(lhs.clone()));
            }
            if mods.iter().any(|(mm, l, _)| mm == m && l == rhs) {
                return Some(CfgSubstError::RhsAppearedAfterLhs(rhs.clone()));
            }
            match self.defns_arity(rhs, &valued) {
                None => return Some(CfgSubstError::WrongSubstitution { lhs: lhs.clone(), rhs: rhs.clone() }),
                Some(rhs_arity) => {
                    if ds.iter().any(|&d| self.def_arity(d) != rhs_arity) {
                        return Some(CfgSubstError::WrongNumberOfArgs { lhs: lhs.clone(), rhs: rhs.clone() });
                    }
                }
            }
        }
        unknown.map(CfgSubstError::NoModules)
    }

    /// The arity of `name` as the left-hand side of a plain `<-`: a root
    /// constant or a root operator definition. `None`: `name` is neither.
    fn lhs_arity(&mut self, name: &str) -> Option<usize> {
        match self.lookup_root(name) {
            Some(RootSymbol::Const(c)) => Some(self.consts[c.idx()].arity),
            Some(RootSymbol::Def(d)) => Some(self.def_arity(d)),
            _ => None,
        }
    }

    /// What the right-hand side of a `<-` denotes in TLC's `defns`: an
    /// operator definition (its arity), or a 0-ary constant with a value.
    /// `None`: not defined.
    fn defns_arity(&mut self, name: &str, valued: &[String]) -> Option<usize> {
        if valued.iter().any(|v| v == name) {
            return Some(0);
        }
        match self.lookup_root(name) {
            Some(RootSymbol::Def(d)) => Some(self.def_arity(d)),
            _ => None,
        }
    }

    /// TLC's checks (`SpecProcessor.processConfig`) of the names the
    /// configuration refers to: each must be a 0-ary operator definition
    /// (a constant with a value, or a name the spec does not define, is an
    /// error). The invariants come first, then the behavior spec, then the
    /// properties, then the constraints — TLC's order.
    pub fn check_cfg_defs(&mut self, cfg: &tlx_front::cfg::Config) -> Option<CfgNameError> {
        for name in &cfg.invariants {
            if let Some(e) = self.cfg_def("invariant", name, cfg, true) {
                return Some(e);
            }
        }
        if cfg.specification.is_some() && (cfg.init.is_some() || cfg.next.is_some()) {
            return Some(CfgNameError::NotBothSpecAndInit);
        }
        if let Some(name) = &cfg.specification {
            if let Some(e) = self.cfg_def("name", name, cfg, false) {
                return Some(e);
            }
        } else {
            if let Some(name) = &cfg.init {
                if let Some(e) = self.cfg_def("initial predicate", name, cfg, false) {
                    return Some(e);
                }
            }
            if let Some(name) = &cfg.next {
                if let Some(e) = self.cfg_def("next state action", name, cfg, false) {
                    return Some(e);
                }
            }
        }
        for name in &cfg.properties {
            if let Some(e) = self.cfg_def("property", name, cfg, true) {
                return Some(e);
            }
        }
        for name in &cfg.constraints {
            if let Some(e) = self.cfg_def("constraint", name, cfg, true) {
                return Some(e);
            }
        }
        for name in &cfg.action_constraints {
            if let Some(e) = self.cfg_def("action constraint", name, cfg, true) {
                return Some(e);
            }
        }
        None
    }

    /// `name` as an INIT/NEXT/SPECIFICATION/INVARIANT/... reference.
    ///
    /// TLC looks the name up in `defns`, which maps a cfg-assigned constant
    /// to its *value* and a `<-`-substituted name to the right-hand side's
    /// binding (operator definition or valued constant). A value of `TRUE`
    /// stands in for the name in an invariant/property/constraint (when
    /// `allow_true_const` is true).
    fn cfg_def(&mut self, what: &'static str, name: &str, cfg: &tlx_front::cfg::Config, allow_true_const: bool) -> Option<CfgNameError> {
        let target = cfg.last_constant_subst(name).unwrap_or(name);
        match self.lookup_root(target) {
            Some(RootSymbol::Def(d)) if self.defs[d.idx()].params.is_empty() => None,
            Some(RootSymbol::Def(_)) => Some(CfgNameError::RequiresNoArg { what, name: name.to_string() }),
            Some(RootSymbol::Const(_))
                if allow_true_const && matches!(cfg.last_constant_value(target), Some(tlx_front::cfg::CfgValue::Bool(true))) =>
            {
                None
            }
            Some(RootSymbol::Const(_)) => Some(CfgNameError::IsConstant { what, name: name.to_string() }),
            _ => Some(CfgNameError::NotDefined { what, name: name.to_string() }),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use tlx_front::cfg::parse_cfg;

    fn load(tag: &str, src: &str) -> (tlx_testkit::TempDir, Program) {
        let dir = tlx_testkit::TempDir::new(tag);
        let root = dir.write("CfgUnit.tla", src);
        let prog = Program::load(&root, &[]).unwrap();
        (dir, prog)
    }

    #[test]
    fn check_cfg_constants_requires_root_bindings_in_declaration_order() {
        let spec = r#"---- MODULE CfgUnit ----
CONSTANT A, B, C
VARIABLE x
Init == x = 0
Next == UNCHANGED x
====
"#;
        let (_dir, mut prog) = load("sema-cfg-check", spec);

        // A module-scoped assignment does not bind the root constant B.
        let cfg = parse_cfg("CONSTANT A = 1\nCONSTANT B = [Missing] 2\n").unwrap();
        assert_eq!(prog.check_cfg_constants(&cfg), Some("B".into()));

        let cfg = parse_cfg("CONSTANT A = 1\nCONSTANT B = 2\nCONSTANT C = 3\n").unwrap();
        assert_eq!(prog.check_cfg_constants(&cfg), None);
    }

    #[test]
    fn check_cfg_defs_rejects_specification_with_init_before_lookup() {
        let spec = r#"---- MODULE CfgUnit ----
VARIABLE x
Init == x = 0
Next == UNCHANGED x
====
"#;
        let (_dir, mut prog) = load("sema-cfg-check-defs", spec);
        let cfg = parse_cfg("SPECIFICATION Missing\nINIT Init\n").unwrap();
        assert_eq!(prog.check_cfg_defs(&cfg), Some(CfgNameError::NotBothSpecAndInit));
    }
}
