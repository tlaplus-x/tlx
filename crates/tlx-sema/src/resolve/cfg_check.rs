//! Semantic validation of TLC `.cfg` constants, substitutions and names.
//!
//! These checks mirror TLC's `SpecProcessor` and live here so the core
//! resolver stays focused on module and definition resolution.

use crate::hir::{ConstId, DefId, RootSymbol};

use super::Program;

/// Predefined constant value populated in TLC's `defns` before configuration
/// processing (`SpecProcessor.java:492-497`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CfgPredefined {
    True,
    False,
    Boolean,
}

/// What a `.cfg` substitution target (`<- rhs`) or configuration section name
/// resolves to in the root module scope (mirroring TLC's `SpecProcessor.defns`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CfgRhs {
    /// A root operator or function definition (not overridden to a plain value;
    /// arity-checked when substituted).
    Def(DefId),
    /// A root operator or function definition whose effective unqualified cfg
    /// binding is a plain value (`name = value`; TLC's `defns` holds the value
    /// rather than the `OpDefNode`).
    DefValue(DefId),
    /// A root `CONSTANT` declaration. `assigned` reports whether `cfg`
    /// effectively binds `name` to a plain value (`name = value` via
    /// `Config::effective_constant`, not overwritten by `<-` or `OpValue`).
    Const { id: ConstId, assigned: bool },
    /// One of TLC's predefined boolean values (`TRUE`, `FALSE`, `BOOLEAN`).
    Predefined(CfgPredefined),
}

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
    /// must be defined in `defns` (an operator definition, an assigned root
    /// value, or a predefined `TRUE`/`FALSE`/`BOOLEAN` value), operator
    /// definition targets must take the same number of arguments as the
    /// left-hand side, and the right-hand side must not itself be substituted
    /// for. Returns the first error, in TLC's order (a `NoModules` only after
    /// the other module-scoped errors).
    pub fn check_cfg_substitutions(&mut self, cfg: &tlx_front::cfg::Config) -> Option<CfgSubstError> {
        // Effective substitutions per scope (last directive per key wins,
        // matching TLC's `ModelConfig.overrides` / `modOverrides` tables).
        let plain: Vec<(String, String)> = cfg.effective_plain_substs().into_iter().map(|(l, r)| (l.to_string(), r.to_string())).collect();
        let mods: Vec<(String, String, String)> =
            cfg.effective_mod_substs().into_iter().map(|(m, l, r)| (m.to_string(), l.to_string(), r.to_string())).collect();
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
            if let Some(err) = self.check_rhs_target(cfg, lhs, rhs, rhs, |a| a == lhs_arity) {
                return Some(err);
            }
        }
        if let Some(lhs) = unmatched {
            return Some(CfgSubstError::IdDoesNotAppear(lhs));
        }
        // Module-scoped substitutions: only the operator definitions of a
        // module the specification loaded can be substituted for. Plain
        // substitutions have already updated `defns`, so an RHS bound by a
        // plain `<-` resolves through its plain target.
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
            let effective_rhs = cfg.last_constant_subst(rhs).unwrap_or(rhs);
            let arities: Vec<usize> = ds.iter().map(|&d| self.def_arity(d)).collect();
            if let Some(err) = self.check_rhs_target(cfg, lhs, rhs, effective_rhs, |a| arities.iter().all(|&la| la == a)) {
                return Some(err);
            }
        }
        unknown.map(CfgSubstError::NoModules)
    }

    /// Classify the right-hand side `name` of a `.cfg` `<-` substitution (or
    /// section target) in the root module scope, resolving any referenced root
    /// definition.
    ///
    /// Distinguishes operator/function definitions (`Def`), value-assigned root
    /// definitions (`DefValue`), root constant declarations (`Const { id,
    /// assigned }` via `Config::effective_constant`), and TLC's predefined
    /// boolean values (`Predefined`: `TRUE`, `FALSE`, `BOOLEAN`).
    pub fn cfg_rhs(&mut self, cfg: &tlx_front::cfg::Config, name: &str) -> Option<CfgRhs> {
        use tlx_front::cfg::EffectiveConst;
        match self.lookup_root(name) {
            Some(RootSymbol::Def(d)) => match cfg.effective_constant(name) {
                Some(EffectiveConst::Value(_)) => Some(CfgRhs::DefValue(d)),
                _ => Some(CfgRhs::Def(d)),
            },
            Some(RootSymbol::Const(id)) => {
                Some(CfgRhs::Const { id, assigned: matches!(cfg.effective_constant(name), Some(EffectiveConst::Value(_))) })
            }
            _ => match name {
                "TRUE" => Some(CfgRhs::Predefined(CfgPredefined::True)),
                "FALSE" => Some(CfgRhs::Predefined(CfgPredefined::False)),
                "BOOLEAN" => Some(CfgRhs::Predefined(CfgPredefined::Boolean)),
                _ => None,
            },
        }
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

    /// Validate a substitution's resolved RHS target against the LHS arity(s):
    /// bound values (`Const { assigned: true }`, `DefValue`, `Predefined`) are
    /// accepted independently of operator arity (TLC `SpecProcessor.java:657,739`),
    /// while operator-definition targets (`Def`) must match every LHS arity.
    fn check_rhs_target(
        &mut self,
        cfg: &tlx_front::cfg::Config,
        lhs: &str,
        rhs: &str,
        effective_rhs: &str,
        matches_arity: impl FnOnce(usize) -> bool,
    ) -> Option<CfgSubstError> {
        match self.cfg_rhs(cfg, effective_rhs) {
            Some(CfgRhs::Def(d)) => {
                let rhs_arity = self.def_arity(d);
                (!matches_arity(rhs_arity)).then(|| CfgSubstError::WrongNumberOfArgs { lhs: lhs.to_string(), rhs: rhs.to_string() })
            }
            Some(CfgRhs::Const { assigned: true, .. } | CfgRhs::DefValue(_) | CfgRhs::Predefined(_)) => None,
            Some(CfgRhs::Const { assigned: false, .. }) | None => {
                Some(CfgSubstError::WrongSubstitution { lhs: lhs.to_string(), rhs: rhs.to_string() })
            }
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
    /// TLC looks the name up in `defns`, which maps a cfg-assigned constant or
    /// definition to its *value*, predefined `TRUE`/`FALSE`/`BOOLEAN` to their
    /// values, and a `<-`-substituted name to the right-hand side's binding.
    /// A value of `TRUE` stands in for the name in an invariant/property/
    /// constraint (when `allow_true_const` is true).
    fn cfg_def(&mut self, what: &'static str, name: &str, cfg: &tlx_front::cfg::Config, allow_true_const: bool) -> Option<CfgNameError> {
        let target = cfg.last_constant_subst(name).unwrap_or(name);
        let is_true_value = |n: &str| matches!(cfg.last_constant_value(n), Some(tlx_front::cfg::CfgValue::Bool(true)));
        match self.cfg_rhs(cfg, target) {
            Some(CfgRhs::Def(d)) if self.defs[d.idx()].params.is_empty() => None,
            Some(CfgRhs::Def(_)) => Some(CfgNameError::RequiresNoArg { what, name: name.to_string() }),
            Some(CfgRhs::Predefined(CfgPredefined::True)) if allow_true_const => None,
            Some(CfgRhs::Const { assigned: true, .. } | CfgRhs::DefValue(_)) if allow_true_const && is_true_value(target) => None,
            Some(CfgRhs::Predefined(_) | CfgRhs::Const { .. } | CfgRhs::DefValue(_)) => {
                Some(CfgNameError::IsConstant { what, name: name.to_string() })
            }
            None => Some(CfgNameError::NotDefined { what, name: name.to_string() }),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use tlx_front::cfg::parse_cfg;

    fn load(tag: &str, src: &str) -> (tlx_testkit::TempDir, Program) {
        load_files(tag, "CfgUnit.tla", &[("CfgUnit.tla", src)])
    }

    fn load_files(tag: &str, root_name: &str, files: &[(&str, &str)]) -> (tlx_testkit::TempDir, Program) {
        let dir = tlx_testkit::TempDir::new(tag);
        for (name, src) in files {
            dir.write(name, src);
        }
        let prog = Program::load(&dir.join(root_name), &[]).unwrap();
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

    #[test]
    fn cfg_rhs_classifies_defs_consts_imports_and_plain_value_presence() {
        let ext = r#"---- MODULE ExtMod ----
CONSTANT ExtC
ExtNull == 1
ExtBin(a, b) == a = b
====
"#;
        let anon = r#"---- MODULE AnonMod ----
AnonOp == 2
====
"#;
        let named = r#"---- MODULE NamedMod ----
NamedOnly == 3
====
"#;
        let root = r#"---- MODULE CfgUnit ----
EXTENDS ExtMod
CONSTANT C, D, ParamC(_)
VARIABLE x
INSTANCE AnonMod
NI == INSTANCE NamedMod
NullOp == 10
BinOp(a, b) == a = b
Init == x = NI!NamedOnly
Next == UNCHANGED x
====
"#;
        let (_dir, mut prog) = load_files(
            "sema-cfg-rhs-classify",
            "CfgUnit.tla",
            &[("ExtMod.tla", ext), ("AnonMod.tla", anon), ("NamedMod.tla", named), ("CfgUnit.tla", root)],
        );

        let cfg = parse_cfg(
            "\
CONSTANT D = 1
CONSTANT D = 2
CONSTANT ExtC = 5
CONSTANT C = [NamedMod] 9
CONSTANT ParamC(1) = 2
CONSTANT NullOp = 99
",
        )
        .unwrap();

        let expect_def = |p: &mut Program, name: &str| match p.lookup_root(name) {
            Some(RootSymbol::Def(d)) => CfgRhs::Def(d),
            other => panic!("expected root def {name}, got {other:?}"),
        };
        let expect_const = |p: &mut Program, name: &str, assigned: bool| match p.lookup_root(name) {
            Some(RootSymbol::Const(id)) => CfgRhs::Const { id, assigned },
            other => panic!("expected root const {name}, got {other:?}"),
        };

        for name in ["BinOp", "ExtNull", "ExtBin", "AnonOp"] {
            let expected = expect_def(&mut prog, name);
            assert_eq!(prog.cfg_rhs(&cfg, name), Some(expected), "def {name}");
        }
        // `NullOp = 99` overrides the root definition to a value target in `defns`.
        let null_id = match prog.lookup_root("NullOp") {
            Some(RootSymbol::Def(d)) => d,
            other => panic!("expected root def NullOp, got {other:?}"),
        };
        assert_eq!(prog.cfg_rhs(&cfg, "NullOp"), Some(CfgRhs::DefValue(null_id)));

        // Predefined TLC boolean values (`SpecProcessor.java:492-497`).
        assert_eq!(prog.cfg_rhs(&cfg, "TRUE"), Some(CfgRhs::Predefined(CfgPredefined::True)));
        assert_eq!(prog.cfg_rhs(&cfg, "FALSE"), Some(CfgRhs::Predefined(CfgPredefined::False)));
        assert_eq!(prog.cfg_rhs(&cfg, "BOOLEAN"), Some(CfgRhs::Predefined(CfgPredefined::Boolean)));

        let expected_d = expect_const(&mut prog, "D", true);
        let expected_ext = expect_const(&mut prog, "ExtC", true);
        let expected_c = expect_const(&mut prog, "C", false);
        let expected_param = expect_const(&mut prog, "ParamC", false);
        assert_eq!(prog.cfg_rhs(&cfg, "D"), Some(expected_d));
        assert_eq!(prog.cfg_rhs(&cfg, "ExtC"), Some(expected_ext));
        assert_eq!(prog.cfg_rhs(&cfg, "C"), Some(expected_c));
        assert_eq!(prog.cfg_rhs(&cfg, "ParamC"), Some(expected_param));

        // Effective binding via `Config::effective_constant`: an earlier `=` overwritten by
        // `OpValue` or unqualified `<-` is no longer an effective plain value target.
        let expected_d_unassigned = expect_const(&mut prog, "D", false);
        let expected_ext_unassigned = expect_const(&mut prog, "ExtC", false);
        let overridden_cfg = parse_cfg("CONSTANT D = 1\nCONSTANT D(1) = 2\nCONSTANT ExtC = 5\nCONSTANT ExtC <- NullOp\n").unwrap();
        assert_eq!(prog.cfg_rhs(&overridden_cfg, "D"), Some(expected_d_unassigned));
        assert_eq!(prog.cfg_rhs(&overridden_cfg, "ExtC"), Some(expected_ext_unassigned));

        // Variables, named instances, non-root instance defs, and unknown names return None.
        for name in ["x", "NI", "NamedOnly", "Missing"] {
            assert_eq!(prog.cfg_rhs(&cfg, name), None, "non-rhs {name}");
        }
    }

    #[test]
    fn check_cfg_substitutions_preserves_plain_scoped_imports_chaining_and_order() {
        let ext = r#"---- MODULE ExtMod ----
CONSTANT ExtC
ExtNull == 1
ExtBin(a, b) == a = b
====
"#;
        let anon = r#"---- MODULE AnonMod ----
AnonOp == 2
====
"#;
        let named = r#"---- MODULE NamedMod ----
NamedNull == 3
NamedOther == 4
NamedUn(a) == a = 0
NamedBin(a, b) == a = b
NamedTri(a, b, c) == a = b /\ b = c
====
"#;
        let root = r#"---- MODULE CfgUnit ----
EXTENDS ExtMod
CONSTANT C, D, BinC(_, _)
VARIABLE x
INSTANCE AnonMod
NI == INSTANCE NamedMod
NullOp == 10
UnOp(a) == a = 0
BinOp(a, b) == a = b
TriOp(a, b, c) == a = b /\ b = c
Init == x = NI!NamedNull
Next == UNCHANGED x
====
"#;
        let (_dir, mut prog) = load_files(
            "sema-cfg-subst-matrix",
            "CfgUnit.tla",
            &[("ExtMod.tla", ext), ("AnonMod.tla", anon), ("NamedMod.tla", named), ("CfgUnit.tla", root)],
        );

        // Legal nullary, parameterized, imported, duplicate-assigned constant, and qualified redirects.
        let valid_cfg = parse_cfg(
            "\
CONSTANT D = 1
CONSTANT D = 2
CONSTANT C <- D
CONSTANT ExtC <- AnonOp
CONSTANT BinC <- ExtBin
CONSTANT NullOp <- ExtNull
CONSTANT NamedNull <- [NamedMod] NullOp
CONSTANT NamedBin <- [NamedMod] BinOp
",
        )
        .unwrap();
        assert_eq!(prog.check_cfg_substitutions(&valid_cfg), None);

        // Value targets (TRUE, FALSE, BOOLEAN, assigned constant D, value-assigned def) are
        // accepted independently of operator arity (0, 1, 2, 3, parameterized constants, and
        // module-scoped definitions).
        let value_targets_cfg = parse_cfg(
            "\
CONSTANT D = TRUE
CONSTANT ExtC <- BOOLEAN
CONSTANT C <- TRUE
CONSTANT BinC <- FALSE
CONSTANT NullOp <- FALSE
CONSTANT UnOp <- TRUE
CONSTANT BinOp <- D
CONSTANT TriOp <- BOOLEAN
CONSTANT NamedNull <- [NamedMod] TRUE
CONSTANT NamedUn <- [NamedMod] D
CONSTANT NamedBin <- [NamedMod] FALSE
CONSTANT NamedTri <- [NamedMod] BOOLEAN
",
        )
        .unwrap();
        assert_eq!(prog.check_cfg_substitutions(&value_targets_cfg), None);

        // Value-assigned root definition (`NullOp = TRUE`) is also a value target.
        let def_val_cfg = parse_cfg("CONSTANT NullOp = TRUE\nCONSTANT BinOp <- NullOp\nCONSTANT NamedBin <- [NamedMod] NullOp\n").unwrap();
        assert_eq!(prog.check_cfg_substitutions(&def_val_cfg), None);

        // Module-scoped value binding does not make a root constant assignable as a plain RHS.
        let scoped_val_cfg = parse_cfg("CONSTANT D = [NamedMod] 1\nCONSTANT C <- D\n").unwrap();
        assert_eq!(
            prog.check_cfg_substitutions(&scoped_val_cfg),
            Some(CfgSubstError::WrongSubstitution { lhs: "C".into(), rhs: "D".into() })
        );

        // Unassigned constant, variable, and unknown RHS all produce WrongSubstitution.
        for rhs in ["D", "x", "Missing"] {
            let cfg = parse_cfg(&format!("CONSTANT C <- {rhs}\n")).unwrap();
            assert_eq!(
                prog.check_cfg_substitutions(&cfg),
                Some(CfgSubstError::WrongSubstitution { lhs: "C".into(), rhs: rhs.into() }),
                "plain rhs {rhs}"
            );
        }

        // Plain and module-scoped arity errors remain for genuine operator-definition targets.
        let plain_arity = parse_cfg("CONSTANT BinC <- NullOp\n").unwrap();
        assert_eq!(
            prog.check_cfg_substitutions(&plain_arity),
            Some(CfgSubstError::WrongNumberOfArgs { lhs: "BinC".into(), rhs: "NullOp".into() })
        );
        let plain_op_arity = parse_cfg("CONSTANT BinOp <- NullOp\n").unwrap();
        assert_eq!(
            prog.check_cfg_substitutions(&plain_op_arity),
            Some(CfgSubstError::WrongNumberOfArgs { lhs: "BinOp".into(), rhs: "NullOp".into() })
        );
        let scoped_arity = parse_cfg("CONSTANT NamedBin <- [NamedMod] NullOp\n").unwrap();
        assert_eq!(
            prog.check_cfg_substitutions(&scoped_arity),
            Some(CfgSubstError::WrongNumberOfArgs { lhs: "NamedBin".into(), rhs: "NullOp".into() })
        );

        // Plain and module-scoped chaining both trigger RhsAppearedAfterLhs.
        let plain_chain = parse_cfg("CONSTANT C <- D\nCONSTANT D <- NullOp\n").unwrap();
        assert_eq!(prog.check_cfg_substitutions(&plain_chain), Some(CfgSubstError::RhsAppearedAfterLhs("D".into())));
        let scoped_chain = parse_cfg("CONSTANT NamedNull <- [NamedMod] NamedOther\nCONSTANT NamedOther <- [NamedMod] NullOp\n").unwrap();
        assert_eq!(prog.check_cfg_substitutions(&scoped_chain), Some(CfgSubstError::RhsAppearedAfterLhs("NamedOther".into())));

        // Module-scoped RHS sees the effective plain substitution: `D <- NullOp` puts 0-ary
        // `NullOp` into `defns[D]` (arity mismatch for `NamedBin`), whereas `D <- TRUE` puts
        // value `TRUE` into `defns[D]` (valid for `NamedBin`).
        let mixed_def_cfg = parse_cfg("CONSTANT D = 1\nCONSTANT D <- NullOp\nCONSTANT NamedBin <- [NamedMod] D\n").unwrap();
        assert_eq!(
            prog.check_cfg_substitutions(&mixed_def_cfg),
            Some(CfgSubstError::WrongNumberOfArgs { lhs: "NamedBin".into(), rhs: "D".into() })
        );
        let mixed_val_cfg = parse_cfg("CONSTANT D = 1\nCONSTANT D <- TRUE\nCONSTANT NamedBin <- [NamedMod] D\n").unwrap();
        assert_eq!(prog.check_cfg_substitutions(&mixed_val_cfg), None);

        // Plain unmatched LHS is deferred until after matched plain errors.
        let deferred_unmatched = parse_cfg("CONSTANT UnknownLhs <- NullOp\nCONSTANT BinC <- NullOp\n").unwrap();
        assert_eq!(
            prog.check_cfg_substitutions(&deferred_unmatched),
            Some(CfgSubstError::WrongNumberOfArgs { lhs: "BinC".into(), rhs: "NullOp".into() })
        );
        let only_unmatched = parse_cfg("CONSTANT UnknownLhs <- NullOp\n").unwrap();
        assert_eq!(prog.check_cfg_substitutions(&only_unmatched), Some(CfgSubstError::IdDoesNotAppear("UnknownLhs".into())));

        // Missing module is deferred until after other module-scoped errors.
        let deferred_mod = parse_cfg("CONSTANT Foo <- [NoSuchMod] NullOp\nCONSTANT MissingOp <- [NamedMod] NullOp\n").unwrap();
        assert_eq!(prog.check_cfg_substitutions(&deferred_mod), Some(CfgSubstError::IdDoesNotAppear("MissingOp".into())));
        let only_missing_mod = parse_cfg("CONSTANT Foo <- [NoSuchMod] NullOp\n").unwrap();
        assert_eq!(prog.check_cfg_substitutions(&only_missing_mod), Some(CfgSubstError::NoModules("NoSuchMod".into())));
    }

    #[test]
    fn check_cfg_substitutions_deduplicates_superseded_directives_per_scope() {
        let named = r#"---- MODULE NamedMod ----
NamedBin(a, b) == a = b
====
"#;
        let root = r#"---- MODULE CfgUnit ----
VARIABLE x
NI == INSTANCE NamedMod
NullOp == 10
UnOp(a) == a = 0
BinOp(a, b) == a = b
Init == x = 0 /\ NI!NamedBin(0, 0)
Next == UNCHANGED x
====
"#;
        let (_dir, mut prog) = load_files("sema-cfg-subst-superseded", "CfgUnit.tla", &[("NamedMod.tla", named), ("CfgUnit.tla", root)]);

        // Superseded substitutions (last directive per key wins per scope): stale arity,
        // unknown RHS, and stale chain references are ignored while invalid final RHS or
        // plain `=` after `<-` still fail validation (matching TLC's `overrides` tables).
        for ok_cfg in [
            "CONSTANT UnOp <- NullOp\nCONSTANT UnOp <- TRUE\n",
            "CONSTANT UnOp <- Missing\nCONSTANT UnOp <- TRUE\n",
            "CONSTANT UnOp <- BinOp\nCONSTANT UnOp <- TRUE\nCONSTANT BinOp <- TRUE\n",
            "CONSTANT NamedBin <- [NamedMod] NullOp\nCONSTANT NamedBin <- [NamedMod] TRUE\n",
        ] {
            let cfg = parse_cfg(ok_cfg).unwrap();
            assert_eq!(prog.check_cfg_substitutions(&cfg), None, "superseded ok: {ok_cfg}");
        }
        let invalid_final = parse_cfg("CONSTANT UnOp <- TRUE\nCONSTANT UnOp <- NullOp\n").unwrap();
        assert_eq!(
            prog.check_cfg_substitutions(&invalid_final),
            Some(CfgSubstError::WrongNumberOfArgs { lhs: "UnOp".into(), rhs: "NullOp".into() })
        );
        let subst_plus_val = parse_cfg("CONSTANT UnOp <- NullOp\nCONSTANT UnOp = TRUE\n").unwrap();
        assert_eq!(
            prog.check_cfg_substitutions(&subst_plus_val),
            Some(CfgSubstError::WrongNumberOfArgs { lhs: "UnOp".into(), rhs: "NullOp".into() })
        );
        let invalid_scoped_final = parse_cfg("CONSTANT NamedBin <- [NamedMod] TRUE\nCONSTANT NamedBin <- [NamedMod] NullOp\n").unwrap();
        assert_eq!(
            prog.check_cfg_substitutions(&invalid_scoped_final),
            Some(CfgSubstError::WrongNumberOfArgs { lhs: "NamedBin".into(), rhs: "NullOp".into() })
        );
    }

    #[test]
    fn check_cfg_defs_classifies_predefined_and_substituted_values() {
        let spec = r#"---- MODULE CfgUnit ----
CONSTANT C
VARIABLE x
Init == x = 0
Next == UNCHANGED x
Spec == Init /\ [][Next]_x
Inv == x = 0
Unary(a) == a = 0
====
"#;
        let (_dir, mut prog) = load("sema-cfg-defs-predefined", spec);

        // Substituted or direct `TRUE` is accepted in INVARIANT/PROPERTY/CONSTRAINT/ACTION_CONSTRAINT.
        for cfg_src in [
            "CONSTANT Inv <- TRUE\nINIT Init\nNEXT Next\nINVARIANT Inv\n",
            "CONSTANT C <- TRUE\nINIT Init\nNEXT Next\nINVARIANT C\n",
            "CONSTANT Unary <- TRUE\nINIT Init\nNEXT Next\nINVARIANT Unary\n",
            "CONSTANT Unary = TRUE\nINIT Init\nNEXT Next\nINVARIANT Unary\n",
            "INIT Init\nNEXT Next\nINVARIANT TRUE\nPROPERTY TRUE\nCONSTRAINT TRUE\nACTION_CONSTRAINT TRUE\n",
        ] {
            let cfg = parse_cfg(cfg_src).unwrap();
            assert_eq!(prog.check_cfg_defs(&cfg), None, "cfg: {cfg_src}");
        }

        // `FALSE` / `BOOLEAN` in INVARIANT, or `TRUE` in INIT/NEXT/SPECIFICATION -> IsConstant.
        for (cfg_src, what, name) in [
            ("CONSTANT Inv <- FALSE\nINIT Init\nNEXT Next\nINVARIANT Inv\n", "invariant", "Inv"),
            ("CONSTANT Inv <- BOOLEAN\nINIT Init\nNEXT Next\nINVARIANT Inv\n", "invariant", "Inv"),
            ("INIT Init\nNEXT Next\nINVARIANT FALSE\n", "invariant", "FALSE"),
            ("INIT Init\nNEXT Next\nINVARIANT BOOLEAN\n", "invariant", "BOOLEAN"),
            ("CONSTANT Init <- TRUE\nINIT Init\nNEXT Next\n", "initial predicate", "Init"),
            ("CONSTANT Init = TRUE\nINIT Init\nNEXT Next\n", "initial predicate", "Init"),
            ("INIT TRUE\nNEXT Next\n", "initial predicate", "TRUE"),
            ("CONSTANT Next <- TRUE\nINIT Init\nNEXT Next\n", "next state action", "Next"),
            ("CONSTANT Spec <- TRUE\nSPECIFICATION Spec\n", "name", "Spec"),
        ] {
            let cfg = parse_cfg(cfg_src).unwrap();
            assert_eq!(prog.check_cfg_defs(&cfg), Some(CfgNameError::IsConstant { what, name: name.into() }), "cfg: {cfg_src}");
        }
    }
}
