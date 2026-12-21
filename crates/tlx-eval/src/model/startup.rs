//! Checks of constant-valued configuration entries, before state generation.

use std::sync::Arc;

use tlx_sema::hir::{DefKind, Expr, ExprKind, OpRef};
use tlx_sema::Program;
use tlx_value::Value;

use super::{cfg_true_const, def_ref, spec, InterpModel};
use crate::{
    env::Env,
    error::{ConfigErrorKind, EResult, EvalError},
    eval::Ctx,
    interp::Interp,
};

/// A numeric literal in a specification that falls outside TLC's supported
/// 32-bit signed integer domain (integers `> i32::MAX` or decimal/real literals).
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum BadLiteral {
    Big(i128),
    Real(Arc<str>),
}

impl BadLiteral {
    /// TLC's diagnostic message for this unsupported literal.
    pub fn message(&self) -> String {
        match self {
            Self::Big(n) => format!("TLC can't handle a number this big.\n{n}"),
            Self::Real(d) => format!("TLC can't handle real numbers.\n{d}"),
        }
    }
}

/// Reject integer literals outside TLC's 32-bit integer range (`> i32::MAX`)
/// and real/decimal literals anywhere in `prog`'s definitions or assumptions.
pub fn check_supported_literals(prog: &Program) -> Result<(), BadLiteral> {
    fn find(e: &Expr) -> Option<BadLiteral> {
        match &*e.kind {
            ExprKind::Num(n) if *n > i32::MAX as i128 => return Some(BadLiteral::Big(*n)),
            ExprKind::Decimal(d) => return Some(BadLiteral::Real(d.clone())),
            _ => {}
        }
        let mut found = None;
        tlx_sema::visit::children(e, &mut |c| {
            if found.is_none() {
                found = find(c);
            }
        });
        found
    }
    let bodies = prog.defs.iter().flat_map(|d| match &d.kind {
        DefKind::Op(body) => vec![body],
        DefKind::Fn { bounds, body } => bounds.iter().map(|b| &b.set).chain([body]).collect(),
        DefKind::Pending => vec![],
    });
    match bodies.chain(&prog.assumes).find_map(find) {
        Some(bad) => Err(bad),
        None => Ok(()),
    }
}

/// Whether `e` is one of the syntactic atoms TLC's `SpecProcessor` already
/// holds as a `BoolValue` before state generation: a `TRUE`/`FALSE` literal,
/// a boolean `CONSTANT`, or a 0-ary constant-level definition whose startup
/// evaluation yields a boolean.
///
/// Returns `Some((value, display_name))` using the written name of the
/// literal/constant/definition. Compound expressions such as `1 = 2`
/// return `None` so they remain checked as state predicates, matching TLC.
/// A labelled expression is SANY's `LabelNode`, never a pre-evaluated
/// `BoolValue` atom in `SpecProcessor`.
pub(super) fn trivial_bool_conjunct(ip: &Arc<Interp>, e: &Expr) -> Option<(bool, String)> {
    if e.labeled {
        return None;
    }
    match &*e.kind {
        ExprKind::Bool(b) => Some((*b, if *b { "TRUE" } else { "FALSE" }.to_string())),
        ExprKind::Const(c) => match ip.eval(e, &Env::default(), &Ctx::NONE) {
            Ok(Value::Bool(b)) => Some((b, ip.prog.consts[c.idx()].name.to_string())),
            _ => None,
        },
        ExprKind::Apply { op: OpRef::Def(d), args } if args.is_empty() && spec::tlc_has_value(ip, *d) => {
            match ip.eval(e, &Env::default(), &Ctx::NONE) {
                Ok(Value::Bool(b)) => Some((b, ip.prog.defs[d.idx()].name.to_string())),
                _ => None,
            }
        }
        _ => None,
    }
}

/// TLC's SpecProcessor replaces successfully evaluated constant definitions
/// with values. Failed evaluations remain definitions and are checked later
/// on states; in particular, do not turn their errors into startup errors.
pub(super) fn check(ip: &Arc<Interp>) -> EResult<()> {
    for (kind, names) in
        [("invariant", &ip.cfg.invariants), ("constraint", &ip.cfg.constraints), ("action constraint", &ip.cfg.action_constraints)]
    {
        for name in names {
            if cfg_true_const(ip, name) {
                continue;
            }
            let e = def_ref(ip, name)?;
            if let ExprKind::Apply { op: OpRef::Def(d), .. } = &*e.kind {
                if spec::tlc_has_value(ip, *d) {
                    if let Ok(v) = ip.eval(&e, &Env::default(), &Ctx::NONE) {
                        if v != Value::Bool(true) {
                            return Err(EvalError::new(format!("The {kind} of {name} is equal to {v}.")));
                        }
                    }
                }
            }
        }
    }
    // TLC's SpecProcessor.processConfigProps rejects a top-level constant
    // PROPERTY only when its value is FALSE (EC.TLC_CONFIG_ID_HAS_VALUE, exit
    // 151); TRUE is accepted (exit 0) and non-booleans (e.g. 42) are deferred
    // to initial-state evaluation.
    for name in &ip.cfg.properties {
        if cfg_true_const(ip, name) {
            continue;
        }
        let e = def_ref(ip, name)?;
        if let ExprKind::Apply { op: OpRef::Def(d), args } = &*e.kind {
            if args.is_empty() && spec::tlc_has_value(ip, *d) && matches!(ip.eval(&e, &Env::default(), &Ctx::NONE), Ok(Value::Bool(false)))
            {
                return Err(EvalError::config(ConfigErrorKind::PropertyFalse, format!("The property of {name} is equal to FALSE")));
            }
        }
    }
    // Spec.getViewSpec rejects a value, but allows a constant-level
    // definition whose evaluation failed (it has not become a value).
    if let Some(name) = &ip.cfg.view {
        let e = def_ref(ip, name)?;
        if let ExprKind::Apply { op: OpRef::Def(d), .. } = &*e.kind {
            if spec::tlc_has_value(ip, *d) && ip.eval(&e, &Env::default(), &Ctx::NONE).is_ok() {
                return Err(EvalError::new(format!("The view function {name} cannot be a constant.")));
            }
        }
    }
    Ok(())
}

/// The initial predicate of a SPECIFICATION as TLC takes it
/// (`InterpModel::spec_init`).
pub enum SpecInit {
    /// Something to evaluate is left (or the cfg has an INIT).
    Some,
    /// Every conjunct is a trivial boolean atom valued TRUE (or there is none).
    Empty,
    /// The conjunct with this name is a trivial boolean atom valued FALSE.
    TriviallyFalse(String),
}

impl InterpModel {
    /// What is left of the initial predicate of a SPECIFICATION (without
    /// INIT) once TLC drops conjuncts that are trivial boolean atoms valued
    /// TRUE (`TRUE`, boolean `CONSTANT`, or 0-ary constant-level definition):
    /// `SpecProcessor.processConfigSpec` already holds their boolean value;
    /// one valued FALSE makes the spec trivially false
    /// (`EC.TLC_CONFIG_SPEC_IS_TRIVIAL`).
    pub fn spec_init(&self) -> SpecInit {
        let cfg = &self.ip.cfg;
        if cfg.specification.is_none() || cfg.init.is_some() || !self.has_behavior {
            return SpecInit::Some;
        }
        let conjuncts = match &*self.init.kind {
            ExprKind::And(es) if !self.init.labeled => es.as_slice(),
            _ => std::slice::from_ref(&self.init),
        };
        let mut left = false;
        for c in conjuncts {
            match trivial_bool_conjunct(&self.ip, c) {
                Some((true, _)) => {}
                Some((false, cname)) => return SpecInit::TriviallyFalse(cname),
                None => left = true,
            }
        }
        if left {
            SpecInit::Some
        } else {
            SpecInit::Empty
        }
    }

    /// Whether the model checks anything but the assumptions: TLC's
    /// condition for requiring an initial predicate
    /// (SpecProcessor.processSpec: variables, invariants, or implied
    /// initial, action or temporal properties).
    /// (TLC drops an invariant or a property part that is a trivial boolean
    /// atom valued TRUE, see `spec_init`.)
    pub fn checks_states(&self) -> bool {
        let checked = |e: &Expr| !matches!(trivial_bool_conjunct(&self.ip, e), Some((true, _)));
        !self.ip.prog.vars.is_empty()
            || self.invariants.iter().any(checked)
            || self.init_props.iter().any(|(_, e)| checked(e))
            || !self.action_props.is_empty()
            || !self.live.is_empty()
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn load_program(name: &str, body: &str) -> Program {
        let dir = tlx_testkit::TempDir::new(name);
        let path = dir.write(&format!("{name}.tla"), body);
        Program::load(&path, &[]).unwrap()
    }

    #[test]
    fn check_supported_literals_accepts_i32_and_rejects_overflow_and_decimal() {
        let ok =
            load_program("OkLit", "---- MODULE OkLit ----\nEXTENDS Naturals\nVARIABLE x\nInit == x = 2147483647\nNext == x' = x\n====\n");
        assert_eq!(check_supported_literals(&ok), Ok(()));

        let big =
            load_program("BigLit", "---- MODULE BigLit ----\nEXTENDS Naturals\nVARIABLE x\nInit == x = 2147483648\nNext == x' = x\n====\n");
        let err = check_supported_literals(&big).unwrap_err();
        assert_eq!(err, BadLiteral::Big(2_147_483_648));
        assert_eq!(err.message(), "TLC can't handle a number this big.\n2147483648");

        let real =
            load_program("RealLit", "---- MODULE RealLit ----\nEXTENDS Naturals\nVARIABLE x\nInit == x = 1.5\nNext == x' = x\n====\n");
        let err = check_supported_literals(&real).unwrap_err();
        assert_eq!(err, BadLiteral::Real(Arc::from("1.5")));
        assert_eq!(err.message(), "TLC can't handle real numbers.\n1.5");
    }
}
