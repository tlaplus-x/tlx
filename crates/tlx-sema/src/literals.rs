//! TLC's startup literal audit: integer literals above `i32::MAX` and real
//! number literals are rejected before configuration binding, constant
//! evaluation, or formula classification.

use std::sync::Arc;

use tlx_front::ast;

use crate::hir::{DefKind, Expr, ExprKind};
use crate::Program;

/// A numeric literal in a specification that falls outside TLC's supported
/// 32-bit signed integer domain (integers `> i32::MAX` or decimal/real
/// literals).
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum BadLiteral {
    Big(Arc<str>),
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

fn check_ast_expr(e: &ast::Expr) -> Result<(), BadLiteral> {
    let mut bad = None;
    ast::walk(e, &mut |x| {
        if bad.is_some() {
            return;
        }
        bad = match &*x.kind {
            ast::ExprKind::Num(n) if *n > i32::MAX as i128 => Some(BadLiteral::Big(Arc::from(n.to_string()))),
            ast::ExprKind::BigNum(d) => Some(BadLiteral::Big(d.clone())),
            ast::ExprKind::Decimal(d) => Some(BadLiteral::Real(d.clone())),
            _ => None,
        };
    });
    bad.map_or(Ok(()), Err)
}

fn check_use_body(b: &ast::UseBody) -> Result<(), BadLiteral> {
    for fact in b.facts.iter().chain(&b.defs) {
        if let ast::Fact::Expr(e) = fact {
            check_ast_expr(e)?;
        }
    }
    Ok(())
}

fn check_stmt(s: &ast::Stmt) -> Result<(), BadLiteral> {
    match s {
        ast::Stmt::Expr(e) => check_ast_expr(e),
        ast::Stmt::AssumeProve(ap) => check_assume_prove(ap),
    }
}

fn check_assume_prove(ap: &ast::AssumeProve) -> Result<(), BadLiteral> {
    for a in &ap.assumes {
        match a {
            ast::Assumption::Expr(e) => check_ast_expr(e)?,
            ast::Assumption::New(n) => {
                if let Some(s) = &n.set {
                    check_ast_expr(s)?;
                }
            }
            ast::Assumption::AssumeProve(inner) => check_assume_prove(inner)?,
        }
    }
    check_ast_expr(&ap.prove)
}

fn check_proof_unit(p: &ast::ProofUnit) -> Result<(), BadLiteral> {
    match p {
        ast::ProofUnit::Theorem { stmt, .. } => check_stmt(stmt),
        ast::ProofUnit::UseOrHide(u) => check_use_body(&u.body),
    }
}

fn check_ast_module(m: &ast::Module) -> Result<(), BadLiteral> {
    for u in &m.units {
        match u {
            ast::Unit::Constants(_) | ast::Unit::Variables(_) | ast::Unit::Recursive(_) => {}
            ast::Unit::OpDef(od) => check_ast_expr(&od.body)?,
            ast::Unit::FnDef(fd) => {
                for b in &fd.bounds {
                    check_ast_expr(&b.set)?;
                }
                check_ast_expr(&fd.body)?;
            }
            ast::Unit::Instance(inst) => {
                for (_, e) in &inst.substs {
                    check_ast_expr(e)?;
                }
            }
            ast::Unit::Assume { body, .. } => check_ast_expr(body)?,
            ast::Unit::Theorem { body, .. } => check_ast_expr(body)?,
            // Nested modules are registered in `Program::mods` in load order
            // and walked there as their own module ASTs.
            ast::Unit::Module(_) => {}
        }
    }
    // Theorem statements outside `Unit::Theorem` (unnamed theorems and
    // ASSUME-PROVE statements) live with the proof units; proof bodies are
    // excluded.
    for (_, p) in &m.proofs {
        check_proof_unit(p)?;
    }
    Ok(())
}

fn find_hir(e: &Expr) -> Option<BadLiteral> {
    match &*e.kind {
        ExprKind::Num(n) if *n > i32::MAX as i128 => return Some(BadLiteral::Big(Arc::from(n.to_string()))),
        ExprKind::BigNum(d) => return Some(BadLiteral::Big(d.clone())),
        ExprKind::Decimal(d) => return Some(BadLiteral::Real(d.clone())),
        _ => {}
    }
    let mut found = None;
    crate::visit::children(e, &mut |c| {
        if found.is_none() {
            found = find_hir(c);
        }
    });
    found
}

impl Program {
    /// Reject integer literals outside TLC's 32-bit integer range (`> i32::MAX`)
    /// and real/decimal literals anywhere in the loaded module ASTs, resolved
    /// definitions and assumptions (including CLI `-inv` / `-invlevel`
    /// synthetic definitions).
    pub fn check_supported_literals(&self) -> Result<(), BadLiteral> {
        for m in self.module_asts() {
            check_ast_module(m)?;
        }
        for d in &self.defs {
            match &d.kind {
                DefKind::Op(body) => {
                    if let Some(bad) = find_hir(body) {
                        return Err(bad);
                    }
                }
                DefKind::Fn { bounds, body } => {
                    for b in bounds {
                        if let Some(bad) = find_hir(&b.set) {
                            return Err(bad);
                        }
                    }
                    if let Some(bad) = find_hir(body) {
                        return Err(bad);
                    }
                }
                DefKind::Pending => {}
            }
        }
        for a in &self.assumes {
            if let Some(bad) = find_hir(&a.expr) {
                return Err(bad);
            }
        }
        Ok(())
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
        assert_eq!(ok.check_supported_literals(), Ok(()));

        let big =
            load_program("BigLit", "---- MODULE BigLit ----\nEXTENDS Naturals\nVARIABLE x\nInit == x = 2147483648\nNext == x' = x\n====\n");
        let err = big.check_supported_literals().unwrap_err();
        assert_eq!(err, BadLiteral::Big(Arc::from("2147483648")));
        assert_eq!(err.message(), "TLC can't handle a number this big.\n2147483648");

        let real =
            load_program("RealLit", "---- MODULE RealLit ----\nEXTENDS Naturals\nVARIABLE x\nInit == x = 1.5\nNext == x' = x\n====\n");
        let err = real.check_supported_literals().unwrap_err();
        assert_eq!(err, BadLiteral::Real(Arc::from("1.5")));
        assert_eq!(err.message(), "TLC can't handle real numbers.\n1.5");
    }

    #[test]
    fn check_supported_literals_walks_radix_big_inner_theorem_and_instance() {
        let radix = load_program(
            "RadixBig",
            "---- MODULE RadixBig ----\nEXTENDS Naturals\nVARIABLE x\nInit == x = \\h80000000\nNext == x' = x\n====\n",
        );
        assert_eq!(radix.check_supported_literals().unwrap_err(), BadLiteral::Big(Arc::from("2147483648")));

        let huge = load_program(
            "HugeLit",
            "---- MODULE HugeLit ----\nEXTENDS Naturals\nVARIABLE x\nInit == x = 9999999999999999999999999999999999999999\nNext == x' = x\n====\n",
        );
        assert_eq!(huge.check_supported_literals().unwrap_err(), BadLiteral::Big(Arc::from("9999999999999999999999999999999999999999")));

        let radix_huge = load_program(
            "RadixHuge",
            "---- MODULE RadixHuge ----\nEXTENDS Naturals\nVARIABLE x\nInit == x = \\h80000000000000000000000000000000\nNext == x' = x\n====\n",
        );
        assert_eq!(
            radix_huge.check_supported_literals().unwrap_err(),
            BadLiteral::Big(Arc::from("170141183460469231731687303715884105728"))
        );

        let inner = load_program(
            "InnerBig",
            "---- MODULE InnerBig ----\nEXTENDS Naturals\nVARIABLE x\nInit == x = 0\nNext == x' = x\n---- MODULE Inner ----\nBIG == 2147483648\n====\n====\n",
        );
        assert_eq!(inner.check_supported_literals().unwrap_err(), BadLiteral::Big(Arc::from("2147483648")));

        let theorem = load_program(
            "TheoremBig",
            "---- MODULE TheoremBig ----\nEXTENDS Naturals\nVARIABLE x\nInit == x = 0\nNext == x' = x\nTHEOREM 1 < 2147483648\n====\n",
        );
        assert_eq!(theorem.check_supported_literals().unwrap_err(), BadLiteral::Big(Arc::from("2147483648")));

        let instance = load_program(
            "InstanceBig",
            "---- MODULE InstanceBig ----\nEXTENDS Naturals\nVARIABLE x\nInit == x = 0\nNext == x' = x\n---- MODULE Other ----\nEXTENDS Naturals\nBIG == 1.5\n====\nI == INSTANCE Other\n====\n",
        );
        assert_eq!(instance.check_supported_literals().unwrap_err(), BadLiteral::Real(Arc::from("1.5")));
    }
}
