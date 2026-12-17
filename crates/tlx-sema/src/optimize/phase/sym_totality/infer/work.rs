//! One work window across mutually recursive shape inference and guard refinement.
//!
//! Refinement helpers use small local inference limits, but must not replenish
//! the enclosing query's work when they infer shapes of nested IF conditions.

use std::cell::Cell;

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
enum Budget {
    #[default]
    Idle,
    Active(usize),
    Exceeded,
}

#[derive(Default)]
pub(in crate::optimize::phase::sym_totality) struct InferenceWork {
    budget: Cell<Budget>,
}

impl InferenceWork {
    pub(in crate::optimize::phase::sym_totality) fn enter(&self, limit: usize) -> Scope<'_> {
        let root = self.budget.get() == Budget::Idle;
        if root {
            self.budget.set(Budget::Active(limit));
        }
        Scope { work: self, root }
    }

    pub(in crate::optimize::phase::sym_totality) fn step(&self) -> bool {
        match self.budget.get() {
            Budget::Idle => unreachable!("inference work requires an active scope"),
            Budget::Active(0) => {
                self.budget.set(Budget::Exceeded);
                false
            }
            Budget::Active(left) => {
                self.budget.set(Budget::Active(left - 1));
                true
            }
            Budget::Exceeded => false,
        }
    }

    /// True only after a step was refused: using exactly the limit is allowed.
    pub(in crate::optimize::phase::sym_totality) fn exceeded(&self) -> bool {
        self.budget.get() == Budget::Exceeded
    }
}

#[must_use = "keep the outer scope alive for the entire query"]
pub(in crate::optimize::phase::sym_totality) struct Scope<'a> {
    work: &'a InferenceWork,
    root: bool,
}

impl Drop for Scope<'_> {
    fn drop(&mut self) {
        if self.root {
            self.work.budget.set(Budget::Idle);
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::hir::*;
    use crate::optimize::phase::sym_totality::{CheckEnv, Shape, TotalityChecker};
    use crate::{builtins::Builtin as B, Program};
    use std::collections::BTreeMap;

    fn builtin(op: B, args: Vec<Expr>) -> Expr {
        Expr::new(ExprKind::Builtin { op, args }, Default::default())
    }

    #[test]
    fn nested_guard_inference_cannot_replenish_outer_work() {
        let dir = tlx_testkit::TempDir::new("inference-work");
        let path = dir.write("Work.tla", "---- MODULE Work ----\nVARIABLE x\nInit == x = 0\nNext == x' = x\n====\n");
        let program = Program::load(&path, &[]).expect("load Work");
        let truth = Expr::new(ExprKind::Bool(true), Default::default());
        let keys = Default::default();
        let checker = TotalityChecker::with_const_info(&program, &[], &keys, BTreeMap::new(), &truth, &truth, None);
        let num = |n| Expr::new(ExprKind::Num(n), Default::default());
        let mut expr = Expr::new(ExprKind::Var(VarId(0)), Default::default());
        // This is the shared DAG produced by normalizing the reported nested
        // LET chain. Each equality refinement used to start fresh 2000-step
        // inference queries on its predecessor, outside the caller's limit.
        for _ in 0..12 {
            expr = Expr::new(
                ExprKind::If { cond: builtin(B::Eq, vec![expr.clone(), num(5)]), then: num(0), els: builtin(B::Plus, vec![expr, num(1)]) },
                Default::default(),
            );
        }
        let env = CheckEnv::default();
        let vars = [Shape::Int(Some((0, 2)))];
        {
            let _scope = checker.inference_work.enter(128);
            let mut steps = crate::optimize::phase::sym_totality::MAX_STEPS;
            assert!(matches!(checker.infer_expr(&expr, false, &vars, &env, &mut steps), Shape::Top));
            assert_eq!(checker.inference_work.budget.get(), Budget::Exceeded);
            assert_eq!(steps, 0, "exhaustion must reach the fixed-point caller");
            let mut unrefined = env.clone();
            let falsehood = Expr::new(ExprKind::Bool(false), Default::default());
            checker.apply_fact(&falsehood, true, false, &mut unrefined);
            assert!(!unrefined.unreachable, "exhausted refinement must not add facts");
        }
        // A completed or refused query cannot poison the next independent one.
        assert_eq!(checker.inference_work.budget.get(), Budget::Idle);
        let tuple = Expr::new(ExprKind::Tuple(vec![num(7)]), Default::default());
        let mut steps = 2;
        assert_eq!(checker.infer_expr(&tuple, false, &vars, &env, &mut steps), Shape::tuple(vec![Shape::Int(Some((7, 7)))]));
        assert_eq!(steps, 0, "a successful query may use exactly its budget");
    }

    #[test]
    fn inference_scope_restores_after_unwinding() {
        let work = InferenceWork::default();
        let result = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
            let _scope = work.enter(3);
            assert!(work.step());
            let _nested = work.enter(100);
            assert_eq!(work.budget.get(), Budget::Active(2));
            panic!("abandon query");
        }));
        assert!(result.is_err());
        assert_eq!(work.budget.get(), Budget::Idle);
    }
}
