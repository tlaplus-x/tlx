//! One work window across mutually recursive totality checking, shape inference,
//! assignment collection, and guard refinement.
//!
//! Refinement helpers use small local inference limits, but must not replenish
//! the enclosing query's work when they infer shapes or narrow nested conditions.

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

    fn make_checker<'a>(program: &'a Program, keys: &'a crate::optimize::phase::equiv_sym::MovedKeys, truth: &Expr) -> TotalityChecker<'a> {
        TotalityChecker::with_const_info(program, &[], keys, BTreeMap::new(), truth, truth, None)
    }

    fn root_op_body(program: &mut Program, name: &str) -> Expr {
        let Some(RootSymbol::Def(did)) = program.lookup_root(name) else {
            panic!("missing root def {name}");
        };
        match &program.defs[did.idx()].kind {
            DefKind::Op(e) => e.clone(),
            _ => panic!("expected op def for {name}"),
        }
    }

    fn shared_let_if_chain(depth: usize) -> Expr {
        let num = |n| Expr::new(ExprKind::Num(n), Default::default());
        let mut expr = Expr::new(ExprKind::Var(VarId(0)), Default::default());
        for _ in 0..depth {
            expr = Expr::new(
                ExprKind::If { cond: builtin(B::Eq, vec![expr.clone(), num(5)]), then: num(0), els: builtin(B::Plus, vec![expr, num(1)]) },
                Default::default(),
            );
        }
        expr
    }

    fn shared_let_case_chain(depth: usize) -> Expr {
        let num = |n| Expr::new(ExprKind::Num(n), Default::default());
        let mut expr = Expr::new(ExprKind::Var(VarId(0)), Default::default());
        for _ in 0..depth {
            expr = Expr::new(
                ExprKind::Case {
                    arms: vec![(builtin(B::Eq, vec![num(5), expr.clone()]), num(0))],
                    other: Some(builtin(B::Plus, vec![expr, num(1)])),
                },
                Default::default(),
            );
        }
        expr
    }

    #[test]
    fn nested_guard_inference_cannot_replenish_outer_work() {
        let dir = tlx_testkit::TempDir::new("inference-work");
        let path = dir.write("Work.tla", "---- MODULE Work ----\nVARIABLE x\nInit == x = 0\nNext == x' = x\n====\n");
        let program = Program::load(&path, &[]).expect("load Work");
        let truth = Expr::new(ExprKind::Bool(true), Default::default());
        let keys = Default::default();
        let checker = make_checker(&program, &keys, &truth);
        let num = |n| Expr::new(ExprKind::Num(n), Default::default());
        // This is the shared DAG produced by normalizing the reported nested
        // LET chain. Each equality refinement used to start fresh 2000-step
        // inference queries on its predecessor, outside the caller's limit.
        let expr = shared_let_if_chain(12);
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
    fn totality_checks_and_assignment_collection_share_inference_work() {
        let dir = tlx_testkit::TempDir::new("inference-work-check");
        let path = dir.write(
            "WorkCheck.tla",
            "---- MODULE WorkCheck ----\nEXTENDS Integers\nVARIABLE x\nInit == x = 0\nNext == x' = (x + 1) % 3\n====\n",
        );
        let mut program = Program::load(&path, &[]).expect("load WorkCheck");
        let init = root_op_body(&mut program, "Init");
        let next = root_op_body(&mut program, "Next");
        let keys = Default::default();
        let checker = TotalityChecker::with_const_info(&program, &[], &keys, BTreeMap::new(), &init, &next, None);
        let num = |n| Expr::new(ExprKind::Num(n), Default::default());
        let var_x = Expr::new(ExprKind::Var(VarId(0)), Default::default());
        let vars = [Shape::Int(Some((0, 2)))];
        let env = CheckEnv::default();
        let assign_x = builtin(B::Eq, vec![builtin(B::Prime, vec![var_x.clone()]), var_x.clone()]);

        for chain in [shared_let_if_chain(12), shared_let_case_chain(12)] {
            let guard = builtin(B::Ge, vec![chain.clone(), num(0)]);
            let action = Expr::new(ExprKind::And(vec![guard.clone(), assign_x.clone()]), Default::default());

            // 1. check_expr fails closed and zeroes steps on shared budget exhaustion.
            let mut steps = 128;
            assert!(checker.check_expr(&chain, false, false, &env, &mut steps).is_none());
            assert_eq!(steps, 0);
            assert_eq!(checker.inference_work.budget.get(), Budget::Idle);

            // 2. check_form fails closed and zeroes steps on shared budget exhaustion.
            let mut steps = 128;
            assert!(!checker.check_form(&guard, false, false, &env, &mut steps));
            assert_eq!(steps, 0);
            assert_eq!(checker.inference_work.budget.get(), Budget::Idle);

            // 3. check_action_formula fails closed and zeroes steps on shared budget exhaustion.
            let mut steps = 128;
            let mut act_env = CheckEnv::with_var_tracking(true);
            let mut bound = std::collections::BTreeSet::new();
            assert!(!checker.check_action_formula(&action, true, &mut act_env, &mut bound, None, &mut steps));
            assert_eq!(steps, 0);
            assert_eq!(checker.inference_work.budget.get(), Budget::Idle);

            // 4. collect_assignments shares budget with nested apply_fact_with_vars and zeroes steps.
            let mut steps = 64;
            let mut out = vec![Shape::Bottom; 1];
            checker.collect_assignments(&action, true, &vars, &env, &mut out, &mut steps);
            assert_eq!(steps, 0);
            assert_eq!(checker.inference_work.budget.get(), Budget::Idle);
        }

        // Subsequent independent queries still succeed, including exact-budget checks.
        let mut steps = 2;
        let tuple = Expr::new(ExprKind::Tuple(vec![num(7)]), Default::default());
        assert_eq!(checker.check_expr(&tuple, false, false, &env, &mut steps), Some(Shape::tuple(vec![Shape::Int(Some((7, 7)))])),);
        assert_eq!(steps, 0);
        assert_eq!(checker.inference_work.budget.get(), Budget::Idle);

        let mut steps = 1;
        let truth = Expr::new(ExprKind::Bool(true), Default::default());
        assert!(checker.check_form(&truth, false, false, &env, &mut steps));
        assert_eq!(steps, 0);
        assert_eq!(checker.inference_work.budget.get(), Budget::Idle);
    }

    #[test]
    fn local_sub_budget_exhaustion_does_not_poison_outer_scope() {
        let dir = tlx_testkit::TempDir::new("inference-work-subbudget");
        let path = dir.write("Sub.tla", "---- MODULE Sub ----\nVARIABLE x\nInit == x = 0\nNext == x' = x\n====\n");
        let program = Program::load(&path, &[]).expect("load Sub");
        let truth = Expr::new(ExprKind::Bool(true), Default::default());
        let keys = Default::default();
        let checker = make_checker(&program, &keys, &truth);
        let num = |n| Expr::new(ExprKind::Num(n), Default::default());
        let mut expr = Expr::new(ExprKind::Var(VarId(0)), Default::default());
        for _ in 0..24 {
            expr = builtin(B::Plus, vec![expr, num(1)]);
        }
        let env = CheckEnv::default();
        let vars = [Shape::Int(Some((0, 2)))];

        let _outer = checker.inference_work.enter(200);
        let mut local_steps = 16;
        assert!(matches!(checker.infer_expr(&expr, false, &vars, &env, &mut local_steps), Shape::Top));
        assert_eq!(local_steps, 0);
        assert!(!checker.inference_work.exceeded(), "local sub-budget stop must not poison outer budget");
        let mut ok_steps = 1;
        assert_eq!(checker.check_expr(&num(3), false, false, &env, &mut ok_steps), Some(Shape::Int(Some((3, 3)))));
        assert_eq!(ok_steps, 0);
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
