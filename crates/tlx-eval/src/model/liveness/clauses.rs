//! Bounded DNF clause decomposition and implication checks for liveness
//! action coverage (`Builder::covered`, `Builder::covers_next`) and
//! action-mask attribution (`LiveSpec::label_actions`).

use std::sync::Arc;

use tlx_sema::hir::{Expr, ExprKind, OpRef, QuantKind};

use super::MAX_EXPANSION_DEPTH;
use crate::env::Env;
use crate::interp::Interp;

/// A single disjunctive clause of an action: a conjunction of `(Expr, Env)`
/// atoms in left-to-right evaluation order.
pub(super) type Clause = Vec<(Expr, Env)>;

/// Maximum number of clauses produced by bounded DNF expansion (`CODE-15`).
/// Exceeding the cap fails closed to the unexpanded `(e, env)` leaf so deeply
/// nested products of disjunctions cannot blow up exponentially.
pub(super) const MAX_COVER_CLAUSES: usize = 256;

/// Maximum number of conjunct atoms retained in a single flattened clause
/// (`CODE-15`).
const MAX_CLAUSE_ATOMS: usize = 256;

/// Maximum total recursive visits across one `clauses` call (`CODE-15`).
/// Bounds shared-definition DAGs (e.g. `D_{k} == D_{k-1} /\ D_{k-1}`) in
/// bounded time even when zero-argument expansions consume no eval fuel.
const MAX_COVER_VISITS: usize = 2_048;

/// Decompose action `e` in `env` into a bounded list of conjunctive clauses
/// (distributing `Or`, `Let`, constant-domain `\E`, constant-arg `Def`, and
/// `And` Cartesian products up to `MAX_COVER_CLAUSES`).
///
/// Always returns at least one clause. Any subtree exceeding `MAX_COVER_CLAUSES`
/// or `MAX_CLAUSE_ATOMS` fails closed to its exact unexpanded leaf; exhausting
/// the shared `MAX_COVER_VISITS` budget, `MAX_EXPANSION_DEPTH`, or stack
/// headroom aborts the whole traversal to the original top-level leaf
/// `vec![vec![(e, env)]]`, preserving exact equivalence for both `covered` and
/// `covers_next`.
pub(super) fn clauses(ip: &Arc<Interp>, e: &Expr, env: &Env) -> Vec<Clause> {
    ip.without_effects(|| {
        ip.with_eval_fuel(Interp::SPLIT_PASS_FUEL, || {
            let mut budget = MAX_COVER_VISITS;
            clauses_inner(ip, e, env, 0, &mut budget).unwrap_or_else(|| vec![vec![(e.clone(), env.clone())]])
        })
    })
}

fn clauses_inner(ip: &Arc<Interp>, e: &Expr, env: &Env, depth: u32, budget: &mut usize) -> Option<Vec<Clause>> {
    if *budget == 0 || depth >= MAX_EXPANSION_DEPTH || tlx_base::stack::low() {
        return None;
    }
    *budget -= 1;
    let leaf = || vec![vec![(e.clone(), env.clone())]];
    let out = match &*e.kind {
        ExprKind::Or(es) => {
            if es.is_empty() {
                return Some(leaf());
            }
            let mut out = Vec::new();
            for c in es {
                let part = clauses_inner(ip, c, env, depth + 1, budget)?;
                if out.len().saturating_add(part.len()) > MAX_COVER_CLAUSES {
                    return Some(leaf());
                }
                out.extend(part);
            }
            out
        }
        ExprKind::And(es) => {
            if es.is_empty() {
                return Some(vec![Vec::new()]);
            }
            if es.len() == 1 {
                return clauses_inner(ip, &es[0], env, depth + 1, budget);
            }
            let mut acc: Vec<Clause> = vec![Vec::new()];
            for c in es {
                let part = clauses_inner(ip, c, env, depth + 1, budget)?;
                let Some(prod) = acc.len().checked_mul(part.len()) else {
                    return Some(leaf());
                };
                if prod > MAX_COVER_CLAUSES {
                    return Some(leaf());
                }
                if part.len() == 1 {
                    let rhs = &part[0];
                    if acc.iter().any(|lhs| lhs.len().saturating_add(rhs.len()) > MAX_CLAUSE_ATOMS) {
                        return Some(leaf());
                    }
                    for lhs in &mut acc {
                        lhs.extend(rhs.iter().cloned());
                    }
                } else {
                    let mut next = Vec::with_capacity(prod);
                    for lhs in &acc {
                        for rhs in &part {
                            let len = lhs.len().saturating_add(rhs.len());
                            if len > MAX_CLAUSE_ATOMS {
                                return Some(leaf());
                            }
                            let mut combined = Vec::with_capacity(len);
                            combined.extend(lhs.iter().cloned());
                            combined.extend(rhs.iter().cloned());
                            next.push(combined);
                        }
                    }
                    acc = next;
                }
            }
            acc
        }
        ExprKind::Let { body, .. } => clauses_inner(ip, body, env, depth + 1, budget)?,
        ExprKind::Quant { kind: QuantKind::Exists, bounds, body } => match ip.collect_split_bindings(bounds, env) {
            Some(envs) if !envs.is_empty() && envs.len() <= MAX_COVER_CLAUSES => {
                let mut out = Vec::new();
                for env2 in &envs {
                    let part = clauses_inner(ip, body, env2, depth + 1, budget)?;
                    if out.len().saturating_add(part.len()) > MAX_COVER_CLAUSES {
                        return Some(leaf());
                    }
                    out.extend(part);
                }
                out
            }
            _ => leaf(),
        },
        ExprKind::Apply { op: OpRef::Def(d), args } => match ip.expand_for_split(*d, args, env) {
            Some((_, body, env2)) => clauses_inner(ip, body, &env2, depth + 1, budget)?,
            None => leaf(),
        },
        _ => leaf(),
    };
    Some(out)
}

fn same_atom(prog: &tlx_sema::Program, a: &(Expr, Env), b: &(Expr, Env)) -> bool {
    Arc::ptr_eq(&a.0.kind, &b.0.kind) && a.1.same_bindings(&b.1, prog)
}

/// Whether every step satisfying `sub` is guaranteed to satisfy `sup`:
/// every conjunct atom in `sup` occurs in `sub` (same HIR expression node and
/// representation-equal environment bindings).
pub(super) fn clause_implies(prog: &tlx_sema::Program, sub: &[(Expr, Env)], sup: &[(Expr, Env)]) -> bool {
    sup.iter().all(|n| sub.iter().any(|e| same_atom(prog, e, n)))
}

/// Whether `a` and `b` contain the exact same conjuncts in the exact same
/// left-to-right evaluation order (used by `LiveSpec::label_actions` so
/// action-mask skipping never hides an error or side effect from a reordered
/// or extra conjunct).
pub(super) fn same_clause_ordered(prog: &tlx_sema::Program, a: &[(Expr, Env)], b: &[(Expr, Env)]) -> bool {
    a.len() == b.len() && a.iter().zip(b).all(|(x, y)| same_atom(prog, x, y))
}

#[cfg(test)]
mod tests {
    use std::sync::Arc;

    use super::clauses;
    use crate::env::Env;
    use crate::interp::Interp;
    use crate::model::liveness::{FromSteps, StateAtom};
    use tlx_sema::hir::{Expr, ExprKind, OpRef, Span};

    #[test]
    fn guarded_disjunction_coverage_perturbations_negative_and_bounds() {
        let dir = tlx_testkit::TempDir::new("live-guarded-cover");
        let body = "\
EXTENDS Integers
VARIABLES x, y
vars == <<x, y>>
Init == x = 0 /\\ y = 0
A == x = 0 /\\ x' = 1
B == x = 1 /\\ x' = 2
C == x = 2 /\\ x' = 0
Extra == y = 0
G1 == y' \\in {0, 1}
G2 == y' >= y \\/ y' = 0
Next == (A \\/ B \\/ C) /\\ G1 /\\ G2
NextGrouped == (A \\/ B \\/ C) /\\ (G1 /\\ G2)
Prop == <>(x = 2)

SpecBasic == Init /\\ [][Next]_vars /\\ WF_vars((B \\/ C) /\\ G1 /\\ G2)
SpecNested == Init /\\ [][NextGrouped]_vars /\\ WF_vars(((B \\/ C) /\\ G1) /\\ G2)
SpecReordered == Init /\\ [][Next]_vars /\\ WF_vars((B \\/ C) /\\ G2 /\\ G1)
SpecStrengthened == Init /\\ [][Next]_vars /\\ WF_vars((B /\\ Extra) /\\ G1 /\\ G2)
SpecMissingGuard == Init /\\ [][Next]_vars /\\ WF_vars((B \\/ C) /\\ G1)
SpecCoversNextMissingGuard == Init /\\ [][Next]_vars /\\ WF_vars((A \\/ B \\/ C) /\\ G1)

Ap(i) == x = 0 /\\ x' = i
Bp(i) == x = i /\\ x' = 0
NextExOuter == (\\E i \\in 1..2 : (Ap(i) \\/ Bp(i))) /\\ G1 /\\ G2
SpecExOuter == Init /\\ [][NextExOuter]_vars /\\ WF_vars((\\E i \\in 1..2 : Bp(i)) /\\ G1 /\\ G2)
NextExInner == \\E i \\in 1..2 : (Ap(i) \\/ Bp(i)) /\\ G1 /\\ G2
SpecExInner == Init /\\ [][NextExInner]_vars /\\ WF_vars(\\E i \\in 1..2 : Bp(i) /\\ G1 /\\ G2)

D1 == x' = 0 \\/ x' = 1
NextBlowup == D1 /\\ D1 /\\ D1 /\\ D1 /\\ D1 /\\ D1 /\\ D1 /\\ D1 /\\ D1 /\\ y' = 0
SpecBlowup == Init /\\ [][NextBlowup]_vars /\\ WF_vars(NextBlowup)
";
        let path = dir.write("M.tla", &tlx_testkit::module("M", body));

        let build = |spec: &str, tlc: bool| -> crate::model::InterpModel {
            let cfg = tlx_front::cfg::parse_cfg(&format!("SPECIFICATION {spec}\nPROPERTY Prop\n")).unwrap();
            let prog = tlx_sema::Program::load(&path, &[]).unwrap();
            let ip = Interp::new(prog, cfg).unwrap();
            ip.set_compatibility(tlc);
            crate::model::InterpModel::new(ip).unwrap()
        };

        // 1. Positive + syntactic perturbations resolve as Covered (EnabledVia + FromSteps::Covered)
        //    in both default mode and -tlc, with covers_next == false for strict sub-actions.
        for spec in ["SpecBasic", "SpecNested", "SpecReordered", "SpecStrengthened", "SpecExOuter", "SpecExInner"] {
            for tlc in [false, true] {
                let m = build(spec, tlc);
                assert_eq!(m.live.fairness.len(), 1, "{spec} (tlc={tlc}) fairness count");
                let f = m.live.fairness[0];
                assert!(
                    matches!(m.live.state_atoms[f.enabled as usize], StateAtom::EnabledVia(t, _) if t == f.taken),
                    "{spec} (tlc={tlc}) must use StateAtom::EnabledVia"
                );
                assert_eq!(m.live.from_steps[f.taken as usize], FromSteps::Covered, "{spec} (tlc={tlc}) must mark FromSteps::Covered");
                assert!(!m.live.next_steps[f.taken as usize], "{spec} (tlc={tlc}) strict sub-action must have covers_next == false");
            }
        }

        // 2. Action-mask attribution in default mode:
        //    - SpecBasic & SpecNested have exact ordered clause matches on actions 1 & 2 (B, C), not 0 (A).
        //    - SpecReordered & SpecStrengthened must NOT be masked (preserving evaluation/error order).
        for spec in ["SpecBasic", "SpecNested"] {
            let m = build(spec, false);
            assert_eq!(m.actions.len(), 3, "{spec} should split into 3 guarded actions");
            let f = m.live.fairness[0];
            let masks = m.live.action_masks.as_ref().unwrap_or_else(|| panic!("{spec} must set action_masks"));
            let bit = 1u64 << (f.taken % 64);
            assert_ne!(masks.decided[f.taken as usize / 64] & bit, 0, "{spec} fairness atom must be decided");
            assert_eq!(masks.per_action[0][f.taken as usize / 64] & bit, 0, "{spec} Crash/A action must skip WF atom");
            assert_ne!(masks.per_action[1][f.taken as usize / 64] & bit, 0, "{spec} B action must own WF atom");
            assert_ne!(masks.per_action[2][f.taken as usize / 64] & bit, 0, "{spec} C action must own WF atom");
        }
        for spec in ["SpecReordered", "SpecStrengthened"] {
            let m = build(spec, false);
            let f = m.live.fairness[0];
            let masked =
                m.live.action_masks.as_ref().is_some_and(|masks| (masks.decided[f.taken as usize / 64] & (1u64 << (f.taken % 64))) != 0);
            assert!(!masked, "{spec} must not mask reordered or extra conjuncts");
        }

        // 3. Negative soundness: missing required guard G2 must NOT be Covered.
        for tlc in [false, true] {
            let m = build("SpecMissingGuard", tlc);
            let f = m.live.fairness[0];
            assert!(
                matches!(m.live.state_atoms[f.enabled as usize], StateAtom::Pred(_)),
                "SpecMissingGuard (tlc={tlc}) must remain StateAtom::Pred"
            );
            assert_eq!(
                m.live.from_steps[f.taken as usize],
                FromSteps::Bounded,
                "SpecMissingGuard (tlc={tlc}) must remain FromSteps::Bounded"
            );
            assert!(!m.live.next_steps[f.taken as usize], "SpecMissingGuard (tlc={tlc}) must have covers_next == false");
        }

        // 4. Converse covers_next: (A \/ B \/ C) /\ G1 covers Next = (A \/ B \/ C) /\ G1 /\ G2,
        //    even though it is NOT covered by Next.
        for tlc in [false, true] {
            let m = build("SpecCoversNextMissingGuard", tlc);
            let f = m.live.fairness[0];
            assert!(
                matches!(m.live.state_atoms[f.enabled as usize], StateAtom::Pred(_)),
                "SpecCoversNextMissingGuard (tlc={tlc}) must remain StateAtom::Pred"
            );
            assert_eq!(
                m.live.from_steps[f.taken as usize],
                FromSteps::Bounded,
                "SpecCoversNextMissingGuard (tlc={tlc}) must remain FromSteps::Bounded"
            );
            assert!(m.live.next_steps[f.taken as usize], "SpecCoversNextMissingGuard (tlc={tlc}) must have covers_next == true");
        }

        // 5. Clause expansion cap (2^9 = 512 > MAX_COVER_CLAUSES = 256) fails closed cleanly
        //    without exponential blowup while still recognizing identical Next == NextBlowup.
        let m_blow = build("SpecBlowup", false);
        let f = m_blow.live.fairness[0];
        assert!(matches!(m_blow.live.state_atoms[f.enabled as usize], StateAtom::EnabledVia(t, _) if t == f.taken));
        assert_eq!(m_blow.live.from_steps[f.taken as usize], FromSteps::Covered);
        assert!(m_blow.live.next_steps[f.taken as usize]);
    }

    #[test]
    fn clause_expansion_shared_definition_dag_aborts_on_visit_budget() {
        let dir = tlx_testkit::TempDir::new("live-clause-dag");
        let mut defs = String::from(
            "EXTENDS Integers\n\
             VARIABLE x\n\
             Init == x = 0\n\
             D0 == x = 1\n\
             O0 == x' = 1\n",
        );
        for k in 1..=32 {
            let prev = k - 1;
            defs.push_str(&format!("D{k} == D{prev} /\\ D{prev}\n"));
            defs.push_str(&format!("O{k} == O{prev} \\/ O{prev}\n"));
        }
        defs.push_str(
            "NextAndDag == (x' = 1 \\/ x' = 2) /\\ D32\n\
             NextOrDag == (x' = 1 \\/ x' = 2) /\\ O32\n\
             SpecAndDag == Init /\\ [][NextAndDag]_x /\\ WF_x(x' = 1 /\\ D32)\n\
             SpecOrDag == Init /\\ [][NextOrDag]_x /\\ WF_x(x' = 1 /\\ O32)\n\
             Prop == <>(x = 1)\n",
        );
        let path = dir.write("M.tla", &tlx_testkit::module("M", &defs));

        for (spec, next_def, dag_def) in [("SpecAndDag", "NextAndDag", "D32"), ("SpecOrDag", "NextOrDag", "O32")] {
            let cfg = tlx_front::cfg::parse_cfg(&format!("SPECIFICATION {spec}\nPROPERTY Prop\n")).unwrap();
            let prog = tlx_sema::Program::load(&path, &[]).unwrap();
            let ip = Interp::new(prog, cfg).unwrap();

            for probe_def in [next_def, dag_def] {
                let d = ip.root_def(probe_def).unwrap();
                let call = Expr::new(ExprKind::Apply { op: OpRef::Def(d), args: Vec::new() }, Span::default());
                let start = std::time::Instant::now();
                let expanded = clauses(&ip, &call, &Env::default());
                assert!(start.elapsed() < std::time::Duration::from_secs(1), "{spec}/{probe_def}: clauses() took {:?}", start.elapsed());
                assert_eq!(expanded.len(), 1, "{spec}/{probe_def}: budget exhaustion must abort to single unexpanded clause");
                assert_eq!(expanded[0].len(), 1, "{spec}/{probe_def}: budget exhaustion must return original top-level leaf");
                assert!(Arc::ptr_eq(&expanded[0][0].0.kind, &call.kind), "{spec}/{probe_def}: aborted clause must preserve original expr");
            }

            let model_start = std::time::Instant::now();
            let m = crate::model::InterpModel::new(ip).unwrap();
            assert!(model_start.elapsed() < std::time::Duration::from_secs(1), "{spec}: InterpModel::new took {:?}", model_start.elapsed());
            assert_eq!(m.live.fairness.len(), 1);
        }
    }
}
