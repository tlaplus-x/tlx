//! Shifted-state taint analysis for action and expression operator parameters.
//!
//! Determines whether a local parameter can ever be evaluated inside a shifted
//! state context (`'`, `UNCHANGED`, `ENABLED`, `\cdot` right-hand side, action
//! brackets, temporal operators, or inside a helper that shifts its parameter)
//! so unshifted parameter sharing and strict outlining never substitute an
//! unshifted temporary for a shifted read.

use tlx_sema::builtins::Builtin as B;
use tlx_sema::hir::{self, DefKind, ExprKind as H, LocalId, OpRef};

use super::super::*;

impl Lowerer<'_> {
    /// Whether local `l` can ever be evaluated in a shifted state context
    /// (`'`, `UNCHANGED`, `ENABLED`, `\cdot` right-hand side, action brackets,
    /// temporal operators, or inside an operator that shifts its parameter).
    pub(super) fn local_used_in_shifted_state(&self, body: &hir::Expr, l: LocalId) -> bool {
        let mut seen = Vec::new();
        let mut clean = tlx_base::hash::FxSet::default();
        self.local_shifted_in(body, l, false, &[], &mut seen, &mut clean)
    }

    /// Whether `e` mentions local `l` (as a value or higher-order operator
    /// parameter) or any tainted `LET` definition (including enclosing `LET`
    /// definitions not listed in `taint`) closing over `l`.
    fn expr_mentions_tainted(&self, e: &hir::Expr, l: LocalId, taint: &[hir::DefId]) -> bool {
        !tlx_eval::check_let_scoped(
            self.ip,
            e,
            tlx_eval::LetWalkLimits::let_depth(None),
            &mut |_| true,
            &mut |rd| !taint.contains(&rd),
            &mut |x| x != l,
        )
    }

    /// Check whether an enclosing `LET` definition `rd` references `l` in a
    /// shifted state (or under `shifted == true`, references `l` at all).
    fn let_def_shifted(
        &self,
        rd: hir::DefId,
        l: LocalId,
        shifted: bool,
        taint: &[hir::DefId],
        seen: &mut Vec<(hir::DefId, usize)>,
        clean: &mut tlx_base::hash::FxSet<(hir::DefId, bool)>,
    ) -> bool {
        if !self.ip.prog.def_is_let(rd) || clean.contains(&(rd, shifted)) {
            return false;
        }
        let key = (rd, usize::MAX);
        if seen.contains(&key) {
            return shifted;
        }
        seen.push(key);
        let hit = match &self.ip.prog.defs[rd.idx()].kind {
            DefKind::Op(b) => self.local_shifted_in(b, l, shifted, taint, seen, clean),
            DefKind::Fn { bounds, body: b } => {
                bounds.iter().any(|bnd| self.local_shifted_in(&bnd.set, l, shifted, taint, seen, clean))
                    || self.local_shifted_in(b, l, shifted, taint, seen, clean)
            }
            DefKind::Pending => true,
        };
        seen.pop();
        if !hit {
            clean.insert((rd, shifted));
        }
        hit
    }

    #[allow(clippy::too_many_arguments)] // internal recursive walker threading `(l, shifted, taint, seen, clean)`
    fn builtin_shifted_in(
        &self,
        op: B,
        args: &[hir::Expr],
        l: LocalId,
        shifted: bool,
        taint: &[hir::DefId],
        seen: &mut Vec<(hir::DefId, usize)>,
        clean: &mut tlx_base::hash::FxSet<(hir::DefId, bool)>,
    ) -> bool {
        match op {
            B::Prime | B::Unchanged | B::Enabled | B::Always | B::Eventually | B::LeadsTo | B::WhilePlus => {
                args.iter().any(|a| self.local_shifted_in(a, l, true, taint, seen, clean))
            }
            B::Compose => {
                args.first().is_some_and(|a| self.local_shifted_in(a, l, shifted, taint, seen, clean))
                    || args[1..].iter().any(|a| self.local_shifted_in(a, l, true, taint, seen, clean))
            }
            _ => args.iter().any(|a| self.local_shifted_in(a, l, shifted, taint, seen, clean)),
        }
    }

    fn local_shifted_in(
        &self,
        e: &hir::Expr,
        l: LocalId,
        shifted: bool,
        taint: &[hir::DefId],
        seen: &mut Vec<(hir::DefId, usize)>,
        clean: &mut tlx_base::hash::FxSet<(hir::DefId, bool)>,
    ) -> bool {
        match &*e.kind {
            H::Local(x) | H::OpArg(OpRef::Param(x)) if *x == l => return shifted,
            H::OpArg(OpRef::Def(d)) => {
                let rd = self.ip.redirect_def(*d);
                return if taint.contains(&rd) { shifted } else { self.let_def_shifted(rd, l, shifted, taint, seen, clean) };
            }
            H::Builtin { op, args } => return self.builtin_shifted_in(*op, args, l, shifted, taint, seen, clean),
            H::BoxAction { action, sub } | H::AngleAction { action, sub } => {
                return self.local_shifted_in(action, l, shifted, taint, seen, clean)
                    || self.local_shifted_in(sub, l, true, taint, seen, clean);
            }
            H::Fairness { action, sub, enabled, .. } => {
                return self.local_shifted_in(action, l, true, taint, seen, clean)
                    || self.local_shifted_in(sub, l, true, taint, seen, clean)
                    || enabled.as_ref().is_some_and(|x| self.local_shifted_in(x, l, true, taint, seen, clean));
            }
            H::TemporalQuant { body, .. } => return self.local_shifted_in(body, l, true, taint, seen, clean),
            H::Let { defs, body } => {
                // Compute the transitive closure of LET definitions that mention
                // `l` or an already-tainted LET definition so chained LETs,
                // LET functions, and LETs forwarded to helpers stay tracked.
                let mut next_taint = taint.to_vec();
                loop {
                    let before = next_taint.len();
                    for &d in defs {
                        let rd = self.ip.redirect_def(d);
                        if next_taint.contains(&rd) {
                            continue;
                        }
                        let mentions = match &self.ip.prog.defs[rd.idx()].kind {
                            DefKind::Op(b) => self.expr_mentions_tainted(b, l, &next_taint),
                            DefKind::Fn { bounds, body: b } => {
                                bounds.iter().any(|bnd| self.expr_mentions_tainted(&bnd.set, l, &next_taint))
                                    || self.expr_mentions_tainted(b, l, &next_taint)
                            }
                            DefKind::Pending => true,
                        };
                        if mentions {
                            next_taint.push(rd);
                        }
                    }
                    if next_taint.len() == before {
                        break;
                    }
                }
                let mut inner_clean = tlx_base::hash::FxSet::default();
                let active_clean = if next_taint.len() == taint.len() { clean } else { &mut inner_clean };
                for &d in defs {
                    let rd = self.ip.redirect_def(d);
                    if active_clean.contains(&(rd, shifted)) {
                        continue;
                    }
                    match &self.ip.prog.defs[rd.idx()].kind {
                        DefKind::Op(b) => {
                            if self.local_shifted_in(b, l, shifted, &next_taint, seen, active_clean) {
                                return true;
                            }
                        }
                        DefKind::Fn { bounds, body: b } => {
                            if bounds.iter().any(|bnd| self.local_shifted_in(&bnd.set, l, shifted, &next_taint, seen, active_clean))
                                || self.local_shifted_in(b, l, shifted, &next_taint, seen, active_clean)
                            {
                                return true;
                            }
                        }
                        DefKind::Pending => return true,
                    }
                    active_clean.insert((rd, shifted));
                }
                return self.local_shifted_in(body, l, shifted, &next_taint, seen, active_clean);
            }
            H::Apply { op: OpRef::Builtin(op), args } => return self.builtin_shifted_in(*op, args, l, shifted, taint, seen, clean),
            H::Apply { op: OpRef::Def(d), args } => {
                let rd = self.ip.redirect_def(*d);
                if taint.contains(&rd) {
                    if shifted {
                        return true;
                    }
                } else if self.let_def_shifted(rd, l, shifted, taint, seen, clean) {
                    return true;
                }
                let def = &self.ip.prog.defs[rd.idx()];
                for (i, arg) in args.iter().enumerate() {
                    if self.local_shifted_in(arg, l, shifted, taint, seen, clean) {
                        return true;
                    }
                    if !shifted && self.expr_mentions_tainted(arg, l, taint) {
                        if def.builtin.is_some() || self.ip.has_def_value(rd) {
                            continue;
                        }
                        let (DefKind::Op(dbody), Some(&param)) = (&def.kind, def.params.get(i)) else {
                            return true;
                        };
                        if seen.contains(&(rd, i)) {
                            return false;
                        }
                        seen.push((rd, i));
                        let mut callee_clean = tlx_base::hash::FxSet::default();
                        let bad = self.local_shifted_in(dbody, param, false, &[], seen, &mut callee_clean);
                        seen.pop();
                        if bad {
                            return true;
                        }
                    }
                }
                return false;
            }
            H::Apply { op: OpRef::Param(x), args } => {
                if shifted && *x == l {
                    return true;
                }
                return args.iter().any(|arg| {
                    self.local_shifted_in(arg, l, shifted, taint, seen, clean) || (!shifted && self.expr_mentions_tainted(arg, l, taint))
                });
            }
            H::Apply { op: OpRef::Const(_), args } => {
                return args.iter().any(|arg| {
                    self.local_shifted_in(arg, l, shifted, taint, seen, clean) || (!shifted && self.expr_mentions_tainted(arg, l, taint))
                });
            }
            _ => {}
        }
        let mut found = false;
        tlx_sema::visit::children(e, &mut |c| found = found || self.local_shifted_in(c, l, shifted, taint, seen, clean));
        found
    }
}
