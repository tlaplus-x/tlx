//! Unique witness pinning for single-bound `SUBSET` existentials:
//!
//! - Direct equality: `\E x \in SUBSET B : ... /\ x = E /\ ...` (or `E = x`)
//!   pins `x` to the single candidate `W = E`, guarded by `W \subseteq B`.
//! - Set-complement equality: `\E x \in SUBSET B : ... /\ T = B_0 \ x /\ ...`
//!   (or `B_0 \ x = T`) where `B = B_0` or `B = {e \in B_0 : P(e)}` pins `x`
//!   to the unique candidate `W = B_0 \ T`, guarded by `W \subseteq B` when
//!   `B` is a filtered subset of `B_0` (and keeping `T = B_0 \ x` in the body
//!   so `T \not\subseteq B_0` still evaluates to `FALSE`).
//!
//! Sound in both default and `-tlc` modes because at most one subset in
//! `SUBSET B` can satisfy the equality, and every conjunct up to and including
//! the pinning equality (plus the witness expression itself) is proven pure
//! and total on arbitrary bitsets of `B`'s shape so skipping non-matching
//! subsets can never suppress an evaluation error or side effect.

use tlx_sema::builtins::Builtin as B;
use tlx_sema::hir::{self, ExprKind as H, LocalId, OpRef};

use super::PinnedSubsetWitness;
use crate::ir::{Expr, ExprKind, SetOp, ShapeId, Ty};
use crate::lower::{temp_ref, typed, LBind, LEnv, Lowerer, St};

/// A syntactic pinning equality discovered in the flattened conjunct prefix.
enum PinMatch {
    /// `x = E` or `E = x`.
    Direct { expr: hir::Expr, env: LEnv },
    /// `T = B_1 \ x` or `B_1 \ x = T`.
    Complement { target: hir::Expr, target_env: LEnv, base: hir::Expr, base_env: LEnv },
}

impl Lowerer<'_> {
    /// Try to pin a single-bound `SUBSET` existential `\E x \in SUBSET B : body`
    /// to its unique candidate bitset witness.
    pub(super) fn try_pin_subset_witness(
        &mut self,
        b: &hir::Bound,
        x: LocalId,
        body: &hir::Expr,
        env: &LEnv,
        st: &St,
        expr_ctx: bool,
    ) -> Option<PinnedSubsetWitness> {
        if self.ip.is_builtin_overridden(B::Eq) {
            return None;
        }
        let (base_hir, base_env) = self.resolve_subset_base(&b.set, env)?;
        if self.expr_uses_local_in_env(&base_hir, &base_env, x, 0)
            || self.has_unassigned_primed_or_meta(&base_hir, &base_env, st)
            || self.hir_volatile(&base_hir, &base_env, 0)
        {
            return None;
        }
        self.try_speculative(|this| {
            let (base_ir_orig, base_sid) = this.lower_bitset_base(&base_hir, &base_env, st)?;
            let (base_ref, base_bind) = this.share(base_ir_orig.clone());
            let mut upfront = Vec::new();
            if let Some(bind) = base_bind {
                upfront.push(bind);
            }
            let candidates = this.collect_pin_candidates(x, base_sid, body, env, st, expr_ctx);
            for pin in candidates {
                if let Some(pw) = this
                    .try_speculative(|this| this.build_pinned_witness(pin, &base_hir, &base_env, &base_ir_orig, &base_ref, &upfront, st))
                {
                    return Some(pw);
                }
            }
            None
        })
    }

    /// Lower a `SUBSET` base expression to a comparable encoded bitset within
    /// `-maxSetSize` (encoding reducible constant sets via `const_bitset`).
    fn lower_bitset_base(&mut self, base_hir: &hir::Expr, base_env: &LEnv, st: &St) -> Option<(Expr, ShapeId)> {
        let raw = self.extensional_set_expr(base_hir, base_env, st);
        if self.expr_unwind {
            return None;
        }
        let s = self.set_operand(raw);
        let s = self.strip_set_witness(s);
        let s = match &*s.kind {
            ExprKind::Const(v) if s.ty == Ty::Val && v.is_set() && tlx_value::ops::is_reducible(v) => {
                let limit = tlx_value::limits::growth_limit();
                if tlx_value::ops::size_if_known(v).is_none_or(|n| n > limit) {
                    return None;
                }
                self.const_bitset(v)?
            }
            _ => s,
        };
        let Ty::Enc(sid) = s.ty else { return None };
        let Some(tlx_layout::Shape::Set { elem, .. }) = self.shape_of(s.ty).cloned() else { return None };
        if !self.is_bitset(s.ty) || !typed::shapes_comparable(&elem, &elem) {
            return None;
        }
        let within_limit = self.set_shape_within_growth_limit(s.ty)
            || matches!(&*s.kind, ExprKind::Var(_) | ExprKind::NextVar(_) | ExprKind::ConstWords(_));
        if !within_limit {
            return None;
        }
        Some((s, sid))
    }

    /// When `base_hir` resolves to `{e \in B_0 : P(e)}`, lower `B_0` as a
    /// candidate outer bitset for set-complement matching `T = B_0 \ x`.
    fn lower_filtered_outer_base(&mut self, base_hir: &hir::Expr, base_env: &LEnv, st: &St) -> Option<Expr> {
        let (re, renv) = self.resolve_hir(base_hir, base_env, 0).unwrap_or_else(|| (base_hir.clone(), base_env.clone()));
        let H::SetFilter { bound, .. } = &*re.kind else { return None };
        if self.has_unassigned_primed_or_meta(&bound.set, &renv, st) || self.hir_volatile(&bound.set, &renv, 0) {
            return None;
        }
        self.try_speculative(|this| {
            let (outer_ir, _) = this.lower_bitset_base(&bound.set, &renv, st)?;
            this.total_filter_predicate(&outer_ir).then_some(outer_ir)
        })
    }

    /// Scan flattened conjuncts left-to-right, stopping at the first conjunct
    /// that is not provably pure and total on arbitrary `x: Ty::Enc(base_sid)`.
    /// Returns all pinning equalities whose prefix `c_0..=c_i` is total.
    fn collect_pin_candidates(
        &mut self,
        x: LocalId,
        base_sid: ShapeId,
        body: &hir::Expr,
        env: &LEnv,
        st: &St,
        expr_ctx: bool,
    ) -> Vec<PinMatch> {
        let mark = self.frame.snapshot();
        let seen = self.calls.seen_helpers_mark();
        let probe_t = self.temp(Ty::Enc(base_sid));
        let probe_env = env.bind(x, LBind::Ir(temp_ref(Ty::Enc(base_sid), probe_t)));
        let mut conjuncts = Vec::new();
        self.flatten_conjuncts(body, &probe_env, 0, &mut conjuncts);

        let mut out = Vec::new();
        for (cj, cj_env) in &conjuncts {
            if self.hir_volatile(cj, cj_env, 0) || self.has_unassigned_primed_or_meta(cj, cj_env, st) {
                break;
            }
            if !expr_ctx && self.may_branch(cj, cj_env, 0) {
                break;
            }
            let lowered = self.with_guarded_branch(true, |this| this.bool_expr(cj, cj_env, st));
            if self.expr_unwind || !self.total_filter_predicate(&lowered) {
                break;
            }
            if let Some(pin) = self.match_pinning_eq(cj, cj_env, x, st) {
                out.push(pin);
            }
        }
        self.frame.restore(mark);
        self.calls.restore_seen_helpers(seen);
        out
    }

    /// Flatten `H::And` conjuncts (including through pure zero-order helper
    /// operators via `resolve_hir`) in strict left-to-right evaluation order.
    fn flatten_conjuncts(&self, e: &hir::Expr, env: &LEnv, depth: usize, out: &mut Vec<(hir::Expr, LEnv)>) {
        if depth > 8 {
            out.push((e.clone(), env.clone()));
            return;
        }
        if let H::And(es) = &*e.kind {
            for c in es {
                self.flatten_conjuncts(c, env, depth + 1, out);
            }
            return;
        }
        if let Some((re, renv)) = self.resolve_hir(e, env, 0) {
            if let H::And(es) = &*re.kind {
                for c in es {
                    self.flatten_conjuncts(c, &renv, depth + 1, out);
                }
                return;
            }
        }
        out.push((e.clone(), env.clone()));
    }

    /// Recognize `x = E`, `E = x`, `T = B_1 \ x`, or `B_1 \ x = T` in `cj`.
    fn match_pinning_eq(&self, cj: &hir::Expr, cj_env: &LEnv, x: LocalId, st: &St) -> Option<PinMatch> {
        let (re, renv) = self.resolve_hir(cj, cj_env, 0).unwrap_or_else(|| (cj.clone(), cj_env.clone()));
        let (B::Eq, [lhs, rhs]) = (match &*re.kind {
            H::Builtin { op, args } | H::Apply { op: OpRef::Builtin(op), args } => (*op, args.as_slice()),
            _ => return None,
        }) else {
            return None;
        };
        let is_independent = |e: &hir::Expr, e_env: &LEnv| -> bool {
            !self.expr_uses_local_in_env(e, e_env, x, 0)
                && !self.has_unassigned_primed_or_meta(e, e_env, st)
                && !self.hir_volatile(e, e_env, 0)
        };
        // Direct equality: `x = E` or `E = x`.
        if self.is_bound_local(lhs, x, &renv) && is_independent(rhs, &renv) {
            return Some(PinMatch::Direct { expr: rhs.clone(), env: renv });
        }
        if self.is_bound_local(rhs, x, &renv) && is_independent(lhs, &renv) {
            return Some(PinMatch::Direct { expr: lhs.clone(), env: renv });
        }
        // Set-complement equality: `T = B_1 \ x` or `B_1 \ x = T`.
        if self.ip.is_builtin_overridden(B::SetMinus) {
            return None;
        }
        for (diff_side, target_side) in [(lhs, rhs), (rhs, lhs)] {
            let (de, denv) = self.resolve_hir(diff_side, &renv, 0).unwrap_or_else(|| (diff_side.clone(), renv.clone()));
            let (B::SetMinus, [b1, sub_x]) = (match &*de.kind {
                H::Builtin { op, args } | H::Apply { op: OpRef::Builtin(op), args } => (*op, args.as_slice()),
                _ => continue,
            }) else {
                continue;
            };
            if self.is_bound_local(sub_x, x, &denv) && is_independent(b1, &denv) && is_independent(target_side, &renv) {
                return Some(PinMatch::Complement { target: target_side.clone(), target_env: renv, base: b1.clone(), base_env: denv });
            }
        }
        None
    }

    /// Lower a matched pinning equality into a verified `PinnedSubsetWitness`.
    #[allow(clippy::too_many_arguments)]
    fn build_pinned_witness(
        &mut self,
        pin: PinMatch,
        powerset_base_hir: &hir::Expr,
        powerset_base_env: &LEnv,
        base_ir_orig: &Expr,
        base_ref: &Expr,
        upfront: &[(crate::ir::Temp, Expr)],
        st: &St,
    ) -> Option<PinnedSubsetWitness> {
        let (witness, guard_base) = match pin {
            PinMatch::Direct { expr, env } => {
                let raw = self.extensional_set_expr(&expr, &env, st);
                if self.expr_unwind {
                    return None;
                }
                let e_ir = self.set_operand(raw);
                let e_ir = self.strip_set_witness(e_ir);
                let (b_al, e_al, _) = self.try_align_bitset(base_ref, &e_ir)?;
                if !self.total_filter_predicate(&e_al) {
                    return None;
                }
                let is_empty_const = matches!(&*e_al.kind, ExprKind::ConstWords(ws) if ws.iter().all(|&w| w == 0));
                (e_al, (!is_empty_const).then_some(b_al))
            }
            PinMatch::Complement { target, target_env, base, base_env } => {
                let exact = {
                    let b1_mark = self.frame.snapshot();
                    let b1_seen = self.calls.seen_helpers_mark();
                    let matched = self
                        .lower_bitset_base(&base, &base_env, st)
                        .is_some_and(|(b1_ir, _)| crate::enc::region_eq::expr_same(&b1_ir, base_ir_orig, &self.temps, &self.ip.prog));
                    self.frame.restore(b1_mark);
                    self.calls.restore_seen_helpers(b1_seen);
                    matched
                };
                let (b0_expr, needs_guard) = if exact {
                    (base_ref.clone(), false)
                } else {
                    let outer = self.lower_filtered_outer_base(powerset_base_hir, powerset_base_env, st)?;
                    let matches_outer = {
                        let b1_mark = self.frame.snapshot();
                        let b1_seen = self.calls.seen_helpers_mark();
                        let matched = self
                            .lower_bitset_base(&base, &base_env, st)
                            .is_some_and(|(b1_ir, _)| crate::enc::region_eq::expr_same(&b1_ir, &outer, &self.temps, &self.ip.prog));
                        self.frame.restore(b1_mark);
                        self.calls.restore_seen_helpers(b1_seen);
                        matched
                    };
                    if !matches_outer {
                        return None;
                    }
                    (outer, true)
                };
                let t_raw = self.extensional_set_expr(&target, &target_env, st);
                if self.expr_unwind {
                    return None;
                }
                let t_ir = self.set_operand(t_raw);
                let t_ir = self.strip_set_witness(t_ir);
                let (b0_al, t_al, sid) = self.try_align_bitset(&b0_expr, &t_ir)?;
                let w = Expr::new(Ty::Enc(sid), ExprKind::BitSetOp(SetOp::Diff, b0_al, t_al));
                if !self.total_filter_predicate(&w) {
                    return None;
                }
                (w, needs_guard.then(|| base_ref.clone()))
            }
        };
        let witness_temp = self.temp(witness.ty);
        let w_ref = temp_ref(witness.ty, witness_temp);
        let base_guard = match guard_base {
            Some(gb) => {
                let g = self.native_bit_subset(&w_ref, &gb)?;
                if !self.total_filter_predicate(&g) {
                    return None;
                }
                Some(g)
            }
            None => None,
        };
        Some(PinnedSubsetWitness { upfront: upfront.to_vec(), witness, base_guard, witness_temp })
    }

    /// Align encoded bitset `base_ir` with `other_ir` (encoded bitset or
    /// reducible constant set) onto one shared comparable bitset shape.
    fn try_align_bitset(&mut self, base_ir: &Expr, other_ir: &Expr) -> Option<(Expr, Expr, ShapeId)> {
        let (Some(ba), Some(oa)) = (self.set_elem_shape(base_ir), self.set_elem_shape(other_ir)) else {
            return None;
        };
        if !typed::shapes_comparable(&ba, &oa) {
            return None;
        }
        if let Some(aligned) = self.same_bitsets(base_ir, other_ir, true, true) {
            return Some(aligned);
        }
        if let Some(aligned) = self.converted_bitsets(base_ir, other_ir, false) {
            return Some(aligned);
        }
        if let ExprKind::Const(v) = &*other_ir.kind {
            if other_ir.ty == Ty::Val && v.is_set() && tlx_value::ops::is_reducible(v) {
                if let Some(o_bs) = self.const_bitset(v) {
                    return self.converted_bitsets(base_ir, &o_bs, false);
                }
            }
        }
        None
    }
}
