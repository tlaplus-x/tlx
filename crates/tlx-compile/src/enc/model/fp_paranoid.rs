//! `TLX_PARANOID` differential checks for encoded `SYMMETRY`, `VIEW`,
//! `ProjectedView`, and `SymView` fingerprinting.

use tlx_eval::{InterpModel, StateVals};
use tlx_layout::permute::PermPlan;
use tlx_layout::Layout;
use tlx_native::fp_words;
use tlx_runtime::{Model, ModelError};
use tlx_value::{ScalarsetLayout, Value};

use super::symmetry::{
    apply_coset_words, apply_factor_img, apply_var_perm_in, orbit_fp_factorized, orbit_fp_semi_factorized, FactorSymmetry,
    SemiFactorSymmetry, SymmetryEngine, SymmetryPlans,
};
use super::view::{CompiledView, ProjectedOrbit, ProjectedView, ViewEncoded};
use super::{EState, EncModel, SemFp};

/// Report a paranoid mismatch (compiled / IR code and the interpreter
/// disagree) by panicking: the search stops at once and the process fails
/// (see `tlx_runtime::explore`, which propagates worker panics).
#[cold]
#[track_caller]
pub(in crate::enc) fn mismatch(what: std::fmt::Arguments) -> ! {
    panic!("TLX_PARANOID: compiled code differs from the interpreter: {what}")
}

/// One state per line: `x = .., y = ..`.
pub(super) fn state_list(base: &InterpModel, states: &[Vec<Value>]) -> String {
    let vars = &base.ip.prog.vars;
    let line = |s: &Vec<Value>| {
        let parts: Vec<String> = s.iter().zip(vars.iter()).map(|(v, d)| format!("{} = {v}", d.name)).collect();
        format!("  {}", parts.join(", "))
    };
    if states.is_empty() {
        return "  (none)".into();
    }
    states.iter().map(line).collect::<Vec<_>>().join("\n")
}

/// Paranoid: fail unless the multisets of states `want` (interpreter) and
/// `got` (compiled / IR) are equal; `what` describes them.
pub(super) fn compare_states(base: &InterpModel, what: &dyn Fn() -> String, mut want: Vec<Vec<Value>>, mut got: Vec<Vec<Value>>) {
    want.sort();
    got.sort();
    if want == got {
        return;
    }
    // The differences (multiset differences of the sorted lists).
    let (mut missing, mut extra) = (Vec::new(), Vec::new());
    let (mut a, mut b) = (want.iter().peekable(), got.iter().peekable());
    loop {
        match (a.peek(), b.peek()) {
            (None, None) => break,
            (Some(x), Some(y)) if x == y => {
                a.next();
                b.next();
            }
            (Some(x), Some(y)) if x < y => missing.push(a.next().unwrap().clone()),
            (Some(_), None) => missing.push(a.next().unwrap().clone()),
            _ => extra.push(b.next().unwrap().clone()),
        }
    }
    mismatch(format_args!(
        "{}\ninterpreter ({} states):\n{}\ncompiled ({} states):\n{}\nmissing in compiled ({}):\n{}\nextra in compiled ({}):\n{}",
        what(),
        want.len(),
        state_list(base, &want),
        got.len(),
        state_list(base, &got),
        missing.len(),
        state_list(base, &missing),
        extra.len(),
        state_list(base, &extra)
    ));
}

/// Layout, semantic fingerprint metadata, and slot-to-source-variable mapping
/// for shared paranoid orbit walks over either full states or `ProjectedOrbit`
/// sub-layouts.
struct OrbitCheckTarget<'a> {
    layout: &'a Layout,
    sem: Option<&'a SemFp>,
    var_layouts: Option<&'a [ScalarsetLayout]>,
    /// Source state variable index per slot in `layout` (`None` = identity `0..n`).
    slot_vars: Option<&'a [usize]>,
    label: &'static str,
}

impl OrbitCheckTarget<'_> {
    fn has_store(&self) -> bool {
        self.sem.and_then(|s| s.store.as_ref()).is_some()
    }

    fn permute_slots(&self, model: &EncModel, full_vals: &[Value], map: &impl Fn(tlx_value::SymAtom) -> Option<Value>) -> Vec<Value> {
        match self.slot_vars {
            Some(vars) => vars
                .iter()
                .map(|&v| {
                    model.permute_var_value(v, &full_vals[v], map).expect("permute projected var").unwrap_or_else(|| full_vals[v].clone())
                })
                .collect(),
            None => model.permute_state_values(full_vals, map).expect("permute"),
        }
    }

    fn member_fp(&self, words: &[u64]) -> u64 {
        match self.sem {
            Some(s) => s.fp_state(self.layout, words),
            None => fp_words(words),
        }
    }
}

impl EncModel {
    /// Paranoid: verify that `state_is_orbit_cmp_safe` returning `true` agrees
    /// with `InterpModel::least_state_in_orbit` not raising a TLC comparison error.
    pub(super) fn check_orbit_cmp_safe(&self, words: &[u64]) {
        // SAFETY: valid words from the matching encoder/program, with published Dyn handles.
        let vals = unsafe { self.layout.decode_state_unchecked(words) };
        if let Err(e) = self.base.least_state_in_orbit(&vals) {
            mismatch(format_args!(
                "bijective tuple VIEW orbit-safety check missed TLC comparison error on state\n{}\ninterpreter: Err({e:?})",
                state_list(&self.base, std::slice::from_ref(&vals))
            ));
        }
    }

    /// Paranoid: word-level `least_perm_words` agrees with `InterpModel::least_perm`
    /// on the chosen orbit representative and its permuted words. Different
    /// permutation indices are fine when they select the same tied minimum:
    /// the compared state decides, while an evaluation error or a genuinely
    /// different representative is still a mismatch.
    pub(super) fn check_sym_view_least(&self, group: &[Vec<PermPlan>], words: &[u64], word_least: Option<usize>, best_buf: &[u64]) {
        // SAFETY: the matching encoder/program produced these words.
        // Active Dyn handles were published before this call.
        let original = unsafe { self.layout.decode_state_unchecked(words) };
        let decode = |i: usize| unsafe { self.layout.decode_var_unchecked(i, words) };
        let mut vals = StateVals::decoded(self.layout.vars.len(), &decode);
        let want = self.base.least_perm(&mut vals);
        drop(vals);
        let interp_least = match want {
            Ok(p) => p,
            Err(e) => mismatch(format_args!(
                "VIEW+SYMMETRY least_perm on state\n{}\ninterpreter: Err({e:?})\ncompiled:    Ok({word_least:?})",
                state_list(&self.base, std::slice::from_ref(&original))
            )),
        };
        // The state the compiled walk selected: its permuted words, or `words`
        // itself for the identity.
        // SAFETY: valid words from the matching encoder/program, with published Dyn handles.
        let compiled = unsafe { self.layout.decode_state_unchecked(if word_least.is_some() { best_buf } else { words }) };
        // The state the interpreter selected: its permutation applied to the
        // original values (the identity leaves them unchanged).
        let interp = match interp_least {
            None => original.clone(),
            Some(p) => {
                let Some(perm) = self.base.symmetry_maps().get(p) else {
                    mismatch(format_args!(
                        "VIEW+SYMMETRY least_perm on state\n{}\ninterpreter selected permutation {p} beyond symmetry_maps()",
                        state_list(&self.base, std::slice::from_ref(&original))
                    ))
                };
                match self.permute_state_values(&original, &|s| perm.get(&s).cloned()) {
                    Ok(out) => out,
                    Err(e) => mismatch(format_args!(
                        "VIEW+SYMMETRY least_perm on state\n{}\ninterpreter permutation {p}: {e:?}\ncompiled:    Ok({word_least:?})",
                        state_list(&self.base, std::slice::from_ref(&original))
                    )),
                }
            }
        };
        if interp != compiled {
            mismatch(format_args!(
                "VIEW+SYMMETRY least_perm on state\n{}\ninterpreter ({interp_least:?}):\n{}\ncompiled ({word_least:?}):\n{}",
                state_list(&self.base, std::slice::from_ref(&original)),
                state_list(&self.base, std::slice::from_ref(&interp)),
                state_list(&self.base, std::slice::from_ref(&compiled))
            ));
        }
        if let Some(p) = word_least {
            let mut want_words = vec![0u64; words.len()];
            for (i, plan) in group[p].iter().enumerate() {
                // SAFETY: valid words from the matching encoder/program, with published Dyn handles.
                unsafe { self.apply_var_perm(plan, i, words, &mut want_words) };
            }
            if best_buf != want_words.as_slice() {
                // SAFETY: valid words from the matching encoder/program, with published Dyn handles.
                let st = unsafe { self.layout.decode_state_unchecked(words) };
                mismatch(format_args!(
                    "VIEW+SYMMETRY permuted words (perm {p}) on state\n{}\nexpected: {want_words:?}\ngot:      {best_buf:?}",
                    state_list(&self.base, &[st])
                ));
            }
        }
    }

    /// Paranoid: factorized word-level `SymView` agrees with
    /// `InterpModel::least_state_in_orbit` for any group order (including `|G| > 720`).
    pub(super) fn check_sym_view_least_state(&self, words: &[u64], non_id: bool, best_buf: &[u64]) {
        // SAFETY: the matching encoder/program produced these words.
        // Active Dyn handles were published before this call.
        let original = unsafe { self.layout.decode_state_unchecked(words) };
        let interp = match self.base.least_state_in_orbit(&original) {
            Ok(Some(v)) => v,
            Ok(None) => original.clone(),
            Err(e) => mismatch(format_args!(
                "VIEW+SYMMETRY least_state_in_orbit on state\n{}\ninterpreter: Err({e:?})\ncompiled:    Ok(non_id={non_id})",
                state_list(&self.base, std::slice::from_ref(&original))
            )),
        };
        // SAFETY: valid words from the matching encoder/program, with published Dyn handles.
        let compiled = unsafe { self.layout.decode_state_unchecked(if non_id { best_buf } else { words }) };
        if interp != compiled {
            mismatch(format_args!(
                "VIEW+SYMMETRY factorized least representative on state\n{}\ninterpreter:\n{}\ncompiled (non_id={non_id}):\n{}",
                state_list(&self.base, std::slice::from_ref(&original)),
                state_list(&self.base, std::slice::from_ref(&interp)),
                state_list(&self.base, std::slice::from_ref(&compiled))
            ));
        }
    }

    /// Paranoid: verify every adjacent transposition generator `(k, k+1)` of
    /// every factor applies identically to value-level `ops::permute`, and
    /// (for `Fingerprint::Symmetry`) preserves the exact orbit fingerprint.
    /// Since adjacent transpositions generate `prod_g Sym(K_g)`, this verifies
    /// full orbit invariance in `O(sum_g n_g)` checks even when `|G| > 720`.
    pub(super) fn check_factor_generators(&self, fsym: &FactorSymmetry, words: &[u64], check_orbit: Option<u64>) {
        // SAFETY: the matching encoder/program produced these words.
        // Active Dyn handles were published before this call.
        let vals = unsafe { self.layout.decode_state_unchecked(words) };
        let target = OrbitCheckTarget {
            layout: &self.layout,
            sem: self.sem.as_ref(),
            var_layouts: self.base.scalarset_layouts(),
            slot_vars: None,
            label: "SYMMETRY (factorized)",
        };
        self.check_factor_generators_in(&target, fsym, &vals, words, check_orbit, |buf| {
            orbit_fp_factorized(fsym, target.layout, buf, target.sem)
        });
    }

    fn check_factor_generators_in(
        &self,
        target: &OrbitCheckTarget<'_>,
        fsym: &FactorSymmetry,
        full_vals: &[Value],
        words: &[u64],
        check_orbit: Option<u64>,
        orbit_fp: impl Fn(&[u64]) -> u64,
    ) -> bool {
        let has_store = target.has_store();
        let mut gen_img = fsym.fg.identity_img();
        let mut buf = Vec::with_capacity(words.len());
        for factor in fsym.fg.factors.iter() {
            let off = factor.offset;
            for k in 0..factor.keys.len() - 1 {
                gen_img[off + k] = (k + 1) as u16;
                gen_img[off + k + 1] = k as u16;
                apply_factor_img(fsym, target.layout, &gen_img, words, &mut buf);
                if has_store && tlx_layout::store::peek_full_hit() {
                    return false;
                }
                // SAFETY: valid words for `target.layout`, with published Dyn handles.
                let got = unsafe { target.layout.decode_state_unchecked(&buf) };
                let want = target.permute_slots(self, full_vals, &|m| fsym.fg.map_atom(m, &gen_img).cloned());
                if got != want {
                    mismatch(format_args!(
                        "{}: generator swap ({}, {}) on\n{}\ndecodes to {got:?}\ninstead of {want:?}",
                        target.label,
                        factor.keys[k].to_value(),
                        factor.keys[k + 1].to_value(),
                        state_list(&self.base, std::slice::from_ref(&full_vals.to_vec()))
                    ));
                }
                if let Some(expected_fp) = check_orbit {
                    let gen_fp = orbit_fp(&buf);
                    if gen_fp != expected_fp {
                        mismatch(format_args!(
                            "{}: orbit_fp not invariant under generator swap ({}, {}) on\n{}\noriginal fp: {expected_fp:#018x}\nswapped fp:  {gen_fp:#018x}",
                            target.label,
                            factor.keys[k].to_value(),
                            factor.keys[k + 1].to_value(),
                            state_list(&self.base, std::slice::from_ref(&full_vals.to_vec()))
                        ));
                    }
                }
                gen_img[off + k] = k as u16;
                gen_img[off + k + 1] = (k + 1) as u16;
            }
        }
        true
    }

    /// Paranoid: verify every adjacent transposition of `semi.factor` AND every
    /// non-identity coset in `semi.cosets` decodes identically to value-level
    /// `permute_var_value` and preserves `orbit_fp_semi_factorized`.
    pub(super) fn check_semi_factor_generators(&self, semi: &SemiFactorSymmetry, words: &[u64], check_orbit: Option<u64>) {
        // SAFETY: the matching encoder/program produced these words.
        // Active Dyn handles were published before this call.
        let vals = unsafe { self.layout.decode_state_unchecked(words) };
        let target = OrbitCheckTarget {
            layout: &self.layout,
            sem: self.sem.as_ref(),
            var_layouts: self.base.scalarset_layouts(),
            slot_vars: None,
            label: "SYMMETRY (semi-factorized)",
        };
        self.check_semi_factor_generators_in(&target, semi, &vals, words, check_orbit);
    }

    fn check_semi_factor_generators_in(
        &self,
        target: &OrbitCheckTarget<'_>,
        semi: &SemiFactorSymmetry,
        full_vals: &[Value],
        words: &[u64],
        check_orbit: Option<u64>,
    ) {
        if !self.check_factor_generators_in(target, &semi.factor, full_vals, words, check_orbit, |buf| {
            orbit_fp_semi_factorized(semi, target.layout, buf, target.sem)
        }) {
            return;
        }
        let has_store = target.has_store();
        let mut buf = vec![0u64; words.len()];
        for (plans, m) in semi.cosets.iter().zip(semi.raw_cosets.iter()) {
            apply_coset_words(target.layout, plans, false, words, &mut buf);
            if has_store && tlx_layout::store::peek_full_hit() {
                return;
            }
            // SAFETY: valid words for `target.layout`, with published Dyn handles.
            let got = unsafe { target.layout.decode_state_unchecked(&buf) };
            let want = target.permute_slots(self, full_vals, &|s| m.get(&s).cloned());
            if got != want {
                mismatch(format_args!(
                    "{}: coset permutation ({m:?}) on\n{}\ndecodes to {got:?}\ninstead of {want:?}",
                    target.label,
                    state_list(&self.base, std::slice::from_ref(&full_vals.to_vec()))
                ));
            }
            if let Some(expected_fp) = check_orbit {
                let coset_fp = orbit_fp_semi_factorized(semi, target.layout, &buf, target.sem);
                if coset_fp != expected_fp {
                    mismatch(format_args!(
                        "{}: orbit_fp not invariant under coset ({m:?}) on\n{}\noriginal fp: {expected_fp:#018x}\ncoset fp:    {coset_fp:#018x}",
                        target.label,
                        state_list(&self.base, std::slice::from_ref(&full_vals.to_vec()))
                    ));
                }
            }
        }
    }

    /// Paranoid: each permutation plan applied to `words` gives the
    /// encoding of the permuted values, and (when `check_orbit` is set for
    /// bijective plain-word explicit symmetry) preserves `orbit_fp_explicit_plans`.
    pub(super) fn check_permutations(&self, group: &[Vec<PermPlan>], words: &[u64], check_orbit: Option<(&SymmetryPlans, &[usize], u64)>) {
        // SAFETY: the matching encoder/program produced these words.
        // Active Dyn handles were published before this call.
        let vals = unsafe { self.layout.decode_state_unchecked(words) };
        let target = OrbitCheckTarget {
            layout: &self.layout,
            sem: self.sem.as_ref(),
            var_layouts: self.base.scalarset_layouts(),
            slot_vars: None,
            label: "SYMMETRY (explicit)",
        };
        self.check_permutations_in(&target, group, &vals, words, check_orbit).expect("plain-word explicit orbit check");
    }

    fn check_permutations_in(
        &self,
        target: &OrbitCheckTarget<'_>,
        group: &[Vec<PermPlan>],
        full_vals: &[Value],
        words: &[u64],
        check_orbit: Option<(&SymmetryPlans, &[usize], u64)>,
    ) -> Result<(), ModelError> {
        let has_store = target.has_store();
        let mut buf = vec![0u64; words.len()];
        let check_member = check_orbit.filter(|(plans, _, _)| plans.bijective);
        let mut found_orbit_fp = check_member.is_some_and(|(_, _, expected_fp)| target.member_fp(words) == expected_fp);
        for (plans, m) in group.iter().zip(self.base.symmetry_maps()) {
            buf.fill(0);
            for (i, p) in plans.iter().enumerate() {
                // SAFETY: valid words for `target.layout`, with published Dyn handles.
                unsafe { apply_var_perm_in(target.layout, p, i, words, &mut buf) };
            }
            if has_store && tlx_layout::store::peek_full_hit() {
                return Ok(());
            }
            // SAFETY: valid words for `target.layout`, with published Dyn handles.
            let got = unsafe { target.layout.decode_state_unchecked(&buf) };
            let want = target.permute_slots(self, full_vals, &|s| m.get(&s).cloned());
            if got != want {
                mismatch(format_args!(
                    "{}: the permuted encoding (permutation {m:?}) of\n{}\ndecodes to {got:?}\ninstead of {want:?}",
                    target.label,
                    state_list(&self.base, std::slice::from_ref(&full_vals.to_vec()))
                ));
            }
            if let Some((sym_plans, order, expected_fp)) = check_orbit {
                if sym_plans.bijective {
                    found_orbit_fp |= target.member_fp(&buf) == expected_fp;
                }
                let (perm_fp, _) = self.explicit_orbit_fp_in(sym_plans, order, target.layout, target.sem, target.var_layouts, &buf)?;
                if perm_fp != expected_fp {
                    mismatch(format_args!(
                        "{}: orbit_fp not invariant under permutation {m:?} on\n{}\noriginal fp: {expected_fp:#018x}\npermuted fp: {perm_fp:#018x}",
                        target.label,
                        state_list(&self.base, std::slice::from_ref(&full_vals.to_vec()))
                    ));
                }
            }
        }
        if let Some((_, _, expected_fp)) = check_member {
            if !found_orbit_fp {
                mismatch(format_args!(
                    "{}: orbit_fp {expected_fp:#018x} does not match any orbit member of\n{}",
                    target.label,
                    state_list(&self.base, std::slice::from_ref(&full_vals.to_vec()))
                ));
            }
        }
        Ok(())
    }

    /// Paranoid: verify that the interpreter's `VIEW` evaluation matches the
    /// static variable-tuple skeleton of `p.vars`.
    fn verify_projected_view_structure(&self, p: &ProjectedView, vals: &[Value], level: u32) -> Result<(), ModelError> {
        fn build_expected(
            ip: &tlx_eval::Interp,
            e: &tlx_sema::hir::Expr,
            vals: &[Value],
            vars: &mut std::slice::Iter<'_, usize>,
        ) -> Option<Value> {
            use tlx_sema::hir::{DefKind, ExprKind as H, OpRef};
            match &*e.kind {
                H::Var(v) => {
                    let expected = *vars.next()?;
                    (v.idx() == expected).then(|| vals[expected].clone())
                }
                H::Tuple(es) => {
                    let parts = es.iter().map(|c| build_expected(ip, c, vals, vars)).collect::<Option<Vec<_>>>()?;
                    Some(Value::tuple(parts))
                }
                H::Apply { op: OpRef::Def(d), args } if args.is_empty() => {
                    if ip.has_def_value(*d) {
                        return None;
                    }
                    let d = ip.redirect_def(*d);
                    if ip.has_def_value(d) {
                        return None;
                    }
                    let DefKind::Op(body) = &ip.prog.defs[d.idx()].kind else { return None };
                    build_expected(ip, body, vals, vars)
                }
                _ => None,
            }
        }
        let interp_val = self.view_value(vals, level)?;
        let mut iter = p.vars.iter();
        let expected_val = build_expected(&self.base.ip, self.base.view_expr().expect("VIEW"), vals, &mut iter)
            .filter(|_| iter.next().is_none())
            .and_then(|v| v.normalize().ok());
        if expected_val.as_ref() != Some(&interp_val) {
            mismatch(format_args!(
                "projected VIEW structure mismatch on state\n{}\ninterpreter: {interp_val:?}\nprojected:   {expected_val:?}",
                state_list(&self.base, std::slice::from_ref(&vals.to_vec()))
            ));
        }
        Ok(())
    }

    /// Paranoid: verify that the interpreter's `VIEW` evaluation matches the
    /// static variable-tuple skeleton of `p.vars`, and that re-encoding each
    /// retained variable canonically reproduces `got` bit-for-bit.
    pub(super) fn check_projected_view(&self, p: &ProjectedView, words: &[u64], level: u32, got: &[u64]) -> Result<(), ModelError> {
        // SAFETY: the matching encoder/program produced these words.
        // Active Dyn handles were published before this call.
        let vals = unsafe { self.layout.decode_state_unchecked(words) };
        self.verify_projected_view_structure(p, &vals, level)?;
        let mut want = vec![0u64; p.words];
        let mut off = 0usize;
        for &var in &p.vars {
            let node = self.layout.node(var);
            let w = node.words();
            let slot = &mut want[off..off + w];
            if node.encode_ref_digested(&vals[var], slot).is_err() {
                mismatch(format_args!(
                    "projected VIEW re-encode failed for var {var} on state\n{}",
                    state_list(&self.base, std::slice::from_ref(&vals))
                ));
            }
            if node.has_dynamic_witness() {
                node.canonicalize_words(slot);
            }
            off += w;
        }
        if want.as_slice() != got {
            mismatch(format_args!(
                "projected VIEW canonical words mismatch on state\n{}\nexpected: {want:?}\ngot:      {got:?}",
                state_list(&self.base, std::slice::from_ref(&vals))
            ));
        }
        Ok(())
    }

    /// Paranoid: verify that `ProjectedOrbit` extracts the exact retained tuple
    /// into `orb.layout`, that every symmetry generator/element on `orb.layout`
    /// agrees with value-level `permute_var_value` (respecting `ScalarsetLayout`s),
    /// and that `expected_fp` is invariant across the entire projected orbit.
    pub(super) fn check_projected_orbit(
        &self,
        p: &ProjectedView,
        orb: &ProjectedOrbit,
        words: &[u64],
        level: u32,
        expected_fp: u64,
        used_digest_fallback: bool,
    ) -> Result<(), ModelError> {
        // SAFETY: the matching encoder/program produced these words.
        // Active Dyn handles were published before this call.
        let vals = unsafe { self.layout.decode_state_unchecked(words) };
        self.verify_projected_view_structure(p, &vals, level)?;
        let proj = orb.with_projected_words(words, |s| s.to_vec());
        // SAFETY: `proj` was assembled from valid `self.layout` words into `orb.layout`
        // (whose slots match `p.vars` shapes), with published Dyn handles.
        let proj_vals = unsafe { orb.layout.decode_state_unchecked(&proj) };
        let want_proj: Vec<Value> = p.vars.iter().map(|&v| vals[v].clone()).collect();
        if proj_vals != want_proj {
            mismatch(format_args!(
                "projected orbit layout decode mismatch on state\n{}\nexpected: {want_proj:?}\ngot:      {proj_vals:?}",
                state_list(&self.base, std::slice::from_ref(&vals))
            ));
        }
        let has_store = orb.sem.as_ref().and_then(|s| s.store.as_ref()).is_some();
        if used_digest_fallback || (has_store && self.store_pressure()) {
            return Ok(());
        }
        let target = OrbitCheckTarget {
            layout: &orb.layout,
            sem: orb.sem.as_ref(),
            var_layouts: orb.var_layouts.as_deref(),
            slot_vars: Some(&p.vars),
            label: match &orb.engine {
                SymmetryEngine::Factorized(_) => "projected orbit (factorized)",
                SymmetryEngine::SemiFactorized(_) => "projected orbit (semi-factorized)",
                SymmetryEngine::Explicit(_) => "projected orbit (explicit)",
            },
        };
        tlx_layout::store::Store::with_full_hit(|| -> Result<(), ModelError> {
            match &orb.engine {
                SymmetryEngine::Factorized(fsym) => {
                    self.check_factor_generators_in(&target, fsym, &vals, &proj, Some(expected_fp), |buf| {
                        orbit_fp_factorized(fsym, target.layout, buf, target.sem)
                    });
                }
                SymmetryEngine::SemiFactorized(semi) => {
                    self.check_semi_factor_generators_in(&target, semi, &vals, &proj, Some(expected_fp))
                }
                SymmetryEngine::Explicit(plans) => {
                    self.check_permutations_in(&target, &plans.group, &vals, &proj, Some((plans, &orb.order, expected_fp)))?;
                }
            }
            Ok(())
        })
        .0
    }

    /// Paranoid: verify that a compiled `VIEW` encoding matches the
    /// interpreter's encoded `VIEW` value.
    pub(super) fn check_compiled_view(&self, v: &CompiledView, words: &[u64], level: u32, got: &[u64]) -> Result<(), ModelError> {
        match self.view_interpreted(v, words, level)? {
            ViewEncoded::Words(want) if got == want.as_slice() => Ok(()),
            want => {
                let st = self.base.render(&self.decode(&EState {
                    words: words.into(),
                    level,
                    fp: 0,
                    #[cfg(debug_assertions)]
                    model: self.id,
                }));
                mismatch(format_args!("VIEW on state\n{st}\ninterpreter: {want:?}\ncompiled:    {got:?}"));
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use std::sync::Arc;

    use tlx_layout::{Layout, Shape};
    use tlx_runtime::Options;
    use tlx_testkit::spec::load;
    use tlx_value::{Sym, Value};

    use super::super::fingerprint::Fingerprint;
    use super::super::symmetry::SymmetryEngine;
    use super::super::view::View;
    use super::super::EncModel;
    use crate::settings::Settings;

    fn paranoid_settings() -> Settings {
        Settings::from_lookup(|k| match k {
            "TLX_PARANOID" | "TLX_NO_NATIVE" => Some("1".into()),
            _ => None,
        })
        .unwrap()
    }

    fn atom_shape(names: &[&str]) -> Shape {
        let mut vals: Vec<Value> = names.iter().map(|s| Value::ModelValue(Sym::new(s))).collect();
        vals.sort();
        Shape::Atom(vals.into())
    }

    #[test]
    fn paranoid_exercises_symmetry_view_and_sym_view_paths() {
        let settings = paranoid_settings();
        let opts = Options { workers: 1, check_deadlock: false, ..Default::default() };
        let atom = atom_shape(&["n1", "n2", "n3"]);

        // 1. Factorized SYMMETRY + bijective tuple VIEW with Shape::Dyn
        //    (exercises check_factor_generators and check_orbit_cmp_safe).
        let src_factor = r#"---- MODULE ParanoidFactor ----
EXTENDS Integers, TLC
CONSTANT N
VARIABLES a, d
Sym == Permutations(N)
V == <<a, d>>
Init == a \in N /\ d \in N
Next == a' \in N /\ d' = a
===="#;
        let cfg_factor = "CONSTANT N = {n1, n2, n3}\nINIT Init\nNEXT Next\nSYMMETRY Sym\nVIEW V\nCHECK_DEADLOCK FALSE\n";
        let base_factor = Arc::new(load(src_factor, cfg_factor));
        let model_factor = EncModel::new(base_factor.clone(), Arc::new(Layout::new(vec![atom.clone(), Shape::Dyn])), vec![], &settings);
        assert!(matches!(model_factor.fp, Fingerprint::Symmetry { engine: SymmetryEngine::Factorized(_), check_tlc_errors: true, .. }));
        let interp = tlx_runtime::explore(&*base_factor, &opts);
        let got = tlx_runtime::explore(&model_factor, &opts);
        assert_eq!(
            (got.stats.generated, got.stats.distinct, got.stats.depth),
            (interp.stats.generated, interp.stats.distinct, interp.stats.depth)
        );

        // 2. Explicit SYMMETRY (cyclic 3-element subgroup, not a full Permutations product)
        //    + Compiled VIEW & Projected VIEW & SymView (exercises check_permutations,
        //    check_sym_view_least, check_compiled_view, check_projected_view).
        let src_explicit = r#"---- MODULE ParanoidExplicit ----
EXTENDS Integers, TLC
CONSTANT N, n1, n2, n3
VARIABLES a, b, c
Cycle(x) == IF x = n1 THEN n2 ELSE IF x = n2 THEN n3 ELSE n1
Sym == {
    [x \in N |-> x],
    [x \in N |-> Cycle(x)],
    [x \in N |-> Cycle(Cycle(x))]
}
ProjV == <<a, b>>
CompV == <<a, c + 1>>
Init == a \in N /\ b \in N /\ c = 0
Next == a' \in N /\ b' = a /\ c' = (c + 1) % 2
===="#;
        let cfg_base =
            "CONSTANT N = {n1, n2, n3}\nCONSTANT n1 = n1\nCONSTANT n2 = n2\nCONSTANT n3 = n3\nINIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n";
        let layout_abc = Arc::new(Layout::new(vec![atom.clone(), atom.clone(), Shape::Int { lo: 0, hi: 1 }]));

        // 2a. Explicit SYMMETRY only (check_permutations).
        let base_exp_sym = Arc::new(load(src_explicit, &format!("{cfg_base}SYMMETRY Sym\n")));
        let model_exp_sym = EncModel::new(base_exp_sym.clone(), layout_abc.clone(), vec![], &settings);
        assert!(matches!(model_exp_sym.fp, Fingerprint::Symmetry { engine: SymmetryEngine::Explicit(_), .. }));
        let interp = tlx_runtime::explore(&*base_exp_sym, &opts);
        let got = tlx_runtime::explore(&model_exp_sym, &opts);
        assert_eq!(
            (got.stats.generated, got.stats.distinct, got.stats.depth),
            (interp.stats.generated, interp.stats.distinct, interp.stats.depth)
        );

        // 2b. Compiled VIEW only (check_compiled_view).
        let base_comp_v = Arc::new(load(src_explicit, &format!("{cfg_base}VIEW CompV\n")));
        let comp_v_def = crate::enc::speculate::view_def(&base_comp_v).unwrap();
        let comp_v_shape = Shape::Tuple(Arc::from([atom.clone(), Shape::Int { lo: 1, hi: 2 }]));
        let model_comp_v = EncModel::new(base_comp_v.clone(), layout_abc.clone(), vec![(comp_v_def, comp_v_shape.clone())], &settings);
        assert!(matches!(model_comp_v.fp, Fingerprint::View(View::Compiled(_))));
        let interp = tlx_runtime::explore(&*base_comp_v, &opts);
        let got = tlx_runtime::explore(&model_comp_v, &opts);
        assert_eq!(
            (got.stats.generated, got.stats.distinct, got.stats.depth),
            (interp.stats.generated, interp.stats.distinct, interp.stats.depth)
        );

        // 2c. Explicit SymView + Projected VIEW (check_permutations, check_sym_view_least, check_projected_view).
        let base_exp_proj = Arc::new(load(src_explicit, &format!("{cfg_base}SYMMETRY Sym\nVIEW ProjV\n")));
        let model_exp_proj = EncModel::new(base_exp_proj.clone(), layout_abc.clone(), vec![], &settings);
        assert!(matches!(model_exp_proj.fp, Fingerprint::SymView { engine: SymmetryEngine::Explicit(_), view: View::Projected(_), .. }));
        let interp = tlx_runtime::explore(&*base_exp_proj, &opts);
        let got = tlx_runtime::explore(&model_exp_proj, &opts);
        assert_eq!(
            (got.stats.generated, got.stats.distinct, got.stats.depth),
            (interp.stats.generated, interp.stats.distinct, interp.stats.depth)
        );

        // 2d. Explicit SymView + Compiled VIEW (check_permutations, check_sym_view_least, check_compiled_view).
        let base_exp_comp = Arc::new(load(src_explicit, &format!("{cfg_base}SYMMETRY Sym\nVIEW CompV\n")));
        let comp_v_def2 = crate::enc::speculate::view_def(&base_exp_comp).unwrap();
        let model_exp_comp = EncModel::new(base_exp_comp.clone(), layout_abc.clone(), vec![(comp_v_def2, comp_v_shape.clone())], &settings);
        assert!(matches!(model_exp_comp.fp, Fingerprint::SymView { engine: SymmetryEngine::Explicit(_), view: View::Compiled(_), .. }));
        let interp = tlx_runtime::explore(&*base_exp_comp, &opts);
        let got = tlx_runtime::explore(&model_exp_comp, &opts);
        assert_eq!(
            (got.stats.generated, got.stats.distinct, got.stats.depth),
            (interp.stats.generated, interp.stats.distinct, interp.stats.depth)
        );

        // 3. Factorized SymView + Compiled VIEW (check_factor_generators, check_sym_view_least_state, check_compiled_view).
        let src_fac_comp = r#"---- MODULE ParanoidFactorComp ----
EXTENDS Integers, TLC
CONSTANT N
VARIABLES a, c
Sym == Permutations(N)
CompV == <<a, c + 1>>
Init == a \in N /\ c = 0
Next == a' \in N /\ c' = (c + 1) % 2
===="#;
        let cfg_fac_comp = "CONSTANT N = {n1, n2, n3}\nINIT Init\nNEXT Next\nSYMMETRY Sym\nVIEW CompV\nCHECK_DEADLOCK FALSE\n";
        let base_fac_comp = Arc::new(load(src_fac_comp, cfg_fac_comp));
        let fac_comp_def = crate::enc::speculate::view_def(&base_fac_comp).unwrap();
        let layout_ac = Arc::new(Layout::new(vec![atom, Shape::Int { lo: 0, hi: 1 }]));
        let model_fac_comp = EncModel::new(base_fac_comp.clone(), layout_ac, vec![(fac_comp_def, comp_v_shape)], &settings);
        assert!(matches!(model_fac_comp.fp, Fingerprint::SymView { engine: SymmetryEngine::Factorized(_), view: View::Compiled(_), .. }));
        let interp = tlx_runtime::explore(&*base_fac_comp, &opts);
        let got = tlx_runtime::explore(&model_fac_comp, &opts);
        assert_eq!(
            (got.stats.generated, got.stats.distinct, got.stats.depth),
            (interp.stats.generated, interp.stats.distinct, interp.stats.depth)
        );
    }
}
