//! Builtin expression totality, checked 32-bit arithmetic, and projection-scoped
//! arithmetic allowances for `TotalityChecker`.

use super::super::shape::*;
use super::super::{CheckEnv, Shape, TotalityChecker, MAX_I32_U32};
use crate::{builtins::Builtin as B, hir::*};

impl<'a> TotalityChecker<'a> {
    pub(super) fn check_builtin(
        &self,
        e: &Expr,
        (op, args): (B, &[Expr]),
        allow_prime: bool,
        in_prime: bool,
        env: &CheckEnv,
        steps: &mut usize,
    ) -> Option<Shape> {
        match (op, args) {
            (B::Prime, [a]) if allow_prime && !in_prime => self.check_expr(a, allow_prime, true, env, steps),
            (B::TLCEval, [a]) => self.check_expr(a, allow_prime, in_prime, env, steps),
            (
                B::Not
                | B::Implies
                | B::Equiv
                | B::Eq
                | B::Neq
                | B::In
                | B::NotIn
                | B::SubsetEq
                | B::Lt
                | B::Le
                | B::Gt
                | B::Ge
                | B::IsFiniteSet
                | B::IsInjective
                | B::IsABag
                | B::BagIn
                | B::SqSubseteq,
                _,
            ) => self.check_form(e, allow_prime, in_prime, env, steps).then_some(Shape::Bool),
            (
                B::Boolean
                | B::DotDot
                | B::Cup
                | B::Cap
                | B::SetMinus
                | B::Subset
                | B::KSubset
                | B::Union
                | B::Times
                | B::Domain
                | B::Cardinality,
                _,
            ) => self.check_set_builtin(op, args, allow_prime, in_prime, env, steps),
            (B::SelectSeq | B::Len | B::Append | B::Concat | B::Head | B::Tail | B::SubSeq | B::ColonGt | B::AtAt, _) => {
                self.check_seq_or_fn_builtin(e, op, args, allow_prime, in_prime, env, steps)
            }
            // Strict checked 32-bit signed arithmetic across all modes, plus
            // scoped mathematical Nat counter increments when certifying
            // threshold-counter/symmetry compositions.
            (B::Plus, [a, b]) => self
                .check_arith_bin((a, b), allow_prime, in_prime, env, steps, arith_add)
                .or_else(|| self.check_threshold_counter_add(a, b, allow_prime, in_prime, env, steps)),
            (B::Minus, [a, b]) => self.check_arith_bin((a, b), allow_prime, in_prime, env, steps, arith_sub),
            (B::Mul, [a, b]) => self.check_arith_bin((a, b), allow_prime, in_prime, env, steps, arith_mul),
            (B::Div, [a, b]) => self.check_arith_bin((a, b), allow_prime, in_prime, env, steps, arith_div_pos),
            (B::Mod, [a, b]) => self.check_arith_bin((a, b), allow_prime, in_prime, env, steps, arith_mod_pos),
            (B::Pow, [a, b]) => self.check_arith_bin((a, b), allow_prime, in_prime, env, steps, arith_pow),
            (B::Gcd, [a, b]) => {
                let sa = self.check_expr(a, allow_prime, in_prime, env, steps)?;
                let sb = self.check_expr(b, allow_prime, in_prime, env, steps)?;
                match (sa, sb) {
                    (Shape::Int(Some((al, _))), Shape::Int(Some((bl, _)))) if al > i32::MIN && bl > i32::MIN => {
                        Some(Shape::Int(Some((0, i32::MAX))))
                    }
                    (sa, sb) if env.partial_key_free && is_int_shape(&sa) && is_int_shape(&sb) => Some(Shape::Int(None)),
                    _ => None,
                }
            }
            (B::Neg, [a]) => match self.check_expr(a, allow_prime, in_prime, env, steps)? {
                Shape::Bottom => Some(Shape::Bottom),
                Shape::Int(Some((lo, hi))) => {
                    arith_neg(lo, hi).map(|b| Shape::Int(Some(b))).or_else(|| env.partial_key_free.then_some(Shape::Int(None)))
                }
                Shape::Int(None) if env.partial_key_free => Some(Shape::Int(None)),
                _ => None,
            },
            (B::FoldSet, [op_lam, base, set]) => self.check_fold_set(op_lam, base, set, allow_prime, in_prime, env, steps),
            (B::FoldFunction, [op_lam, base, fun]) => self.check_fold_function(op_lam, base, fun, allow_prime, in_prime, env, steps),
            (B::FoldFunctionOnSet, [op_lam, base, fun, indices]) => {
                self.check_fold_function_on_set(op_lam, base, fun, indices, allow_prime, in_prime, env, steps)
            }
            (B::MapThenFoldSet, [op_lam, base, f_lam, choose_lam, set, ..]) if args.len() == 5 || args.len() == 6 => {
                self.check_map_then_fold_set(op_lam, base, f_lam, choose_lam, set, args.get(5), allow_prime, in_prime, env, steps)
            }
            (B::FoldSeq, [op_lam, base, seq]) => {
                if self.is_definitely_seq(seq, in_prime, env) {
                    self.check_seq_fold(op_lam, base, seq, false, false, false, allow_prime, in_prime, env, steps)
                } else {
                    self.check_fold_function(op_lam, base, seq, allow_prime, in_prime, env, steps)
                }
            }
            (B::FoldLeft, [op_lam, base, seq]) => {
                self.check_seq_fold(op_lam, base, seq, false, false, true, allow_prime, in_prime, env, steps)
            }
            (B::FoldRight, [op_lam, seq, base]) => {
                self.check_seq_fold(op_lam, base, seq, true, false, false, allow_prime, in_prime, env, steps)
            }
            (B::FoldLeftDomain, [op_lam, base, seq]) => {
                self.check_seq_fold(op_lam, base, seq, false, true, true, allow_prime, in_prime, env, steps)
            }
            (B::FoldRightDomain, [op_lam, seq, base]) => {
                self.check_seq_fold(op_lam, base, seq, true, true, false, allow_prime, in_prime, env, steps)
            }
            _ => self.check_bag_builtin(op, args, allow_prime, in_prime, env, steps),
        }
    }

    fn check_set_builtin(
        &self,
        op: B,
        args: &[Expr],
        allow_prime: bool,
        in_prime: bool,
        env: &CheckEnv,
        steps: &mut usize,
    ) -> Option<Shape> {
        match (op, args) {
            (B::Boolean, []) => Some(Shape::Set { elem: Box::new(Shape::Bool), finite: true, max_card: Some(2) }),
            (B::DotDot, [a, b]) => {
                let sa = self.check_expr(a, allow_prime, in_prime, env, steps)?;
                let sb = self.check_expr(b, allow_prime, in_prime, env, steps)?;
                match (sa, sb) {
                    (Shape::Int(Some((al, ah))), Shape::Int(Some((_bl, bh)))) => {
                        let max_card =
                            if bh < al { 0 } else { u32::try_from(bh as i128 - al as i128 + 1).ok().filter(|&v| v <= MAX_I32_U32)? };
                        let elem = if bh < al { Shape::Bottom } else { Shape::Int(Some((al, bh.max(ah)))) };
                        Some(Shape::Set { elem: Box::new(elem), finite: true, max_card: Some(max_card) })
                    }
                    (Shape::Int(Some((1, 1))), Shape::Int(None))
                        if self.allow_unbounded_seq_len
                            && matches!(&*b.kind, ExprKind::Builtin { op: B::Len, args } if args.len() == 1 && self.is_definitely_seq(&args[0], in_prime, env)) =>
                    {
                        Some(Shape::Set { elem: Box::new(Shape::Int(None)), finite: true, max_card: None })
                    }
                    _ => None,
                }
            }
            (B::Cup, [a, b]) => {
                let (ea, ca) = self.check_enumerable_set(a, allow_prime, in_prime, env, steps)?;
                let (eb, cb) = self.check_enumerable_set(b, allow_prime, in_prime, env, steps)?;
                if !shapes_comparable(&ea, &eb) {
                    return None;
                }
                let joined = join_shape(&ea, &eb);
                let card = ca.checked_add(cb).or_else(|| shape_universe_size(&joined, self.groups)).filter(|&v| v <= MAX_I32_U32)?;
                Some(Shape::Set { elem: Box::new(joined), finite: true, max_card: Some(card) })
            }
            (B::Cap, [a, b]) => {
                let (ea, ca) = self.check_enumerable_set(a, allow_prime, in_prime, env, steps)?;
                let (eb, cb) = self.check_enumerable_set(b, allow_prime, in_prime, env, steps)?;
                if !shapes_comparable(&ea, &eb)
                    || !self.check_membership(&ea, b, allow_prime, in_prime, env, steps)
                    || !self.check_membership(&eb, a, allow_prime, in_prime, env, steps)
                {
                    return None;
                }
                Some(Shape::Set { elem: Box::new(join_shape(&ea, &eb)), finite: true, max_card: Some(ca.min(cb)) })
            }
            (B::SetMinus, [a, b]) => {
                let (ea, ca) = self.check_enumerable_set(a, allow_prime, in_prime, env, steps)?;
                let (eb, _) = self.check_enumerable_set(b, allow_prime, in_prime, env, steps)?;
                if !shapes_comparable(&ea, &eb) || !self.check_membership(&ea, b, allow_prime, in_prime, env, steps) {
                    return None;
                }
                Some(Shape::Set { elem: Box::new(ea), finite: true, max_card: Some(ca) })
            }
            (B::Subset, [a]) => {
                let (ea, ca) = self.check_enumerable_set(a, allow_prime, in_prime, env, steps)?;
                if ca > 30 {
                    return None;
                }
                Some(Shape::Set {
                    elem: Box::new(Shape::Set { elem: Box::new(ea), finite: true, max_card: Some(ca) }),
                    finite: true,
                    max_card: Some(1u32 << ca),
                })
            }
            (B::KSubset, [k, a]) => {
                let Shape::Int(Some((kl, _))) = self.check_expr(k, allow_prime, in_prime, env, steps)? else { return None };
                if kl < 0 {
                    return None;
                }
                let (ea, ca) = self.check_enumerable_set(a, allow_prime, in_prime, env, steps)?;
                if ca > 30 {
                    return None;
                }
                Some(Shape::Set {
                    elem: Box::new(Shape::Set { elem: Box::new(ea), finite: true, max_card: Some(ca) }),
                    finite: true,
                    max_card: Some(1u32 << ca),
                })
            }
            (B::Union, [a]) => {
                let (outer, oc) = self.check_enumerable_set(a, allow_prime, in_prime, env, steps)?;
                match outer {
                    Shape::Bottom => Some(Shape::Set { elem: Box::new(Shape::Bottom), finite: true, max_card: Some(0) }),
                    Shape::Set { elem, finite: true, max_card } => {
                        if !shape_self_comparable(&elem) || !shape_has_safe_set_cards(&elem, self.groups) {
                            return None;
                        }
                        let ic = max_card.or_else(|| shape_universe_size(&elem, self.groups)).filter(|&v| v <= MAX_I32_U32)?;
                        let card = oc.checked_mul(ic).or_else(|| shape_universe_size(&elem, self.groups)).filter(|&v| v <= MAX_I32_U32)?;
                        Some(Shape::Set { elem, finite: true, max_card: Some(card) })
                    }
                    _ => None,
                }
            }
            (B::Times, es) if es.len() >= 2 => {
                let mut parts = Vec::with_capacity(es.len());
                let mut card: Option<u32> = Some(1);
                for x in es {
                    let (e, c) = self.check_enumerable_set(x, allow_prime, in_prime, env, steps)?;
                    parts.push(e);
                    card = card.and_then(|a| a.checked_mul(c)).filter(|&v| v <= MAX_I32_U32);
                }
                let elem = Shape::tuple(parts);
                let card = card.or_else(|| shape_universe_size(&elem, self.groups)).filter(|&v| v <= MAX_I32_U32)?;
                Some(Shape::Set { elem: Box::new(elem), finite: true, max_card: Some(card) })
            }
            (B::Domain, [f]) => {
                let fs = self.check_expr(f, allow_prime, in_prime, env, steps)?;
                match domain_of_shape(&fs) {
                    Shape::Set { elem, finite: true, max_card } => {
                        let card = max_card.or_else(|| shape_universe_size(&elem, self.groups)).filter(|&v| v <= MAX_I32_U32)?;
                        Some(Shape::Set { elem, finite: true, max_card: Some(card) })
                    }
                    _ => None,
                }
            }
            (B::Cardinality, [s]) => {
                let (_, max_c) = self.check_enumerable_set(s, allow_prime, in_prime, env, steps)?;
                Some(Shape::Int(Some((0, max_c as i32))))
            }
            _ => None,
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn check_seq_or_fn_builtin(
        &self,
        e: &Expr,
        op: B,
        args: &[Expr],
        allow_prime: bool,
        in_prime: bool,
        env: &CheckEnv,
        steps: &mut usize,
    ) -> Option<Shape> {
        match (op, args) {
            (B::SelectSeq, [s, lam]) => {
                let ss = self.check_expr(s, allow_prime, in_prime, env, steps)?;
                let (elem, _, max_len) = seq_elem_bounds(&ss)?;
                let ExprKind::Lambda { params, body } = &*lam.kind else { return None };
                if params.len() != 1 {
                    return None;
                }
                let mut local_env = env.clone();
                local_env.bind_local(params[0], elem.clone(), None);
                if !self.check_form(body, allow_prime, in_prime, &local_env, steps) {
                    return None;
                }
                Some(Shape::Seq { elem: Box::new(elem), min_len: 0, max_len })
            }
            (B::Len, [s]) => match self.check_expr(s, allow_prime, in_prime, env, steps)? {
                Shape::Bottom => Some(Shape::Bottom),
                Shape::Tuple(ts) => i32::try_from(ts.len()).ok().map(|n| Shape::Int(Some((n, n)))),
                Shape::Seq { min_len, max_len: Some(hi), .. } if hi <= MAX_I32_U32 => {
                    Some(Shape::Int(Some((min_len.min(MAX_I32_U32) as i32, hi as i32))))
                }
                Shape::Seq { .. } if self.allow_unbounded_seq_len || env.partial_key_free => Some(Shape::Int(None)),
                _ => None,
            },
            (B::Append, [s, x]) => {
                let ex = self.check_expr(x, allow_prime, in_prime, env, steps)?;
                match self.check_expr(s, allow_prime, in_prime, env, steps)? {
                    Shape::Tuple(mut ts) => {
                        std::sync::Arc::make_mut(&mut ts).push(ex);
                        Some(Shape::Tuple(ts))
                    }
                    Shape::Seq { elem, min_len, max_len: Some(hi) } if hi < MAX_I32_U32 => {
                        let joined = join_shape(&elem, &ex);
                        if self.has_int_groups() && shape_contains_top(&joined) {
                            return None;
                        }
                        Some(Shape::Seq { elem: Box::new(joined), min_len: min_len.saturating_add(1), max_len: Some(hi + 1) })
                    }
                    Shape::Seq { elem, min_len, .. } if env.partial_key_free => {
                        let joined = join_shape(&elem, &ex);
                        if self.has_int_groups() && shape_contains_top(&joined) {
                            return None;
                        }
                        Some(Shape::Seq { elem: Box::new(joined), min_len: min_len.saturating_add(1), max_len: None })
                    }
                    _ => None,
                }
            }
            (B::Concat, [a, b]) => {
                let sa = self.check_expr(a, allow_prime, in_prime, env, steps)?;
                let sb = self.check_expr(b, allow_prime, in_prime, env, steps)?;
                match (sa, sb) {
                    (Shape::Tuple(mut ta), Shape::Tuple(tb)) => {
                        std::sync::Arc::make_mut(&mut ta).extend(tb.iter().cloned());
                        Some(Shape::Tuple(ta))
                    }
                    (a, b) => {
                        let (ea, lo1, hi1) = seq_elem_bounds(&a)?;
                        let (eb, lo2, hi2) = seq_elem_bounds(&b)?;
                        let joined = join_shape(&ea, &eb);
                        if self.has_int_groups() && shape_contains_top(&joined) {
                            return None;
                        }
                        let hi = hi1.and_then(|x| hi2.and_then(|y| x.checked_add(y))).filter(|&v| v <= MAX_I32_U32);
                        if hi.is_none() && !env.partial_key_free {
                            return None;
                        }
                        Some(Shape::Seq { elem: Box::new(joined), min_len: lo1.saturating_add(lo2), max_len: hi })
                    }
                }
            }
            (B::Head, [s]) => match self.check_expr(s, allow_prime, in_prime, env, steps)? {
                Shape::Tuple(ts) if !ts.is_empty() => Some(ts[0].clone()),
                Shape::Tuple(_) if env.partial_key_free => Some(Shape::Bottom),
                Shape::Seq { elem, min_len, .. } if min_len >= 1 || env.partial_key_free => Some(*elem),
                _ => None,
            },
            (B::Tail, [s]) => match self.check_expr(s, allow_prime, in_prime, env, steps)? {
                Shape::Tuple(ts) if !ts.is_empty() => Some(Shape::tuple(ts[1..].to_vec())),
                Shape::Tuple(_) if env.partial_key_free => Some(Shape::Bottom),
                Shape::Seq { elem, min_len, max_len } if min_len >= 1 || env.partial_key_free => {
                    Some(Shape::Seq { elem, min_len: min_len.saturating_sub(1), max_len: max_len.map(|m| m.saturating_sub(1)) })
                }
                _ => None,
            },
            (B::SubSeq, [s, lo, hi]) => {
                let ss = self.check_expr(s, allow_prime, in_prime, env, steps)?;
                let (elem, min_len, max_len) = seq_elem_bounds(&ss)?;
                if self.has_int_groups() && shape_contains_top(&elem) {
                    return None;
                }
                let s_lo = self.check_expr(lo, allow_prime, in_prime, env, steps)?;
                let s_hi = self.check_expr(hi, allow_prime, in_prime, env, steps)?;
                if let (Shape::Int(Some((l_lo, _))), Shape::Int(Some((h_lo, h_hi)))) = (&s_lo, &s_hi) {
                    if *l_lo > *h_hi || (*l_lo >= 1 && (*h_hi as u32) <= min_len && *h_lo >= 0) {
                        return Some(Shape::Seq { elem: Box::new(elem), min_len: 0, max_len });
                    }
                }
                if env.partial_key_free && is_int_shape(&s_lo) && is_int_shape(&s_hi) {
                    Some(Shape::Seq { elem: Box::new(elem), min_len: 0, max_len })
                } else {
                    None
                }
            }
            (B::ColonGt, [k, v]) => {
                let ks = self.check_expr(k, allow_prime, in_prime, env, steps)?;
                let vs = self.check_expr(v, allow_prime, in_prime, env, steps)?;
                if let ExprKind::Str(s) = &*k.kind {
                    if !self.all_keys.contains_str(s) {
                        return Some(Shape::record(std::collections::BTreeMap::from([(s.clone(), vs)])));
                    }
                }
                let exact_dom = match &*k.kind {
                    ExprKind::Num(_) => true,
                    ExprKind::Str(s) => !self.all_keys.contains_str(s),
                    _ => false,
                };
                Some(Shape::Func { dom: Box::new(ks), exact_dom, range: Box::new(vs), max_dom: Some(1) })
            }
            (B::AtAt, [a, b]) => {
                if let Some(sh) = self.try_closed_const_shape(e) {
                    return Some(sh);
                }
                let sa = self.check_expr(a, allow_prime, in_prime, env, steps)?;
                let sb = self.check_expr(b, allow_prime, in_prime, env, steps)?;
                if let (Shape::Record(ma), Shape::Record(mb)) = (&sa, &sb) {
                    if ma.len() + mb.len() <= 64 {
                        let mut merged = (**mb).clone();
                        for (k, v) in ma.iter() {
                            merged.insert(k.clone(), v.clone());
                        }
                        return Some(Shape::record(merged));
                    }
                }
                let (da, ra, ca) = fn_dom_range(&sa)?;
                let (db, rb, cb) = fn_dom_range(&sb)?;
                if !shapes_comparable(&da, &db)
                    || !shape_self_comparable(&da)
                    || !shape_self_comparable(&db)
                    || !shape_has_safe_set_cards(&da, self.groups)
                    || !shape_has_safe_set_cards(&db, self.groups)
                {
                    return None;
                }
                let joined_dom = join_shape(&da, &db);
                let joined_ran = join_shape(&ra, &rb);
                if self.has_int_groups() && (shape_contains_top(&joined_dom) || shape_contains_top(&joined_ran)) {
                    return None;
                }
                let ca = ca.or_else(|| shape_universe_size(&da, self.groups));
                let cb = cb.or_else(|| shape_universe_size(&db, self.groups));
                let card = ca
                    .and_then(|x| cb.and_then(|y| x.checked_add(y)))
                    .or_else(|| shape_universe_size(&joined_dom, self.groups))
                    .filter(|&v| v <= MAX_I32_U32)?;
                Some(Shape::Func { dom: Box::new(joined_dom), exact_dom: false, range: Box::new(joined_ran), max_dom: Some(card) })
            }
            _ => None,
        }
    }

    /// Scoped strictly to certified relative-age projections: accepts
    /// `(stamp + d) cmp clock` / `clock cmp (stamp + d)` (or `stamp cmp clock`)
    /// where `clock` is the proven mathematical clock variable, `0 <= d <= i32::MAX / 2`,
    /// and `stamp` itself passes strict totality as an integer expression.
    pub(super) fn check_age_deadline_cmp(
        &self,
        a: &Expr,
        b: &Expr,
        allow_prime: bool,
        in_prime: bool,
        env: &CheckEnv,
        steps: &mut usize,
    ) -> bool {
        let Some(clock) = self.age_clock else {
            return false;
        };
        let is_clock = |e: &Expr| matches!(&*e.kind, ExprKind::Var(v) if *v == clock);
        let other = if is_clock(a) {
            b
        } else if is_clock(b) {
            a
        } else {
            return false;
        };
        let stamp = match &*other.kind {
            ExprKind::Builtin { op: B::Plus, args } if args.len() == 2 => match (&*args[0].kind, &*args[1].kind) {
                (_, ExprKind::Num(d)) if *d >= 0 && *d <= (i32::MAX / 2) as i128 => &args[0],
                (ExprKind::Num(d), _) if *d >= 0 && *d <= (i32::MAX / 2) as i128 => &args[1],
                _ => return false,
            },
            _ => other,
        };
        self.check_expr(stamp, allow_prime, in_prime, env, steps).is_some_and(|s| is_int_shape(&s))
    }

    /// Scoped strictly to certified threshold-counter/symmetry compositions:
    /// accepts `counter + d` / `d + counter` where `counter` is a proven
    /// mathematical Nat counter variable (or its map lookup / `@`) and `d` is
    /// a non-negative bounded integer constant. Returns `Shape::Int(None)` so
    /// the unbounded result cannot feed back into checked 32-bit arithmetic.
    fn check_threshold_counter_add(
        &self,
        a: &Expr,
        b: &Expr,
        allow_prime: bool,
        in_prime: bool,
        env: &CheckEnv,
        steps: &mut usize,
    ) -> Option<Shape> {
        if self.threshold_counters.is_empty() || in_prime {
            return None;
        }
        let is_counter_read = |e: &Expr| -> bool {
            match &*e.kind {
                ExprKind::Var(v) => self.threshold_counters.contains(v),
                ExprKind::At => env.at_is_threshold_counter,
                ExprKind::FnApp { func, args } if args.len() == 1 => {
                    matches!(&*func.kind, ExprKind::Var(v) if self.threshold_counters.contains(v))
                }
                _ => false,
            }
        };
        for (ctr, delta) in [(a, b), (b, a)] {
            if !is_counter_read(ctr) {
                continue;
            }
            let Shape::Int(Some((lo, hi))) = self.check_expr(delta, allow_prime, in_prime, env, steps)? else {
                continue;
            };
            if lo < 0 || hi > i32::MAX / 2 {
                continue;
            }
            if self.check_expr(ctr, allow_prime, in_prime, env, steps).is_some_and(|s| is_int_shape(&s)) {
                return Some(Shape::Int(None));
            }
        }
        None
    }

    fn check_arith_bin(
        &self,
        (a, b): (&Expr, &Expr),
        allow_prime: bool,
        in_prime: bool,
        env: &CheckEnv,
        steps: &mut usize,
        op: fn((i32, i32), (i32, i32)) -> Option<(i32, i32)>,
    ) -> Option<Shape> {
        let sa = self.check_expr(a, allow_prime, in_prime, env, steps)?;
        let sb = self.check_expr(b, allow_prime, in_prime, env, steps)?;
        if !is_int_shape(&sa) || !is_int_shape(&sb) {
            return None;
        }
        if matches!(sa, Shape::Bottom) || matches!(sb, Shape::Bottom) {
            return Some(Shape::Bottom);
        }
        if let (Shape::Int(Some(ba)), Shape::Int(Some(bb))) = (&sa, &sb) {
            if let Some(res) = op(*ba, *bb) {
                return Some(Shape::Int(Some(res)));
            }
        }
        if env.partial_key_free {
            return Some(Shape::Int(None));
        }
        None
    }
}
