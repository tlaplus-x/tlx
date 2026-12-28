//! Sound forward-domain discharge: prove that an inductively inferred variable
//! [`Shape`] (over-approximation of all reachable values of `v`) is contained in
//! a closed, variable-free TLA+ set expression `D` (`v \in D` or `v \subseteq D`).
//!
//! Because `var_shapes[v]` over-approximates concrete reachable values, this
//! prover strictly under-approximates the set `D` (failing closed on filters,
//! non-exact domains, or unprovable bounds) so it can never discharge a falsifiable
//! `TypeOK` conjunct.

use std::collections::BTreeSet;
use std::sync::Arc;

use tlx_front::cfg::CfgValue;

use super::super::{ConstInfo, Shape, TotalityChecker};
use super::peel_singleton_connectives;
use crate::{builtins::Builtin as B, hir::*};

const MAX_PROVE_DEPTH: usize = 32;

impl TotalityChecker<'_> {
    /// Prove that every value inhabiting `self.var_shapes[v]` satisfies `v \in dom_expr`
    /// (when `!is_subset`) or `v \subseteq dom_expr` (when `is_subset`).
    ///
    /// Caller must separately verify that `dom_expr` is variable-free and the
    /// whole membership/subset formula is strictly total.
    pub(crate) fn prove_var_domain_membership(&self, v: VarId, is_subset: bool, dom_expr: &Expr) -> bool {
        let Some(var_shape) = self.var_shapes.get(v.idx()) else { return false };
        if is_subset {
            self.shape_proves_subset_of(var_shape, dom_expr, 0)
        } else {
            self.shape_proves_in_set(var_shape, dom_expr, 0)
        }
    }

    fn shape_proves_subset_of(&self, s: &Shape, dom_expr: &Expr, depth: usize) -> bool {
        if depth >= MAX_PROVE_DEPTH {
            return false;
        }
        match s {
            Shape::Bottom => true,
            Shape::Union(ms) => ms.iter().all(|m| self.shape_proves_subset_of(m, dom_expr, depth + 1)),
            Shape::Set { elem, .. } => self.shape_proves_in_set(elem, dom_expr, depth + 1),
            _ => false,
        }
    }

    fn shape_proves_in_set(&self, s: &Shape, dom_expr: &Expr, depth: usize) -> bool {
        if depth >= MAX_PROVE_DEPTH {
            return false;
        }
        match s {
            Shape::Bottom => return true,
            Shape::Union(ms) => return ms.iter().all(|m| self.shape_proves_in_set(m, dom_expr, depth + 1)),
            _ => {}
        }
        let d = peel_singleton_connectives(dom_expr);
        match &*d.kind {
            ExprKind::Builtin { op: B::Boolean, args } if args.is_empty() => matches!(s, Shape::Bool),
            ExprKind::Builtin { op: B::Int, args } if args.is_empty() => matches!(s, Shape::Int(_)),
            ExprKind::Builtin { op: B::Nat, args } if args.is_empty() => {
                matches!(s, Shape::Int(Some((lo, _))) if *lo >= 0)
            }
            ExprKind::Builtin { op: B::StringSet, args } if args.is_empty() => matches!(s, Shape::Str { .. }),
            ExprKind::Builtin { op: B::DotDot, args } if args.len() == 2 => {
                let (Some(lo), Some(hi)) = (self.closed_const_i32(&args[0]), self.closed_const_i32(&args[1])) else {
                    return false;
                };
                if lo > hi {
                    return false;
                }
                matches!(s, Shape::Int(Some((a, b))) if *a >= lo && *b <= hi)
            }
            ExprKind::Builtin { op: B::Cup, args } if args.len() == 2 => {
                self.shape_proves_in_set(s, &args[0], depth + 1) || self.shape_proves_in_set(s, &args[1], depth + 1)
            }
            ExprKind::Builtin { op: B::Subset, args } if args.len() == 1 => self.shape_proves_subset_of(s, &args[0], depth + 1),
            ExprKind::Builtin { op: B::Seq, args } if args.len() == 1 => match s {
                Shape::Seq { elem, .. } => self.shape_proves_in_set(elem, &args[0], depth + 1),
                Shape::Tuple(ts) => ts.iter().all(|t| self.shape_proves_in_set(t, &args[0], depth + 1)),
                _ => false,
            },
            ExprKind::Builtin { op: B::Times, args } => match s {
                Shape::Tuple(ts) if ts.len() == args.len() => ts.iter().zip(args).all(|(t, a)| self.shape_proves_in_set(t, a, depth + 1)),
                _ => false,
            },
            ExprKind::RecordSet(rfields) => match s {
                Shape::Record(sfields) if sfields.len() == rfields.len() => {
                    rfields.iter().all(|(f, fdom)| sfields.get(f).is_some_and(|fs| self.shape_proves_in_set(fs, fdom, depth + 1)))
                }
                _ => false,
            },
            ExprKind::FnSet { domain, range } => match s {
                Shape::Func { dom, exact_dom: true, range: sran, .. } => {
                    self.exact_domain_matches(dom, domain, depth + 1) && self.shape_proves_in_set(sran, range, depth + 1)
                }
                _ => false,
            },
            ExprKind::SetEnum(elems) => self.shape_in_closed_set_enum(s, elems),
            ExprKind::Const(cid) => match self.consts.get(cid) {
                Some(ConstInfo::Value(CfgValue::Set(elems))) => self.shape_in_cfg_set(s, elems),
                _ => false,
            },
            _ => false,
        }
    }

    fn closed_const_i32(&self, e: &Expr) -> Option<i32> {
        match &*peel_singleton_connectives(e).kind {
            ExprKind::Num(n) => i32::try_from(*n).ok(),
            ExprKind::Builtin { op: B::Neg, args } if args.len() == 1 => self.closed_const_i32(&args[0])?.checked_neg(),
            ExprKind::Const(cid) => match self.consts.get(cid) {
                Some(ConstInfo::Value(CfgValue::Int(n))) => i32::try_from(*n).ok(),
                _ => None,
            },
            _ => None,
        }
    }

    fn shape_in_closed_set_enum(&self, s: &Shape, elems: &[Expr]) -> bool {
        match s {
            Shape::Bool => {
                let mut has_t = false;
                let mut has_f = false;
                for e in elems {
                    match &*peel_singleton_connectives(e).kind {
                        ExprKind::Bool(true) => has_t = true,
                        ExprKind::Bool(false) => has_f = true,
                        _ => {}
                    }
                }
                has_t && has_f
            }
            Shape::Int(Some((lo, hi))) => {
                if hi.saturating_sub(*lo) > 64 {
                    return false;
                }
                let set: BTreeSet<i32> = elems.iter().filter_map(|e| self.closed_const_i32(e)).collect();
                (*lo..=*hi).all(|k| set.contains(&k))
            }
            Shape::Str { groups: 0, unmoved: Some(ls) } => {
                let set: BTreeSet<Arc<str>> = elems
                    .iter()
                    .filter_map(|e| match &*peel_singleton_connectives(e).kind {
                        ExprKind::Str(st) => Some(st.clone()),
                        ExprKind::Const(cid) => match self.consts.get(cid) {
                            Some(ConstInfo::Value(CfgValue::Str(st))) => Some(Arc::from(st.as_str())),
                            _ => None,
                        },
                        _ => None,
                    })
                    .collect();
                ls.iter().all(|l| set.contains(l))
            }
            Shape::Model { groups: 0, unmoved: Some(ms), .. } => {
                let set: BTreeSet<Arc<str>> = elems
                    .iter()
                    .filter_map(|e| match &*peel_singleton_connectives(e).kind {
                        ExprKind::CfgLiteral(v) => match &**v {
                            CfgValue::ModelValue(m) => Some(Arc::from(m.as_str())),
                            _ => None,
                        },
                        ExprKind::Const(cid) => match self.consts.get(cid) {
                            Some(ConstInfo::Value(CfgValue::ModelValue(m))) => Some(Arc::from(m.as_str())),
                            _ => None,
                        },
                        _ => None,
                    })
                    .collect();
                ms.iter().all(|m| set.contains(m))
            }
            _ => false,
        }
    }

    fn shape_in_cfg_set(&self, s: &Shape, elems: &[CfgValue]) -> bool {
        match s {
            Shape::Bool => {
                elems.iter().any(|v| matches!(v, CfgValue::Bool(true))) && elems.iter().any(|v| matches!(v, CfgValue::Bool(false)))
            }
            Shape::Int(Some((lo, hi))) => {
                if hi.saturating_sub(*lo) > 64 {
                    return false;
                }
                let set: BTreeSet<i32> = elems
                    .iter()
                    .filter_map(|v| match v {
                        CfgValue::Int(n) => i32::try_from(*n).ok(),
                        _ => None,
                    })
                    .collect();
                (*lo..=*hi).all(|k| set.contains(&k))
            }
            Shape::Str { groups: 0, unmoved: Some(ls) } => {
                let set: BTreeSet<&str> = elems
                    .iter()
                    .filter_map(|v| match v {
                        CfgValue::Str(st) => Some(st.as_str()),
                        _ => None,
                    })
                    .collect();
                ls.iter().all(|l| set.contains(&**l))
            }
            Shape::Model { groups: 0, unmoved: Some(ms), .. } => {
                let set: BTreeSet<&str> = elems
                    .iter()
                    .filter_map(|v| match v {
                        CfgValue::ModelValue(m) => Some(m.as_str()),
                        _ => None,
                    })
                    .collect();
                ms.iter().all(|m| set.contains(&**m))
            }
            _ => false,
        }
    }

    /// True iff `dom_shape` is proven to represent the EXACT set `dom_expr`
    /// (needed for `v \in [Dom -> Ran]` where TLA+ requires `DOMAIN v = Dom`).
    fn exact_domain_matches(&self, dom_shape: &Shape, dom_expr: &Expr, depth: usize) -> bool {
        if depth >= MAX_PROVE_DEPTH {
            return false;
        }
        let d = peel_singleton_connectives(dom_expr);
        match &*d.kind {
            ExprKind::Builtin { op: B::Boolean, args } if args.is_empty() => matches!(dom_shape, Shape::Bool),
            ExprKind::Builtin { op: B::DotDot, args } if args.len() == 2 => {
                let (Some(lo), Some(hi)) = (self.closed_const_i32(&args[0]), self.closed_const_i32(&args[1])) else {
                    return false;
                };
                lo <= hi && matches!(dom_shape, Shape::Int(Some((a, b))) if *a == lo && *b == hi)
            }
            ExprKind::SetEnum(elems) => match dom_shape {
                Shape::Str { groups: 0, unmoved: Some(ls) } => {
                    let Some(set) = elems
                        .iter()
                        .map(|e| match &*peel_singleton_connectives(e).kind {
                            ExprKind::Str(st) => Some(st.clone()),
                            ExprKind::Const(cid) => match self.consts.get(cid) {
                                Some(ConstInfo::Value(CfgValue::Str(st))) => Some(Arc::from(st.as_str())),
                                _ => None,
                            },
                            _ => None,
                        })
                        .collect::<Option<BTreeSet<Arc<str>>>>()
                    else {
                        return false;
                    };
                    **ls == set
                }
                Shape::Model { groups: 0, unmoved: Some(ms), .. } => {
                    let Some(set) = elems
                        .iter()
                        .map(|e| match &*peel_singleton_connectives(e).kind {
                            ExprKind::CfgLiteral(v) => match &**v {
                                CfgValue::ModelValue(m) => Some(Arc::from(m.as_str())),
                                _ => None,
                            },
                            ExprKind::Const(cid) => match self.consts.get(cid) {
                                Some(ConstInfo::Value(CfgValue::ModelValue(m))) => Some(Arc::from(m.as_str())),
                                _ => None,
                            },
                            _ => None,
                        })
                        .collect::<Option<BTreeSet<Arc<str>>>>()
                    else {
                        return false;
                    };
                    **ms == set
                }
                _ => false,
            },
            ExprKind::Const(cid) => match self.consts.get(cid) {
                Some(ConstInfo::Value(CfgValue::Set(elems))) => match dom_shape {
                    Shape::Str { groups: 0, unmoved: Some(ls) } => {
                        let Some(set) = elems
                            .iter()
                            .map(|v| match v {
                                CfgValue::Str(st) => Some(Arc::from(st.as_str())),
                                _ => None,
                            })
                            .collect::<Option<BTreeSet<Arc<str>>>>()
                        else {
                            return false;
                        };
                        **ls == set
                    }
                    Shape::Model { groups: 0, unmoved: Some(ms), .. } => {
                        let Some(set) = elems
                            .iter()
                            .map(|v| match v {
                                CfgValue::ModelValue(m) => Some(Arc::from(m.as_str())),
                                _ => None,
                            })
                            .collect::<Option<BTreeSet<Arc<str>>>>()
                        else {
                            return false;
                        };
                        **ms == set
                    }
                    _ => false,
                },
                _ => false,
            },
            _ => false,
        }
    }
}
