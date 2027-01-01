//! Exact Rust mirror of `EquivSymCertificate.lean` (`checkModelSorts`),
//! `SubgroupSymCertificate.lean` (`checkSubgroupModelSorts`), and
//! `TemporalSymCertificate.lean` (`checkTemporalModelSorts`).
//!
//! Validates every emitted `SymGroupKind::Int` model's lowered Lean IR right
//! before emitting `theorem sorts_valid : ... = true := by decide`, so it is
//! structurally impossible to emit a certificate whose `sorts_valid` theorem
//! evaluates to `false` in Lean 4 (`CODE-06`, `CODE-08`).

mod eval;

use std::collections::BTreeMap;

use super::const_eval::ConstVal;
use super::ir::{ExprId, FormId, RuleIr, SetPredId};
use super::lower::LowerCtx;
use super::output::SafetyFormIds;
use super::{AtomKey, GroupInfo, GroupMask};
use crate::optimize::phase::{ScalarsetLayout, SymGroupKind};

#[derive(Clone, Debug, PartialEq, Eq)]
pub(in crate::optimize::phase) enum SortTy {
    Bot,
    Atom,
    AtomLit(usize),
    Key(usize),
    Set(Box<SortTy>),
    Seq(Box<SortTy>),
    Tup(Vec<SortTy>),
    Record(Vec<(usize, SortTy)>),
    Fn(Box<SortTy>, Box<SortTy>),
    AnyKeyFree,
    Top,
}

impl SortTy {
    pub(in crate::optimize::phase) fn from_layout(layout: &ScalarsetLayout, ctx: &mut LowerCtx<'_>) -> Option<Self> {
        match layout {
            ScalarsetLayout::Plain => Some(Self::AnyKeyFree),
            ScalarsetLayout::IntKey(gi) => Some(Self::Key(usize::from(*gi))),
            ScalarsetLayout::Set(e) => Some(Self::Set(Box::new(Self::from_layout(e, ctx)?))),
            ScalarsetLayout::Seq(e) => Some(Self::Seq(Box::new(Self::from_layout(e, ctx)?))),
            ScalarsetLayout::Tuple(ts) => {
                let parts = ts.iter().map(|t| Self::from_layout(t, ctx)).collect::<Option<Vec<_>>>()?;
                Some(Self::Tup(parts))
            }
            ScalarsetLayout::Record(fs) => {
                let mut parts = Vec::with_capacity(fs.len());
                for (k, v) in fs {
                    let fid = ctx.atom_id_of(AtomKey::Str(k.clone()));
                    parts.push((fid, Self::from_layout(v, ctx)?));
                }
                Some(Self::Record(parts))
            }
            ScalarsetLayout::Func { dom, range } => {
                Some(Self::Fn(Box::new(Self::from_layout(dom, ctx)?), Box::new(Self::from_layout(range, ctx)?)))
            }
            ScalarsetLayout::Union(_) => None,
        }
    }

    pub(in crate::optimize::phase) fn to_lean(&self) -> String {
        match self {
            Self::Bot => "SortTy.bot".to_string(),
            Self::Atom => "SortTy.atom".to_string(),
            Self::AtomLit(id) => format!("(SortTy.atomLit {id})"),
            Self::Key(gi) => format!("(SortTy.key ⟨{gi}, by decide⟩)"),
            Self::Set(e) => format!("(SortTy.set {})", e.to_lean()),
            Self::Seq(e) => format!("(SortTy.seq {})", e.to_lean()),
            Self::Tup(ts) => {
                let parts: Vec<String> = ts.iter().map(Self::to_lean).collect();
                format!("(SortTy.tup [{}])", parts.join(", "))
            }
            Self::Record(fs) => {
                let parts: Vec<String> = fs.iter().map(|(fid, v)| format!("({fid}, {})", v.to_lean())).collect();
                format!("(SortTy.record [{}])", parts.join(", "))
            }
            Self::Fn(dom, range) => format!("(SortTy.fn {} {})", dom.to_lean(), range.to_lean()),
            Self::AnyKeyFree => "SortTy.anyKeyFree".to_string(),
            Self::Top => "SortTy.top".to_string(),
        }
    }

    pub(super) fn depth(&self) -> usize {
        match self {
            Self::Set(e) | Self::Seq(e) => 1 + e.depth(),
            Self::Tup(xs) => 1 + xs.iter().map(Self::depth).max().unwrap_or(0),
            Self::Record(fs) => 1 + fs.iter().map(|(_, v)| v.depth()).max().unwrap_or(0),
            Self::Fn(a, b) => 1 + a.depth().max(b.depth()),
            Self::Bot | Self::Atom | Self::AtomLit(_) | Self::Key(_) | Self::AnyKeyFree | Self::Top => 0,
        }
    }

    pub(in crate::optimize::phase) fn is_top(&self) -> bool {
        matches!(self, Self::Top)
    }
}

pub(super) fn rec_lookup(fs: &[(usize, SortTy)], target: usize) -> Option<&SortTy> {
    fs.iter().find(|(k, _)| *k == target).map(|(_, v)| v)
}

pub(super) fn sort_non_int_key(group_is_int: &[bool], ty: &SortTy) -> bool {
    match ty {
        SortTy::Bot | SortTy::Atom | SortTy::AtomLit(_) | SortTy::AnyKeyFree => true,
        SortTy::Top => false,
        SortTy::Key(g) => !group_is_int.get(*g).copied().unwrap_or(true),
        SortTy::Set(e) | SortTy::Seq(e) => sort_non_int_key(group_is_int, e),
        SortTy::Tup(xs) => xs.iter().all(|x| sort_non_int_key(group_is_int, x)),
        SortTy::Record(fs) => fs.iter().all(|(_, x)| sort_non_int_key(group_is_int, x)),
        SortTy::Fn(dom, ran) => sort_non_int_key(group_is_int, dom) && sort_non_int_key(group_is_int, ran),
    }
}

pub(super) fn sort_non_int_key_fields(group_is_int: &[bool], fs: &[(usize, SortTy)]) -> bool {
    fs.iter().all(|(_, v)| sort_non_int_key(group_is_int, v))
}

pub(in crate::optimize::phase) fn group_mask_sort(group_is_int: &[bool], mask: GroupMask) -> SortTy {
    let gs: Vec<usize> = (0..group_is_int.len()).filter(|&g| (mask & (1u16 << g)) != 0).collect();
    match gs.as_slice() {
        [] => SortTy::Bot,
        [g] => SortTy::Key(*g),
        _ => {
            if gs.iter().any(|&g| group_is_int[g]) {
                SortTy::Top
            } else {
                SortTy::AnyKeyFree
            }
        }
    }
}

pub(in crate::optimize::phase) fn sort_join(group_is_int: &[bool], a: &SortTy, b: &SortTy) -> SortTy {
    sort_join_aux(group_is_int, a.depth().max(b.depth()) + 2, a, b)
}

fn sort_join_fn_record(group_is_int: &[bool], n: usize, dm: &SortTy, rn: &SortTy, fs: &[(usize, SortTy)]) -> SortTy {
    if !sort_non_int_key(group_is_int, dm) {
        return SortTy::Top;
    }
    let dm_p = sort_join_aux(group_is_int, n, dm, &SortTy::Atom);
    let r_p = fs.iter().fold(rn.clone(), |acc, (_, v)| sort_join_aux(group_is_int, n, &acc, v));
    if dm_p.is_top() || r_p.is_top() {
        SortTy::Top
    } else {
        SortTy::Fn(Box::new(dm_p), Box::new(r_p))
    }
}

fn sort_join_fn_seq(group_is_int: &[bool], n: usize, dm: &SortTy, rn: &SortTy, e: &SortTy) -> SortTy {
    if !sort_non_int_key(group_is_int, dm) {
        return SortTy::Top;
    }
    let dm_p = sort_join_aux(group_is_int, n, dm, &SortTy::Atom);
    let r_p = sort_join_aux(group_is_int, n, rn, e);
    if dm_p.is_top() || r_p.is_top() {
        SortTy::Top
    } else {
        SortTy::Fn(Box::new(dm_p), Box::new(r_p))
    }
}

fn sort_join_fn_tup(group_is_int: &[bool], n: usize, dm: &SortTy, rn: &SortTy, ts: &[SortTy]) -> SortTy {
    if ts.is_empty() {
        return SortTy::Fn(Box::new(dm.clone()), Box::new(rn.clone()));
    }
    if !sort_non_int_key(group_is_int, dm) {
        return SortTy::Top;
    }
    let dm_p = sort_join_aux(group_is_int, n, dm, &SortTy::Atom);
    let r_p = ts.iter().fold(rn.clone(), |acc, t| sort_join_aux(group_is_int, n, &acc, t));
    if dm_p.is_top() || r_p.is_top() {
        SortTy::Top
    } else {
        SortTy::Fn(Box::new(dm_p), Box::new(r_p))
    }
}

fn sort_join_aux(group_is_int: &[bool], fuel: usize, a: &SortTy, b: &SortTy) -> SortTy {
    if fuel == 0 {
        return SortTy::Top;
    }
    let n = fuel - 1;
    match (a, b) {
        (SortTy::Bot, x) | (x, SortTy::Bot) => x.clone(),
        (SortTy::Top, _) | (_, SortTy::Top) => SortTy::Top,
        (SortTy::AtomLit(x), SortTy::AtomLit(y)) => {
            if x == y {
                SortTy::AtomLit(*x)
            } else {
                SortTy::Atom
            }
        }
        (SortTy::Atom, SortTy::Atom) | (SortTy::Atom, SortTy::AtomLit(_)) | (SortTy::AtomLit(_), SortTy::Atom) => SortTy::Atom,
        (SortTy::Key(g1), SortTy::Key(g2)) => {
            if g1 == g2 {
                SortTy::Key(*g1)
            } else if group_is_int.get(*g1).copied().unwrap_or(true) || group_is_int.get(*g2).copied().unwrap_or(true) {
                SortTy::Top
            } else {
                SortTy::AnyKeyFree
            }
        }
        (SortTy::Key(g), x) | (x, SortTy::Key(g)) => {
            if group_is_int.get(*g).copied().unwrap_or(true) {
                SortTy::Top
            } else if sort_non_int_key(group_is_int, x) {
                SortTy::AnyKeyFree
            } else {
                SortTy::Top
            }
        }
        (SortTy::Set(x), SortTy::Set(y)) => {
            let e = sort_join_aux(group_is_int, n, x, y);
            if e.is_top() {
                SortTy::Top
            } else {
                SortTy::Set(Box::new(e))
            }
        }
        (SortTy::Seq(x), SortTy::Seq(y)) => {
            let e = sort_join_aux(group_is_int, n, x, y);
            if e.is_top() {
                SortTy::Top
            } else {
                SortTy::Seq(Box::new(e))
            }
        }
        (SortTy::Tup(xs), SortTy::Tup(ys)) => {
            if xs.len() == ys.len() {
                let joined: Vec<SortTy> = xs.iter().zip(ys).map(|(x, y)| sort_join_aux(group_is_int, n, x, y)).collect();
                if joined.iter().any(SortTy::is_top) {
                    SortTy::Top
                } else {
                    SortTy::Tup(joined)
                }
            } else {
                let e = xs.iter().chain(ys.iter()).fold(SortTy::Bot, |acc, t| sort_join_aux(group_is_int, n, &acc, t));
                if e.is_top() {
                    SortTy::Top
                } else {
                    SortTy::Seq(Box::new(e))
                }
            }
        }
        (SortTy::Seq(x), SortTy::Tup(xs)) | (SortTy::Tup(xs), SortTy::Seq(x)) => {
            let e = xs.iter().fold((**x).clone(), |acc, t| sort_join_aux(group_is_int, n, &acc, t));
            if e.is_top() {
                SortTy::Top
            } else {
                SortTy::Seq(Box::new(e))
            }
        }
        (SortTy::Record(r1), SortTy::Record(r2)) => {
            if r1.len() == r2.len() && r1.iter().all(|(k, _)| rec_lookup(r2, *k).is_some()) {
                let joined: Vec<(usize, SortTy)> = r1
                    .iter()
                    .map(|(k, v1)| match rec_lookup(r2, *k) {
                        Some(v2) => (*k, sort_join_aux(group_is_int, n, v1, v2)),
                        None => (*k, SortTy::Top),
                    })
                    .collect();
                if joined.iter().any(|(_, v)| v.is_top()) {
                    SortTy::Top
                } else {
                    SortTy::Record(joined)
                }
            } else if sort_non_int_key_fields(group_is_int, r1) && sort_non_int_key_fields(group_is_int, r2) {
                SortTy::AnyKeyFree
            } else {
                SortTy::Top
            }
        }
        (SortTy::Fn(d1, r1), SortTy::Fn(d2, r2)) => {
            let dm = sort_join_aux(group_is_int, n, d1, d2);
            let rn = sort_join_aux(group_is_int, n, r1, r2);
            if dm.is_top() || rn.is_top() {
                SortTy::Top
            } else {
                SortTy::Fn(Box::new(dm), Box::new(rn))
            }
        }
        (SortTy::Fn(dm, rn), SortTy::Record(fs)) | (SortTy::Record(fs), SortTy::Fn(dm, rn)) => {
            sort_join_fn_record(group_is_int, n, dm, rn, fs)
        }
        (SortTy::Fn(dm, rn), SortTy::Seq(e)) | (SortTy::Seq(e), SortTy::Fn(dm, rn)) => sort_join_fn_seq(group_is_int, n, dm, rn, e),
        (SortTy::Fn(dm, rn), SortTy::Tup(ts)) | (SortTy::Tup(ts), SortTy::Fn(dm, rn)) => sort_join_fn_tup(group_is_int, n, dm, rn, ts),
        _ => {
            if sort_non_int_key(group_is_int, a) && sort_non_int_key(group_is_int, b) {
                SortTy::AnyKeyFree
            } else {
                SortTy::Top
            }
        }
    }
}

pub(in crate::optimize::phase) fn sort_compatible(group_is_int: &[bool], a: &SortTy, b: &SortTy) -> bool {
    sort_compatible_aux(group_is_int, a.depth().max(b.depth()) + 2, a, b)
}

fn sort_compatible_aux(group_is_int: &[bool], fuel: usize, a: &SortTy, b: &SortTy) -> bool {
    if fuel == 0 {
        return false;
    }
    let n = fuel - 1;
    match (a, b) {
        (SortTy::Top, _) | (_, SortTy::Top) => false,
        (SortTy::Bot, _) | (_, SortTy::Bot) => true,
        (SortTy::Key(g1), SortTy::Key(g2)) => {
            g1 == g2 || !(group_is_int.get(*g1).copied().unwrap_or(true) || group_is_int.get(*g2).copied().unwrap_or(true))
        }
        (SortTy::Key(g), x) | (x, SortTy::Key(g)) => !group_is_int.get(*g).copied().unwrap_or(true) && sort_non_int_key(group_is_int, x),
        (SortTy::Atom, x) | (x, SortTy::Atom) => sort_non_int_key(group_is_int, x),
        (SortTy::AtomLit(_), x) | (x, SortTy::AtomLit(_)) => sort_non_int_key(group_is_int, x),
        (SortTy::AnyKeyFree, x) | (x, SortTy::AnyKeyFree) => sort_non_int_key(group_is_int, x),
        (SortTy::Set(x), SortTy::Set(y)) | (SortTy::Seq(x), SortTy::Seq(y)) => sort_compatible_aux(group_is_int, n, x, y),
        (SortTy::Tup(xs), SortTy::Tup(ys)) => {
            xs.len() != ys.len() || xs.iter().zip(ys).all(|(x, y)| sort_compatible_aux(group_is_int, n, x, y))
        }
        (SortTy::Seq(x), SortTy::Tup(xs)) | (SortTy::Tup(xs), SortTy::Seq(x)) => {
            xs.iter().all(|t| sort_compatible_aux(group_is_int, n, x, t))
        }
        (SortTy::Record(r1), SortTy::Record(r2)) => {
            r1.len() != r2.len()
                || r1.iter().all(|(k, v1)| match rec_lookup(r2, *k) {
                    Some(v2) => sort_compatible_aux(group_is_int, n, v1, v2),
                    None => true,
                })
        }
        (SortTy::Fn(d1, r1), SortTy::Fn(d2, r2)) => {
            sort_compatible_aux(group_is_int, n, d1, d2) && sort_compatible_aux(group_is_int, n, r1, r2)
        }
        (SortTy::Fn(dm, rn), SortTy::Seq(e)) | (SortTy::Seq(e), SortTy::Fn(dm, rn)) => {
            sort_non_int_key(group_is_int, dm) && sort_compatible_aux(group_is_int, n, rn, e)
        }
        (SortTy::Fn(dm, rn), SortTy::Tup(ts)) | (SortTy::Tup(ts), SortTy::Fn(dm, rn)) => {
            ts.is_empty() || (sort_non_int_key(group_is_int, dm) && ts.iter().all(|t| sort_compatible_aux(group_is_int, n, rn, t)))
        }
        (SortTy::Fn(dm, rn), SortTy::Record(fs)) | (SortTy::Record(fs), SortTy::Fn(dm, rn)) => {
            sort_non_int_key(group_is_int, dm) && fs.iter().all(|(_, v)| sort_compatible_aux(group_is_int, n, rn, v))
        }
        (SortTy::Tup(xs), SortTy::Record(_)) | (SortTy::Record(_), SortTy::Tup(xs)) if xs.is_empty() => true,
        _ => false,
    }
}

pub(super) fn sort_set_elem(ty: &SortTy) -> Option<SortTy> {
    match ty {
        SortTy::Set(e) => Some((**e).clone()),
        SortTy::Bot => Some(SortTy::Bot),
        SortTy::AnyKeyFree => Some(SortTy::AnyKeyFree),
        _ => None,
    }
}

pub(super) fn sort_seq_elem(group_is_int: &[bool], ty: &SortTy) -> Option<SortTy> {
    match ty {
        SortTy::Seq(e) => Some((**e).clone()),
        SortTy::Tup(xs) => {
            let e = xs.iter().fold(SortTy::Bot, |acc, x| sort_join(group_is_int, &acc, x));
            (!e.is_top()).then_some(e)
        }
        SortTy::Bot => Some(SortTy::Bot),
        SortTy::AnyKeyFree => Some(SortTy::AnyKeyFree),
        _ => None,
    }
}

pub(super) fn sort_fn_dom_ran(group_is_int: &[bool], ty: &SortTy) -> Option<(SortTy, SortTy)> {
    match ty {
        SortTy::Fn(dm, rn) => Some(((**dm).clone(), (**rn).clone())),
        SortTy::Seq(e) => Some((SortTy::Atom, (**e).clone())),
        SortTy::Tup(xs) => {
            let dm = if xs.is_empty() { SortTy::Bot } else { SortTy::Atom };
            let rn = xs.iter().fold(SortTy::Bot, |acc, x| sort_join(group_is_int, &acc, x));
            Some((dm, rn))
        }
        SortTy::Record(fs) => {
            let rn = fs.iter().fold(SortTy::Bot, |acc, (_, v)| sort_join(group_is_int, &acc, v));
            Some((SortTy::Atom, rn))
        }
        SortTy::Bot => Some((SortTy::Bot, SortTy::Bot)),
        SortTy::AnyKeyFree => Some((SortTy::AnyKeyFree, SortTy::AnyKeyFree)),
        _ => None,
    }
}

pub(super) fn sort_tuple_except(group_is_int: &[bool], idx: usize, vt: &SortTy, xs: &[SortTy]) -> Option<Vec<SortTy>> {
    if idx >= xs.len() {
        return None;
    }
    let u = sort_join(group_is_int, &xs[idx], vt);
    if u.is_top() {
        return None;
    }
    let mut out = xs.to_vec();
    out[idx] = u;
    Some(out)
}

pub(super) fn sort_fn_app(group_is_int: &[bool], atom_pos: &impl Fn(usize) -> Option<usize>, ft: &SortTy, argt: &SortTy) -> SortTy {
    if ft.is_top() || argt.is_top() {
        return SortTy::Top;
    }
    match ft {
        SortTy::Bot => SortTy::Bot,
        SortTy::AnyKeyFree => {
            if sort_non_int_key(group_is_int, argt) {
                SortTy::AnyKeyFree
            } else {
                SortTy::Top
            }
        }
        SortTy::Fn(dm, rn) => {
            if sort_compatible(group_is_int, dm, argt) {
                (**rn).clone()
            } else {
                SortTy::Top
            }
        }
        SortTy::Seq(e) => {
            if sort_non_int_key(group_is_int, argt) {
                (**e).clone()
            } else {
                SortTy::Top
            }
        }
        SortTy::Tup(xs) => match argt {
            SortTy::AtomLit(fid) => match atom_pos(*fid) {
                Some(idx) if idx >= 1 && idx <= xs.len() => xs[idx - 1].clone(),
                _ => SortTy::Top,
            },
            _ => {
                if sort_non_int_key(group_is_int, argt) {
                    xs.iter().fold(SortTy::Bot, |acc, x| sort_join(group_is_int, &acc, x))
                } else {
                    SortTy::Top
                }
            }
        },
        SortTy::Record(fs) => match argt {
            SortTy::AtomLit(fid) => rec_lookup(fs, *fid).cloned().unwrap_or(SortTy::Top),
            _ => {
                if sort_non_int_key(group_is_int, argt) {
                    fs.iter().fold(SortTy::Bot, |acc, (_, v)| sort_join(group_is_int, &acc, v))
                } else {
                    SortTy::Top
                }
            }
        },
        _ => SortTy::Top,
    }
}

pub(super) fn sort_except(
    group_is_int: &[bool],
    atom_pos: &impl Fn(usize) -> Option<usize>,
    bt: &SortTy,
    kt: &SortTy,
    vt: &SortTy,
) -> SortTy {
    if bt.is_top() || kt.is_top() || vt.is_top() {
        return SortTy::Top;
    }
    match bt {
        SortTy::Bot => SortTy::Bot,
        SortTy::AnyKeyFree => {
            if sort_non_int_key(group_is_int, kt) && sort_non_int_key(group_is_int, vt) {
                SortTy::AnyKeyFree
            } else {
                SortTy::Top
            }
        }
        SortTy::Fn(dm, rn) => {
            if sort_compatible(group_is_int, dm, kt) {
                let r_p = sort_join(group_is_int, rn, vt);
                if r_p.is_top() {
                    SortTy::Top
                } else {
                    SortTy::Fn(dm.clone(), Box::new(r_p))
                }
            } else {
                SortTy::Top
            }
        }
        SortTy::Seq(e) => {
            if sort_non_int_key(group_is_int, kt) {
                let e_p = sort_join(group_is_int, e, vt);
                if e_p.is_top() {
                    SortTy::Top
                } else {
                    SortTy::Seq(Box::new(e_p))
                }
            } else {
                SortTy::Top
            }
        }
        SortTy::Tup(xs) => match kt {
            SortTy::AtomLit(fid) => match atom_pos(*fid) {
                Some(idx) if idx >= 1 => sort_tuple_except(group_is_int, idx - 1, vt, xs).map_or(SortTy::Top, SortTy::Tup),
                _ => SortTy::Top,
            },
            _ => {
                if sort_non_int_key(group_is_int, kt) {
                    let e_p = xs.iter().fold(vt.clone(), |acc, x| sort_join(group_is_int, &acc, x));
                    if e_p.is_top() {
                        SortTy::Top
                    } else {
                        SortTy::Seq(Box::new(e_p))
                    }
                } else {
                    SortTy::Top
                }
            }
        },
        SortTy::Record(fs) => match kt {
            SortTy::AtomLit(fid) => {
                if rec_lookup(fs, *fid).is_some() {
                    let updated: Vec<(usize, SortTy)> = fs
                        .iter()
                        .map(|(k, old)| if *k == *fid { (*k, sort_join(group_is_int, old, vt)) } else { (*k, old.clone()) })
                        .collect();
                    if updated.iter().any(|(_, v)| v.is_top()) {
                        SortTy::Top
                    } else {
                        SortTy::Record(updated)
                    }
                } else {
                    SortTy::Top
                }
            }
            _ => {
                if sort_non_int_key(group_is_int, kt) {
                    let updated: Vec<(usize, SortTy)> = fs.iter().map(|(k, old)| (*k, sort_join(group_is_int, old, vt))).collect();
                    if updated.iter().any(|(_, v)| v.is_top()) {
                        SortTy::Top
                    } else {
                        SortTy::Record(updated)
                    }
                } else {
                    SortTy::Top
                }
            }
        },
        _ => SortTy::Top,
    }
}

fn const_val_sort(group_is_int: &[bool], atom_ids: &BTreeMap<&AtomKey, usize>, c: &ConstVal) -> SortTy {
    match c {
        ConstVal::Atom(a) => atom_ids.get(a).map_or(SortTy::Top, |&id| SortTy::AtomLit(id)),
        ConstVal::Key(g, _) => SortTy::Key(*g),
        ConstVal::Seq(xs) => {
            let ts: Vec<SortTy> = xs.iter().map(|x| const_val_sort(group_is_int, atom_ids, x)).collect();
            if ts.iter().any(SortTy::is_top) {
                SortTy::Top
            } else {
                SortTy::Tup(ts)
            }
        }
        ConstVal::Set(xs) => {
            let e =
                xs.iter().map(|x| const_val_sort(group_is_int, atom_ids, x)).fold(SortTy::Bot, |acc, t| sort_join(group_is_int, &acc, &t));
            if e.is_top() {
                SortTy::Top
            } else {
                SortTy::Set(Box::new(e))
            }
        }
        ConstVal::Fn(ps) => {
            if ps.is_empty() {
                return SortTy::Fn(Box::new(SortTy::Bot), Box::new(SortTy::Bot));
            }
            let rec_fields: Option<Vec<(usize, SortTy)>> = ps
                .iter()
                .map(|(k, v)| match k {
                    ConstVal::Atom(a) => {
                        let fid = *atom_ids.get(a)?;
                        Some((fid, const_val_sort(group_is_int, atom_ids, v)))
                    }
                    _ => None,
                })
                .collect();
            if let Some(fs) = rec_fields {
                if fs.iter().any(|(_, v)| v.is_top()) {
                    SortTy::Top
                } else {
                    SortTy::Record(fs)
                }
            } else {
                // Mirror `constValPairsSort` right-to-left recursion order.
                let (dm, rn) = ps.iter().rev().fold((SortTy::Bot, SortTy::Bot), |(dm, rn), (k, v)| {
                    (
                        sort_join(group_is_int, &const_val_sort(group_is_int, atom_ids, k), &dm),
                        sort_join(group_is_int, &const_val_sort(group_is_int, atom_ids, v), &rn),
                    )
                });
                if dm.is_top() || rn.is_top() {
                    SortTy::Top
                } else {
                    SortTy::Fn(Box::new(dm), Box::new(rn))
                }
            }
        }
    }
}

fn build_sort_check_inputs(groups: &[GroupInfo], atoms: &[AtomKey], consts: Option<&[ConstVal]>) -> Option<(Vec<bool>, Vec<SortTy>)> {
    let group_is_int: Vec<bool> = groups.iter().map(|g| g.kind == SymGroupKind::Int).collect();
    let atom_ids: BTreeMap<&AtomKey, usize> = atoms.iter().enumerate().map(|(i, a)| (a, i)).collect();
    let const_sorts: Vec<SortTy> = match consts {
        Some(cs) => {
            let sorts: Vec<SortTy> = cs.iter().map(|c| const_val_sort(&group_is_int, &atom_ids, c)).collect();
            if sorts.iter().any(SortTy::is_top) {
                return None;
            }
            sorts
        }
        None => Vec::new(),
    };
    Some((group_is_int, const_sorts))
}

/// Validate a single `FormId` directly on the shared [`RuleIr`] arena under a
/// head-first De Bruijn local sort environment (matching Lean 4's
/// `checkFormSort`, where `env_head_first[0]` is `LocalVar(0)`).
pub(in crate::optimize::phase) fn check_form_sort(
    ir: &RuleIr,
    groups: &[GroupInfo],
    atoms: &[AtomKey],
    var_sorts: &[SortTy],
    consts: Option<&[ConstVal]>,
    env_head_first: &[SortTy],
    root: FormId,
) -> bool {
    let Some((group_is_int, const_sorts)) = build_sort_check_inputs(groups, atoms, consts) else {
        return false;
    };
    let ctx = eval::SortCheckCtx { ir, group_is_int: &group_is_int, atoms, var_sorts, const_sorts: &const_sorts };
    ctx.check_form_id_with_env(root, env_head_first)
}

/// Evaluate the `SortTy` of a single `ExprId` under a head-first De Bruijn
/// local sort environment (exact mirror of Lean 4's `checkExprSortRec`).
pub(in crate::optimize::phase) fn eval_expr_sort(
    ir: &RuleIr,
    groups: &[GroupInfo],
    atoms: &[AtomKey],
    var_sorts: &[SortTy],
    consts: Option<&[ConstVal]>,
    env_head_first: &[SortTy],
    root: ExprId,
) -> Option<SortTy> {
    let (group_is_int, const_sorts) = build_sort_check_inputs(groups, atoms, consts)?;
    let ctx = eval::SortCheckCtx { ir, group_is_int: &group_is_int, atoms, var_sorts, const_sorts: &const_sorts };
    ctx.eval_expr_id_with_env(root, env_head_first)
}

/// Evaluate the element `SortTy` of a single `SetPredId` under a head-first De
/// Bruijn local sort environment (exact mirror of Lean 4's `checkSetPredSortRec`).
pub(in crate::optimize::phase) fn eval_set_pred_sort(
    ir: &RuleIr,
    groups: &[GroupInfo],
    atoms: &[AtomKey],
    var_sorts: &[SortTy],
    consts: Option<&[ConstVal]>,
    env_head_first: &[SortTy],
    root: SetPredId,
) -> Option<SortTy> {
    let (group_is_int, const_sorts) = build_sort_check_inputs(groups, atoms, consts)?;
    let ctx = eval::SortCheckCtx { ir, group_is_int: &group_is_int, atoms, var_sorts, const_sorts: &const_sorts };
    ctx.eval_set_pred_id_with_env(root, env_head_first)
}

/// Validate a single `ExprId` directly on the shared [`RuleIr`] arena under a
/// head-first De Bruijn local sort environment (matching Lean 4's
/// `checkExprSortRec` returning `some ty` with `!ty.isTop`).
pub(in crate::optimize::phase) fn check_expr_sort(
    ir: &RuleIr,
    groups: &[GroupInfo],
    atoms: &[AtomKey],
    var_sorts: &[SortTy],
    consts: Option<&[ConstVal]>,
    env_head_first: &[SortTy],
    root: ExprId,
) -> bool {
    let Some((group_is_int, const_sorts)) = build_sort_check_inputs(groups, atoms, consts) else {
        return false;
    };
    let ctx = eval::SortCheckCtx { ir, group_is_int: &group_is_int, atoms, var_sorts, const_sorts: &const_sorts };
    ctx.check_expr_id_with_env(root, env_head_first)
}

/// Validate a single `SetPredId` directly on the shared [`RuleIr`] arena under a
/// head-first De Bruijn local sort environment (matching Lean 4's
/// `checkSetPredSortRec` returning `some ty` with `!ty.isTop`).
pub(in crate::optimize::phase) fn check_set_pred_sort(
    ir: &RuleIr,
    groups: &[GroupInfo],
    atoms: &[AtomKey],
    var_sorts: &[SortTy],
    consts: Option<&[ConstVal]>,
    env_head_first: &[SortTy],
    root: SetPredId,
) -> bool {
    let Some((group_is_int, const_sorts)) = build_sort_check_inputs(groups, atoms, consts) else {
        return false;
    };
    let ctx = eval::SortCheckCtx { ir, group_is_int: &group_is_int, atoms, var_sorts, const_sorts: &const_sorts };
    ctx.check_set_pred_id_with_env(root, env_head_first)
}

/// Validate `checkModelSorts` (or `checkSubgroupModelSorts` when `consts` is `Some`)
/// plus any additional temporal `FormId`s directly on the shared [`RuleIr`] arena
/// in exact lockstep with Lean 4.
pub(in crate::optimize::phase) fn check_model_sorts(
    ir: &RuleIr,
    groups: &[GroupInfo],
    atoms: &[AtomKey],
    var_sorts: &[SortTy],
    consts: Option<&[ConstVal]>,
    forms: &SafetyFormIds,
    extra_forms: &[FormId],
) -> bool {
    let Some((group_is_int, const_sorts)) = build_sort_check_inputs(groups, atoms, consts) else {
        return false;
    };
    let ctx = eval::SortCheckCtx { ir, group_is_int: &group_is_int, atoms, var_sorts, const_sorts: &const_sorts };
    let mut all_forms: Vec<FormId> = Vec::with_capacity(7 + extra_forms.len());
    all_forms.push(forms.init);
    all_forms.push(forms.next);
    all_forms.push(forms.obs);
    if forms.constrained {
        all_forms.push(forms.init_obs);
        all_forms.push(forms.constraint);
        all_forms.push(forms.action_constraint);
        all_forms.push(forms.action_obs);
    }
    all_forms.extend_from_slice(extra_forms);
    all_forms.into_iter().all(|id| ctx.check_form_id(id))
}

#[cfg(test)]
mod tests {
    use std::collections::{BTreeMap, BTreeSet};
    use std::sync::Arc;

    use super::super::ir::{RuleExpr, RuleForm, RuleSetPred, RuleVar};
    use super::*;

    fn int_group(keys: &[i32]) -> GroupInfo {
        let key_strs: Vec<Arc<str>> = keys.iter().map(|k| Arc::from(k.to_string())).collect();
        GroupInfo {
            kind: SymGroupKind::Int,
            key_set: key_strs.iter().cloned().collect(),
            keys: key_strs,
            int_keys: keys.to_vec(),
            int_key_set: keys.iter().copied().collect(),
            source_def: None,
        }
    }

    fn base_forms(ir: &mut RuleIr, init: FormId, next: FormId, obs: FormId) -> SafetyFormIds {
        let t = ir.push_form(RuleForm::Truth(true)).unwrap();
        SafetyFormIds { init, next, obs, init_obs: t, constraint: t, action_constraint: t, action_obs: t, constrained: false }
    }

    #[test]
    fn sort_check_rejects_int_key_violations_on_shared_ir() {
        let groups = [int_group(&[1, 2, 3])];
        let atoms = [AtomKey::Int(0), AtomKey::Int(1), AtomKey::Int(2)];
        let var_sorts = [SortTy::AnyKeyFree, SortTy::Key(0)];
        let mut ir = RuleIr::new();
        let v0 = ir.push_expr(RuleExpr::Var(RuleVar::State(0))).unwrap();
        let pv0 = ir.push_expr(RuleExpr::PrimeVar(RuleVar::State(0))).unwrap();
        let v1 = ir.push_expr(RuleExpr::Var(RuleVar::State(1))).unwrap();
        let pv1 = ir.push_expr(RuleExpr::PrimeVar(RuleVar::State(1))).unwrap();
        let a0 = ir.push_expr(RuleExpr::Atom(0)).unwrap();
        let a1 = ir.push_expr(RuleExpr::Atom(1)).unwrap();
        let a2 = ir.push_expr(RuleExpr::Atom(2)).unwrap();
        let g0 = ir.push_set_pred(RuleSetPred::Group(1)).unwrap();
        let f_flag0 = ir.push_form(RuleForm::Eq(v0, a0)).unwrap();
        let f_flag1 = ir.push_form(RuleForm::Eq(v0, a1)).unwrap();
        let f_mem1 = ir.push_form(RuleForm::Mem(v1, g0)).unwrap();
        let ok_init = ir.push_form(RuleForm::Conj(f_flag0, f_mem1)).unwrap();
        let f_u0 = ir.push_form(RuleForm::Eq(pv0, v0)).unwrap();
        let f_u1 = ir.push_form(RuleForm::Eq(pv1, v1)).unwrap();
        let ok_next = ir.push_form(RuleForm::Conj(f_u0, f_u1)).unwrap();

        // Valid ITE joining Key(0) with Key(0).
        let e_valid_ite = ir.push_expr(RuleExpr::Ite(f_flag1, v1, v1)).unwrap();
        let valid_ite = ir.push_form(RuleForm::Mem(e_valid_ite, g0)).unwrap();
        let forms_ok = base_forms(&mut ir, ok_init, ok_next, valid_ite);
        assert!(check_model_sorts(&ir, &groups, &atoms, &var_sorts, None, &forms_ok, &[]));

        // Invalid ITE joining AtomLit(0) with Key(0) -> Top.
        let e_bad_ite = ir.push_expr(RuleExpr::Ite(f_flag1, a0, v1)).unwrap();
        let bad_ite = ir.push_form(RuleForm::Mem(e_bad_ite, g0)).unwrap();
        let forms_bad_ite = base_forms(&mut ir, ok_init, ok_next, bad_ite);
        assert!(!check_model_sorts(&ir, &groups, &atoms, &var_sorts, None, &forms_bad_ite, &[]));

        // Invalid atomRel on Key(0) inside unreachable Form.ite branch.
        let f_rel = ir.push_form(RuleForm::AtomRel { id: 0, args: vec![v1, a2] }).unwrap();
        let f_true = ir.push_form(RuleForm::Truth(true)).unwrap();
        let bad_case = ir.push_form(RuleForm::Ite(f_flag1, f_rel, f_true)).unwrap();
        let forms_bad_case = base_forms(&mut ir, ok_init, ok_next, bad_case);
        assert!(!check_model_sorts(&ir, &groups, &atoms, &var_sorts, None, &forms_bad_case, &[]));

        // Invalid atomOp on Key(0) inside Form.impl consequent.
        let e_add = ir.push_expr(RuleExpr::AtomOp { id: 0, args: vec![v1, a1] }).unwrap();
        let f_eq2 = ir.push_form(RuleForm::Eq(e_add, a2)).unwrap();
        let bad_impl = ir.push_form(RuleForm::Impl(f_flag1, f_eq2)).unwrap();
        let forms_bad_impl = base_forms(&mut ir, ok_init, ok_next, bad_impl);
        assert!(!check_model_sorts(&ir, &groups, &atoms, &var_sorts, None, &forms_bad_impl, &[]));

        // Extra temporal form is checked as well.
        assert!(!check_model_sorts(&ir, &groups, &atoms, &var_sorts, None, &forms_ok, &[bad_case]));
    }

    #[test]
    fn sort_check_validates_subgroup_const_sorts() {
        let groups = [int_group(&[1, 2, 3])];
        let atoms = [AtomKey::Int(0), AtomKey::Int(1)];
        let var_sorts = [SortTy::Key(0)];
        let consts = [ConstVal::Fn(BTreeMap::from([(ConstVal::Key(0, 0), ConstVal::Key(0, 1))]))];
        let mut ir = RuleIr::new();
        let v0 = ir.push_expr(RuleExpr::Var(RuleVar::State(0))).unwrap();
        let pv0 = ir.push_expr(RuleExpr::PrimeVar(RuleVar::State(0))).unwrap();
        let c0 = ir.push_expr(RuleExpr::Var(RuleVar::Const(0))).unwrap();
        let app = ir.push_expr(RuleExpr::FnApp(c0, v0)).unwrap();
        let g0 = ir.push_set_pred(RuleSetPred::Group(1)).unwrap();
        let init = ir.push_form(RuleForm::Mem(v0, g0)).unwrap();
        let next = ir.push_form(RuleForm::Eq(pv0, app)).unwrap();
        let obs_ok = ir.push_form(RuleForm::Mem(v0, g0)).unwrap();
        let forms = base_forms(&mut ir, init, next, obs_ok);
        assert!(check_model_sorts(&ir, &groups, &atoms, &var_sorts, Some(&consts), &forms, &[]));

        // Mixed-sort constant set {Key(0), Atom(0)} has constValSort = Top and must fail.
        let bad_consts = [ConstVal::Set(BTreeSet::from([ConstVal::Key(0, 0), ConstVal::Atom(AtomKey::Int(0))]))];
        assert!(!check_model_sorts(&ir, &groups, &atoms, &var_sorts, Some(&bad_consts), &forms, &[]));
    }

    #[test]
    fn sort_check_and_render_handle_deep_nested_ir_on_default_stack() {
        let groups = [int_group(&[1, 2, 3])];
        let atoms = [AtomKey::Int(0), AtomKey::Int(1)];
        let var_sorts = [SortTy::AnyKeyFree, SortTy::Key(0)];
        let mut ir = RuleIr::new();
        let v1 = ir.push_expr(RuleExpr::Var(RuleVar::State(1))).unwrap();
        let pv1 = ir.push_expr(RuleExpr::PrimeVar(RuleVar::State(1))).unwrap();
        let a0 = ir.push_expr(RuleExpr::Atom(0)).unwrap();
        let a1 = ir.push_expr(RuleExpr::Atom(1)).unwrap();
        let g0 = ir.push_set_pred(RuleSetPred::Group(1)).unwrap();
        let init = ir.push_form(RuleForm::Mem(v1, g0)).unwrap();
        let next = ir.push_form(RuleForm::Mem(pv1, g0)).unwrap();
        let leaf_ok = ir.push_form(RuleForm::Mem(v1, g0)).unwrap();

        // 2,000 left-nested Form.conj terms validate AND render on default 2 MiB stack.
        let mut deep_ok = leaf_ok;
        for _ in 0..2000 {
            deep_ok = ir.push_form(RuleForm::Conj(deep_ok, leaf_ok)).unwrap();
        }
        let forms_ok = base_forms(&mut ir, init, next, deep_ok);
        assert!(check_model_sorts(&ir, &groups, &atoms, &var_sorts, None, &forms_ok, &[]));
        assert!(ir.render_form(deep_ok, 1, false, 1_000_000).is_some());

        // Invalid leaf buried at the deepest position of 2,000 left-nested conjuncts.
        let mut deep_bad = ir.push_form(RuleForm::AtomRel { id: 0, args: vec![v1, a1] }).unwrap();
        for _ in 0..2000 {
            deep_bad = ir.push_form(RuleForm::Conj(deep_bad, leaf_ok)).unwrap();
        }
        let forms_bad = base_forms(&mut ir, init, next, deep_bad);
        assert!(!check_model_sorts(&ir, &groups, &atoms, &var_sorts, None, &forms_bad, &[]));

        // 2,000 nested Expr.ite expressions validate AND render on default stack.
        let f_true = ir.push_form(RuleForm::Truth(true)).unwrap();
        let mut deep_ite = v1;
        for _ in 0..2000 {
            deep_ite = ir.push_expr(RuleExpr::Ite(f_true, deep_ite, v1)).unwrap();
        }
        let ite_obs = ir.push_form(RuleForm::Mem(deep_ite, g0)).unwrap();
        let forms_ite = base_forms(&mut ir, init, next, ite_obs);
        assert!(check_model_sorts(&ir, &groups, &atoms, &var_sorts, None, &forms_ite, &[]));
        assert!(ir.render_form(ite_obs, 1, false, 1_000_000).is_some());

        // Overly deep SortTy nesting (200 nested powersets) fails closed without stack overflow.
        let mut deep_pow = ir.push_expr(RuleExpr::SetEnum(vec![a0])).unwrap();
        for _ in 0..200 {
            deep_pow = ir.push_expr(RuleExpr::Powerset(deep_pow)).unwrap();
        }
        let pow_obs = ir.push_form(RuleForm::IsFiniteSet(deep_pow)).unwrap();
        let forms_pow = base_forms(&mut ir, init, next, pow_obs);
        assert!(!check_model_sorts(&ir, &groups, &atoms, &var_sorts, None, &forms_pow, &[]));
    }

    #[test]
    fn check_form_sort_respects_head_first_local_env() {
        let groups = [int_group(&[1, 2, 3])];
        let atoms = [AtomKey::Int(0), AtomKey::Int(1)];
        let var_sorts = [SortTy::AnyKeyFree, SortTy::Key(0)];
        let mut ir = RuleIr::new();
        let l0 = ir.push_expr(RuleExpr::LocalVar(0)).unwrap();
        let l1 = ir.push_expr(RuleExpr::LocalVar(1)).unwrap();
        let l2 = ir.push_expr(RuleExpr::LocalVar(2)).unwrap();
        let v1 = ir.push_expr(RuleExpr::Var(RuleVar::State(1))).unwrap();
        let a0 = ir.push_expr(RuleExpr::Atom(0)).unwrap();
        let a1 = ir.push_expr(RuleExpr::Atom(1)).unwrap();
        let g0 = ir.push_set_pred(RuleSetPred::Group(1)).unwrap();

        // Head-first env: LocalVar(0) : Key(0), LocalVar(1) : AnyKeyFree.
        let env = [SortTy::Key(0), SortTy::AnyKeyFree];
        let f_mem_l0 = ir.push_form(RuleForm::Mem(l0, g0)).unwrap();
        let f_eq_l0_v1 = ir.push_form(RuleForm::Eq(l0, v1)).unwrap();
        let f_rel_l1 = ir.push_form(RuleForm::AtomRel { id: 0, args: vec![l1, a0] }).unwrap();
        assert!(check_form_sort(&ir, &groups, &atoms, &var_sorts, None, &env, f_mem_l0));
        assert!(check_form_sort(&ir, &groups, &atoms, &var_sorts, None, &env, f_eq_l0_v1));
        assert!(check_form_sort(&ir, &groups, &atoms, &var_sorts, None, &env, f_rel_l1));

        // Under an inner `\A x \in Group(1)`, De Bruijn shifts:
        // LocalVar(0) = new Key(0), LocalVar(1) = outer Key(0), LocalVar(2) = outer AnyKeyFree.
        let f_eq_l0_l1 = ir.push_form(RuleForm::Eq(l0, l1)).unwrap();
        let f_forall_key = ir.push_form(RuleForm::All(g0, f_eq_l0_l1)).unwrap();
        let f_rel_l2 = ir.push_form(RuleForm::AtomRel { id: 0, args: vec![l2, a1] }).unwrap();
        let f_forall_plain = ir.push_form(RuleForm::All(g0, f_rel_l2)).unwrap();
        assert!(check_form_sort(&ir, &groups, &atoms, &var_sorts, None, &env, f_forall_key));
        assert!(check_form_sort(&ir, &groups, &atoms, &var_sorts, None, &env, f_forall_plain));

        // Reversing the head-first environment flips LocalVar(0) and LocalVar(1), proving
        // index 0 is genuinely the head (not stack bottom).
        let swapped = [SortTy::AnyKeyFree, SortTy::Key(0)];
        assert!(!check_form_sort(&ir, &groups, &atoms, &var_sorts, None, &swapped, f_mem_l0));
        assert!(!check_form_sort(&ir, &groups, &atoms, &var_sorts, None, &swapped, f_rel_l1));
        assert!(!check_form_sort(&ir, &groups, &atoms, &var_sorts, None, &swapped, f_forall_key));
        assert!(!check_form_sort(&ir, &groups, &atoms, &var_sorts, None, &swapped, f_forall_plain));

        // Out-of-bounds local, Key-vs-Atom equality, and AtomOp on Key(0) all fail closed.
        let f_oob = ir.push_form(RuleForm::AtomRel { id: 0, args: vec![l2, a0] }).unwrap();
        let f_eq_bad = ir.push_form(RuleForm::Eq(l0, a0)).unwrap();
        let e_op_bad = ir.push_expr(RuleExpr::AtomOp { id: 0, args: vec![l0, a1] }).unwrap();
        let f_op_bad = ir.push_form(RuleForm::Eq(e_op_bad, a0)).unwrap();
        assert!(!check_form_sort(&ir, &groups, &atoms, &var_sorts, None, &env, f_oob));
        assert!(!check_form_sort(&ir, &groups, &atoms, &var_sorts, None, &env, f_eq_bad));
        assert!(!check_form_sort(&ir, &groups, &atoms, &var_sorts, None, &env, f_op_bad));
    }
}
