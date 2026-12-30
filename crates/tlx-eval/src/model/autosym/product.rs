//! Best-first A* branch-and-bound product-group selection for automatic
//! symmetry (`tlx_eval::model::autosym`).

use std::collections::{BinaryHeap, HashMap, HashSet};

use tlx_sema::optimize::{SymGroup, AUTOSYM_MAX_GROUPS, AUTOSYM_MAX_KEYS, AUTOSYM_MAX_ORDER};
use tlx_value::{ScalarsetLayout, SymAtom};

use super::{sym_group_from_atoms, sym_group_from_candidate, Analysis, SetResult};
use crate::interp::Interp;
use crate::model::{InterpModel, SymmetryCertificate};

/// The largest certified group applied, and the largest factor it may have:
/// the certificate emitters' own bounds (`AUTOSYM_MAX_ORDER`,
/// `AUTOSYM_MAX_KEYS`). A factorized disjoint product is canonicalized per
/// state without enumerating `|G|` (`tlx-eval` partition refinement), so the
/// bound is the certificate emission and candidate-search cost.
pub(super) const MAX_ORDER: u128 = AUTOSYM_MAX_ORDER;
pub(super) const MAX_KEYS: usize = AUTOSYM_MAX_KEYS;

/// The maximum number of distinct model values in a product with order
/// `<= MAX_ORDER`: twelve disjoint order-2 factors (`2^12 = 4,096`) reach 24
/// keys, and no other combination of factorial orders up to 5,040 has more.
const MAX_USED_KEYS: usize = 24;

/// A certified product of full symmetric groups, together with optional
/// per-variable `ScalarsetLayout`s when `Int` scalarsets are present.
pub(super) struct CertifiedProduct {
    pub(super) certificate: SymmetryCertificate,
    pub(super) var_layouts: Option<Vec<ScalarsetLayout>>,
    pub(super) view_layout: Option<ScalarsetLayout>,
}

pub(super) fn eligible_proven(an: &Analysis) -> Vec<&SetResult> {
    an.proven().filter(|s| s.group_order() <= MAX_ORDER).collect()
}

/// The symmetry atoms of a proven candidate, in cfg order.
pub(super) fn candidate_keys(s: &SetResult) -> Vec<SymAtom> {
    s.candidate.elems.iter().filter_map(SymAtom::from_any_value).collect()
}

/// Declaration-order-independent natural comparison of candidate/group names:
/// compares non-digit bytes lexicographically and embedded unsigned digit runs
/// numerically (`S2 < S10`), falling back to raw byte order on ties (`"S01"`
/// vs `"S1"`).
pub(super) fn cmp_natural(a: &str, b: &str) -> std::cmp::Ordering {
    let (mut ab, mut bb) = (a.as_bytes(), b.as_bytes());
    while !ab.is_empty() && !bb.is_empty() {
        if ab[0].is_ascii_digit() && bb[0].is_ascii_digit() {
            let na = ab.iter().take_while(|c| c.is_ascii_digit()).count();
            let nb = bb.iter().take_while(|c| c.is_ascii_digit()).count();
            let da = &ab[..na];
            let db = &bb[..nb];
            let ta = da.iter().position(|&c| c != b'0').map_or(&da[da.len() - 1..], |i| &da[i..]);
            let tb = db.iter().position(|&c| c != b'0').map_or(&db[db.len() - 1..], |i| &db[i..]);
            let ord = ta.len().cmp(&tb.len()).then_with(|| ta.cmp(tb));
            if ord != std::cmp::Ordering::Equal {
                return ord;
            }
            ab = &ab[na..];
            bb = &bb[nb..];
        } else {
            let ord = ab[0].cmp(&bb[0]);
            if ord != std::cmp::Ordering::Equal {
                return ord;
            }
            ab = &ab[1..];
            bb = &bb[1..];
        }
    }
    ab.len().cmp(&bb.len()).then_with(|| a.cmp(b))
}

fn group_kind_rank(kind: tlx_sema::optimize::SymGroupKind) -> u8 {
    match kind {
        tlx_sema::optimize::SymGroupKind::Model => 0,
        tlx_sema::optimize::SymGroupKind::Str => 1,
        tlx_sema::optimize::SymGroupKind::Int => 2,
    }
}

#[derive(Clone)]
struct CandGroup<'a> {
    orig_idx: usize,
    cand: &'a SetResult,
    ord: u16,
    group: SymGroup,
    // Every accepted full symmetric group has `2..=MAX_KEYS` keys.
    key_ids: [u32; MAX_KEYS],
    key_len: u8,
}

impl CandGroup<'_> {
    fn id_slice(&self) -> &[u32] {
        &self.key_ids[..self.key_len as usize]
    }
}

#[derive(Clone, Copy)]
struct SearchNode {
    upper: u16,
    is_leaf: bool,
    cur_ord: u16,
    len: u8,
    // One entry per selected factor (`AUTOSYM_MAX_GROUPS` factors at most).
    idxs: [usize; AUTOSYM_MAX_GROUPS],
    start: usize,
    // The union of the selected factors' keys (at most `MAX_USED_KEYS`).
    used: [u32; MAX_USED_KEYS],
    used_len: u8,
}

impl SearchNode {
    fn used_slice(&self) -> &[u32] {
        &self.used[..self.used_len as usize]
    }

    fn cmp_key(&self, other: &Self) -> std::cmp::Ordering {
        self.upper
            .cmp(&other.upper)
            .then_with(|| self.is_leaf.cmp(&other.is_leaf))
            .then_with(|| self.cur_ord.cmp(&other.cur_ord))
            .then_with(|| self.len.cmp(&other.len))
            .then_with(|| other.idxs[..other.len as usize].cmp(&self.idxs[..self.len as usize]))
            .then_with(|| other.start.cmp(&self.start))
    }
}

impl PartialEq for SearchNode {
    fn eq(&self, other: &Self) -> bool {
        self.cmp_key(other) == std::cmp::Ordering::Equal
    }
}

impl Eq for SearchNode {}

impl Ord for SearchNode {
    fn cmp(&self, other: &Self) -> std::cmp::Ordering {
        self.cmp_key(other)
    }
}

impl PartialOrd for SearchNode {
    fn partial_cmp(&self, other: &Self) -> Option<std::cmp::Ordering> {
        Some(self.cmp(other))
    }
}

fn ids_disjoint(used: &[u32], cand_ids: &[u32]) -> bool {
    !cand_ids.iter().any(|id| used.contains(id))
}

/// Admissible upper bound (`<= MAX_ORDER`) on the maximum product order achievable by extending
/// `cur_ord` with mutually-disjoint candidates from `full[start..]` disjoint from `used`.
fn attainable_order(cur_ord: u16, start: usize, used: &[u32], full: &[CandGroup<'_>], next_bucket: &[usize]) -> u16 {
    const CAP: usize = MAX_ORDER as usize;
    if start >= full.len() || (cur_ord as usize) * (full[full.len() - 1].ord as usize) > CAP {
        return cur_ord;
    }
    let mut reach = [false; CAP + 1];
    reach[cur_ord as usize] = true;
    let mut best = cur_ord;
    let mut i = start;
    while i < full.len() {
        let ord = full[i].ord as usize;
        let end = next_bucket[i];
        if (cur_ord as usize) * ord <= CAP {
            // The most factors of this order a product `<= CAP` can hold.
            let bucket_cap = match ord {
                5040 | 720 | 120 => 1,
                24 => 2,
                6 => 4,
                _ => 12,
            };
            let mut found = 0usize;
            for item in &full[i..end] {
                if ids_disjoint(used, item.id_slice()) {
                    for p in (cur_ord as usize..=CAP / ord).rev() {
                        if reach[p] {
                            let np = p * ord;
                            reach[np] = true;
                            if np as u16 > best {
                                best = np as u16;
                            }
                        }
                    }
                    if best == MAX_ORDER as u16 {
                        return best;
                    }
                    found += 1;
                    if found == bucket_cap {
                        break;
                    }
                }
            }
        }
        i = end;
    }
    best
}

fn search_product_subset<'a, R, F: FnMut(&[SymGroup]) -> Option<R>>(
    certify: &mut F,
    tried_products: &mut HashSet<Vec<usize>>,
    full: &[CandGroup<'a>],
    (min_len, min_ord): (u8, u16),
    (max_pops, max_attempts): (usize, usize),
) -> (Option<(Vec<&'a SetResult>, R)>, bool) {
    let mut next_bucket = vec![full.len(); full.len()];
    for i in (0..full.len()).rev() {
        next_bucket[i] = if i + 1 < full.len() && full[i + 1].ord == full[i].ord { next_bucket[i + 1] } else { i + 1 };
    }

    // Best-first A* branch-and-bound ranked by admissible attainable product order (`<= MAX_ORDER`),
    // using binary `(take, skip)` branching so heap size stays O(pops) rather than O(N^2).
    let floor_ord = min_ord.max(2);
    let root_upper = attainable_order(1, 0, &[], full, &next_bucket);
    if root_upper < floor_ord {
        return (None, false);
    }
    let mut heap = BinaryHeap::new();
    heap.push(SearchNode {
        upper: root_upper,
        is_leaf: false,
        cur_ord: 1,
        len: 0,
        idxs: [0; AUTOSYM_MAX_GROUPS],
        start: 0,
        used: [0; MAX_USED_KEYS],
        used_len: 0,
    });

    let mut pops = 0usize;
    let mut cert_attempts = 0usize;
    let mut budget_exhausted = false;
    while let Some(mut node) = heap.pop() {
        if node.upper < floor_ord {
            break;
        }
        if node.is_leaf {
            let mut chosen_idxs = node.idxs[..node.len as usize].to_vec();
            chosen_idxs.sort_by_key(|&i| full[i].orig_idx);
            let orig_key: Vec<usize> = chosen_idxs.iter().map(|&i| full[i].orig_idx).collect();
            if !tried_products.insert(orig_key) {
                continue;
            }
            let groups: Vec<SymGroup> = chosen_idxs.iter().map(|&i| full[i].group.clone()).collect();
            cert_attempts += 1;
            if let Some(cert) = certify(&groups) {
                let selected = chosen_idxs.into_iter().map(|i| full[i].cand).collect();
                return (Some((selected, cert)), false);
            }
            if cert_attempts >= max_attempts {
                budget_exhausted = true;
                break;
            }
            continue;
        }
        pops += 1;
        if pops > max_pops {
            budget_exhausted = true;
            break;
        }
        while node.start < full.len()
            && ((node.cur_ord as u128) * (full[node.start].ord as u128) > MAX_ORDER
                || !ids_disjoint(node.used_slice(), full[node.start].id_slice()))
        {
            node.start += 1;
        }
        if node.start >= full.len() {
            if node.len >= min_len && node.cur_ord >= floor_ord {
                node.upper = node.cur_ord;
                node.is_leaf = true;
                heap.push(node);
            }
            continue;
        }
        let s = node.start;
        let next_ord = node.cur_ord * full[s].ord;
        let mut next_idxs = node.idxs;
        next_idxs[node.len as usize] = s;
        let next_len = node.len + 1;
        let mut next_used = node.used;
        let cand_ids = full[s].id_slice();
        let next_used_len = node.used_len as usize + cand_ids.len();
        debug_assert!(next_used_len <= MAX_USED_KEYS, "a product of order <= {MAX_ORDER} has at most {MAX_USED_KEYS} keys");
        next_used[node.used_len as usize..next_used_len].copy_from_slice(cand_ids);
        let up_take = attainable_order(next_ord, s + 1, &next_used[..next_used_len], full, &next_bucket);
        if up_take >= floor_ord && (next_len >= min_len || up_take > next_ord) {
            heap.push(SearchNode {
                upper: up_take,
                is_leaf: next_len >= min_len && up_take == next_ord,
                cur_ord: next_ord,
                len: next_len,
                idxs: next_idxs,
                start: s + 1,
                used: next_used,
                used_len: next_used_len as u8,
            });
        }

        let up_skip = attainable_order(node.cur_ord, s + 1, node.used_slice(), full, &next_bucket);
        if up_skip >= floor_ord && (node.len >= min_len || up_skip > node.cur_ord) {
            node.upper = up_skip;
            node.is_leaf = node.len >= min_len && up_skip == node.cur_ord;
            node.start = s + 1;
            heap.push(node);
        }
    }
    (None, budget_exhausted)
}

fn fallback_certify_groups<'a, R, F: FnMut(&[SymGroup]) -> Option<R>>(
    certify: &mut F,
    tried_products: &mut HashSet<Vec<usize>>,
    full: &[CandGroup<'a>],
    max_pops: usize,
    max_attempts: usize,
) -> Option<(Vec<&'a SetResult>, R)> {
    // When uncertifiable high-order combinations exhaust the primary product budget, probe
    // remaining singletons (returning immediately if a singleton reaches `MAX_ORDER`, otherwise
    // retaining only the single highest-order Lean string), re-run product search skipping
    // already-failed products, and greedily extend the best singleton if secondary top-down
    // combinations also exhaust the budget.
    const MAX_SINGLETON_PROBES: usize = 256;
    let mut probes = 0usize;
    let mut cert_indices: Vec<usize> = Vec::new();
    let mut best_singleton: Option<(usize, R)> = None;
    for (i, item) in full.iter().enumerate() {
        if !tried_products.insert(vec![item.orig_idx]) {
            continue;
        }
        if probes >= MAX_SINGLETON_PROBES {
            break;
        }
        probes += 1;
        if let Some(cert) = certify(std::slice::from_ref(&item.group)) {
            if (item.ord as u128) >= MAX_ORDER {
                return Some((vec![item.cand], cert));
            }
            cert_indices.push(i);
            if best_singleton.is_none() {
                best_singleton = Some((i, cert));
            }
        }
    }
    let (best_idx, best_cert) = best_singleton?;
    let best_ord = full[best_idx].ord;
    if cert_indices.len() >= 2 && (best_ord as u128) < MAX_ORDER {
        let cert_sub: Vec<CandGroup<'a>> = cert_indices.iter().map(|&i| full[i].clone()).collect();
        let (prod, sec_exhausted) =
            search_product_subset(certify, tried_products, &cert_sub, (2, best_ord.saturating_add(1)), (max_pops, max_attempts));
        if let Some(found) = prod {
            return Some(found);
        }
        if sec_exhausted {
            let mut acc_idxs = vec![best_idx];
            let mut acc_ord = best_ord;
            let mut acc_used: Vec<u32> = full[best_idx].id_slice().to_vec();
            let mut acc_cert = best_cert;
            for &ci in &cert_indices {
                if ci == best_idx || (acc_ord as u128) * (full[ci].ord as u128) > MAX_ORDER || !ids_disjoint(&acc_used, full[ci].id_slice())
                {
                    continue;
                }
                let mut trial = acc_idxs.clone();
                trial.push(ci);
                trial.sort_by_key(|&i| full[i].orig_idx);
                let orig_key: Vec<usize> = trial.iter().map(|&i| full[i].orig_idx).collect();
                if !tried_products.insert(orig_key) {
                    continue;
                }
                let groups: Vec<SymGroup> = trial.iter().map(|&i| full[i].group.clone()).collect();
                if let Some(cert) = certify(&groups) {
                    acc_idxs = trial;
                    acc_ord *= full[ci].ord;
                    acc_used.extend_from_slice(full[ci].id_slice());
                    acc_cert = cert;
                }
            }
            return Some((acc_idxs.into_iter().map(|i| full[i].cand).collect(), acc_cert));
        }
    }
    Some((vec![full[best_idx].cand], best_cert))
}

pub(super) fn certify_groups<'a>(
    model: &InterpModel,
    chosen: &[&'a SetResult],
    allow_orbit: bool,
) -> Option<(Vec<&'a SetResult>, CertifiedProduct)> {
    certify_groups_with_interp(Some(&model.ip), chosen, 16_384, 1_024, |groups| {
        model
            .symmetry_certificate_with_view_layout_opts(groups, allow_orbit)
            .map(|(certificate, var_layouts, view_layout)| CertifiedProduct { certificate, var_layouts, view_layout })
    })
}

pub(super) fn certify_choose_groups<'a>(
    model: &InterpModel,
    chosen: &[&'a SetResult],
    allow_orbit: bool,
) -> Option<(Vec<&'a SetResult>, SymmetryCertificate)> {
    certify_groups_with_interp(Some(&model.ip), chosen, 16_384, 1_024, |groups| model.choose_symmetry_certificate_opts(groups, allow_orbit))
}

pub(super) fn certify_fresh_alloc_groups<'a>(
    model: &InterpModel,
    chosen: &[&'a SetResult],
) -> Option<(Vec<&'a SetResult>, SymmetryCertificate)> {
    certify_groups_with_interp(Some(&model.ip), chosen, 16_384, 1_024, |groups| model.fresh_alloc_symmetry_certificate(groups))
}

#[cfg(test)]
pub(super) fn certify_groups_by<'a, R, F: FnMut(&[SymGroup]) -> Option<R>>(
    chosen: &[&'a SetResult],
    max_pops: usize,
    max_attempts: usize,
    certify: F,
) -> Option<(Vec<&'a SetResult>, R)> {
    certify_groups_with_interp(None, chosen, max_pops, max_attempts, certify)
}

fn certify_groups_with_interp<'a, R, F: FnMut(&[SymGroup]) -> Option<R>>(
    ip: Option<&Interp>,
    chosen: &[&'a SetResult],
    max_pops: usize,
    max_attempts: usize,
    mut certify: F,
) -> Option<(Vec<&'a SetResult>, R)> {
    let mut raw: Vec<(usize, &'a SetResult, u16, Vec<SymAtom>, SymGroup)> = chosen
        .iter()
        .enumerate()
        .filter_map(|(orig_idx, &cand)| {
            if !cand.full() {
                return None;
            }
            let ord = u16::try_from(cand.group_order()).ok().filter(|&o| (2..=MAX_ORDER as u16).contains(&o))?;
            let atoms =
                cand.candidate.elems.iter().map(SymAtom::from_any_value).collect::<Option<Vec<_>>>().filter(|ks| ks.len() <= MAX_KEYS)?;
            let group = match ip {
                Some(ip) => sym_group_from_candidate(ip, &cand.candidate, &atoms)?,
                None => sym_group_from_atoms(&atoms)?,
            };
            Some((orig_idx, cand, ord, atoms, group))
        })
        .collect();
    if raw.is_empty() {
        return None;
    }
    // Rank candidates by descending group order, breaking ties by canonical
    // natural name + typed group key list so competing equal-order factors
    // select the same product regardless of `.cfg` declaration order.
    raw.sort_by(|a, b| {
        b.2.cmp(&a.2)
            .then_with(|| cmp_natural(&a.1.candidate.name, &b.1.candidate.name))
            .then_with(|| group_kind_rank(a.4.kind).cmp(&group_kind_rank(b.4.kind)))
            .then_with(|| a.4.keys.cmp(&b.4.keys))
    });

    let mut key_map: HashMap<SymAtom, u32> = HashMap::new();
    for (_, _, _, atoms, _) in &raw {
        for &atom in atoms {
            let next_id = u32::try_from(key_map.len()).expect("key count fits u32");
            key_map.entry(atom).or_insert(next_id);
        }
    }
    let full: Vec<CandGroup<'a>> = raw
        .into_iter()
        .map(|(orig_idx, cand, ord, atoms, group)| {
            let mut key_ids = [0u32; MAX_KEYS];
            for (slot, atom) in key_ids.iter_mut().zip(&atoms) {
                *slot = key_map[atom];
            }
            let key_len = atoms.len() as u8;
            CandGroup { orig_idx, cand, ord, group, key_ids, key_len }
        })
        .collect();

    let mut tried_products = HashSet::new();
    let (found, budget_exhausted) = search_product_subset(&mut certify, &mut tried_products, &full, (1, 2), (max_pops, max_attempts));
    if found.is_some() {
        return found;
    }
    if !budget_exhausted {
        return None;
    }
    fallback_certify_groups(&mut certify, &mut tried_products, &full, max_pops, max_attempts)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::model::autosym::{Candidate, Verdict};

    fn mk_proven(name: &str, elems: &[&str]) -> SetResult {
        let vals: Vec<tlx_value::Value> = elems.iter().map(|s| tlx_value::Value::ModelValue(tlx_value::Sym::new(s))).collect();
        SetResult {
            candidate: Candidate { name: name.into(), elems: vals.clone(), def_id: None },
            verdict: Verdict::Proven { classes: vec![vals], pinned_by: Vec::new() },
            choose_verdict: None,
        }
    }

    fn mk_proven_str(name: &str, elems: &[&str]) -> SetResult {
        let vals: Vec<tlx_value::Value> = elems.iter().map(|s| tlx_value::Value::Str(tlx_value::Sym::new(s))).collect();
        SetResult {
            candidate: Candidate { name: name.into(), elems: vals.clone(), def_id: None },
            verdict: Verdict::Proven { classes: vec![vals], pinned_by: Vec::new() },
            choose_verdict: None,
        }
    }

    #[test]
    fn certify_groups_keeps_same_name_model_and_str_factors_disjoint() {
        let k1 = mk_proven("K1", &["a", "b"]);
        let k2 = mk_proven_str("K2", &["a", "b"]);
        let refs = [&k1, &k2];
        let (sel, cert) = certify_groups_by(&refs, 16_384, 1_024, |gs| {
            if gs.len() == 2
                && gs[0] == SymGroup::model(vec!["a".into(), "b".into()])
                && gs[1] == SymGroup::str(vec!["a".into(), "b".into()])
            {
                Some("cert-both".to_owned())
            } else {
                None
            }
        })
        .expect("ModelValue and Str factors sharing names must stay disjoint");
        assert_eq!(sel.iter().map(|s| s.candidate.name.as_str()).collect::<Vec<_>>(), vec!["K1", "K2"]);
        assert_eq!(cert, "cert-both");
    }

    #[test]
    fn fallback_never_discards_higher_order_singleton_for_smaller_product() {
        // Case 1: Two order-5040 (`MAX_ORDER`) singletons `Big1`/`Big2` where the first
        // exhausts a one-attempt primary budget, plus disjoint order-2 pair `P1 x P2`
        // (order 4). The fallback must return the certifiable order-5040 singleton
        // immediately, without probing `P1`, `P2`, or `[P1, P2]`.
        let u1 = mk_proven("U1", &["u1a", "u1b", "u1c", "u1d", "u1e", "u1f"]);
        let u2 = mk_proven("U2", &["u2a", "u2b", "u2c", "u2d", "u2e", "u2f"]);
        let big1 = mk_proven("Big1", &["a1", "a2", "a3", "a4", "a5", "a6", "a7"]);
        let big2 = mk_proven("Big2", &["b1", "b2", "b3", "b4", "b5", "b6", "b7"]);
        let p1 = mk_proven("P1", &["p1a", "p1b"]);
        let p2 = mk_proven("P2", &["p2a", "p2b"]);
        let refs = [&u1, &u2, &big1, &big2, &p1, &p2];
        let mut post_big_probed = false;
        let (sel, cert) = certify_groups_by(&refs, 16_384, 1, |gs| match gs {
            [g] if g.keys[0] == "b1" => Some("cert-big2-5040".to_owned()),
            [g] if g.keys[0] == "p1a" || g.keys[0] == "p2a" => {
                post_big_probed = true;
                Some("cert-p-2".to_owned())
            }
            [g1, g2] if g1.keys[0] == "p1a" && g2.keys[0] == "p2a" => {
                post_big_probed = true;
                Some("cert-p1p2-4".to_owned())
            }
            _ => None,
        })
        .unwrap();
        assert_eq!(sel.len(), 1);
        assert_eq!(sel[0].candidate.name, "Big2");
        assert_eq!(cert, "cert-big2-5040");
        assert!(!post_big_probed, "an order-5040 singleton must return immediately without probing smaller singletons or products");

        // Case 2: Order-120 singleton `Best` (which fails to combine with `P1`/`P2`) + `P1 x P2`
        // (order 4 < 120). Must keep `Best` (120), never overwriting it with `P1 x P2` (4).
        let f1 = mk_proven("F1", &["f1a", "f1b", "f1c", "f1d", "f1e", "f1f"]);
        let f2 = mk_proven("F2", &["f2a", "f2b", "f2c", "f2d", "f2e", "f2f"]);
        let best = mk_proven("Best", &["m1", "m2", "m3", "m4", "m5"]);
        let refs2 = [&f1, &f2, &best, &p1, &p2];
        let (sel2, cert2) = certify_groups_by(&refs2, 16_384, 2, |gs| match gs {
            [g] if g.keys[0] == "m1" => Some("cert-best-120".to_owned()),
            [g] if g.keys[0] == "p1a" || g.keys[0] == "p2a" => Some("cert-p-2".to_owned()),
            [g1, g2] if g1.keys[0] == "p1a" && g2.keys[0] == "p2a" => Some("cert-p1p2-4".to_owned()),
            _ => None,
        })
        .unwrap();
        assert_eq!(sel2.len(), 1);
        assert_eq!(sel2[0].candidate.name, "Best");
        assert_eq!(cert2, "cert-best-120");

        // Case 3: Order-6 singleton `Mid` (which fails to combine with `Q1`/`Q2`) + `Q1 x Q2`
        // (order 36 > 6). Must upgrade to `Q1 x Q2` (order 36) after checking `[Mid, Q1, Q2]`,
        // `[Mid, Q1]`, and `[Mid, Q2]`.
        let f3 = mk_proven("F3", &["f3a", "f3b", "f3c", "f3d", "f3e", "f3f"]);
        let f4 = mk_proven("F4", &["f4a", "f4b", "f4c", "f4d", "f4e", "f4f"]);
        let q1 = mk_proven("Q1", &["q1a", "q1b", "q1c"]);
        let q2 = mk_proven("Q2", &["q2a", "q2b", "q2c"]);
        let mid = mk_proven("Mid", &["s1", "s2", "s3"]);
        let refs3 = [&f1, &f2, &f3, &f4, &mid, &q1, &q2];
        let (sel3, cert3) = certify_groups_by(&refs3, 16_384, 4, |gs| match gs {
            [g] if g.keys[0] == "s1" => Some("cert-mid-6".to_owned()),
            [g] if g.keys[0] == "q1a" || g.keys[0] == "q2a" => Some("cert-q-6".to_owned()),
            [g1, g2] if g1.keys[0] == "q1a" && g2.keys[0] == "q2a" => Some("cert-q1q2-36".to_owned()),
            _ => None,
        })
        .unwrap();
        assert_eq!(sel3.iter().map(|s| s.candidate.name.as_str()).collect::<Vec<_>>(), vec!["Q1", "Q2"]);
        assert_eq!(cert3, "cert-q1q2-36");

        // Case 4: 15 disjoint order-2 candidates (`C(15, 9) = 5,005` order-512 products)
        // where all singletons and pairs (`len <= 2`) certify while `len >= 3` fails. Must never
        // retry any failed product across searches and must recover a certifiable pair (`order 4`).
        let bin: Vec<SetResult> = (1..=15).map(|i| mk_proven(&format!("B{i}"), &[&format!("b{i}a"), &format!("b{i}b")])).collect();
        let bin_refs: Vec<&SetResult> = bin.iter().collect();
        let mut seen_queries = HashSet::new();
        let (sel4, cert4) = certify_groups_by(&bin_refs, 16_384, 1_024, |gs| {
            let query: Vec<(tlx_sema::optimize::SymGroupKind, Vec<String>)> = gs.iter().map(|g| (g.kind, g.keys.clone())).collect();
            assert!(seen_queries.insert(query), "duplicate certification query: {gs:?}");
            (gs.len() <= 2).then(|| format!("cert-len-{}", gs.len()))
        })
        .unwrap();
        assert_eq!(sel4.iter().map(|s| s.candidate.name.as_str()).collect::<Vec<_>>(), vec!["B1", "B2"]);
        assert_eq!(cert4, "cert-len-2");
    }

    #[test]
    fn product_selection_is_invariant_under_candidate_reordering() {
        // Distinct-order disjoint and overlapping candidates: regardless of
        // declaration order, A* must select the same maximum-order product
        // (`Big4 x Mid3`, order 24 * 6 = 144, beating `Overlap5` order 120).
        let big4 = mk_proven("Big4", &["a1", "a2", "a3", "a4"]);
        let mid3 = mk_proven("Mid3", &["b1", "b2", "b3"]);
        let small2 = mk_proven("Small2", &["a1", "b1"]);
        let overlap5 = mk_proven("Overlap5", &["a1", "b1", "c3", "c4", "c5"]);

        let orderings = [
            vec![&big4, &mid3, &small2, &overlap5],
            vec![&overlap5, &small2, &mid3, &big4],
            vec![&small2, &big4, &overlap5, &mid3],
            vec![&mid3, &overlap5, &big4, &small2],
        ];
        for refs in orderings {
            let (sel, ord) = certify_groups_by(&refs, 16_384, 1_024, |gs| {
                let total: usize = gs.iter().map(|g| (1..=g.keys.len()).product::<usize>()).product();
                Some(total)
            })
            .expect("must select a product");
            let mut names: Vec<&str> = sel.iter().map(|s| s.candidate.name.as_str()).collect();
            names.sort_unstable();
            assert_eq!(names, vec!["Big4", "Mid3"]);
            assert_eq!(ord, 144);
        }

        // Competing equal-order factors under the 5,040 cap: two order-120
        // factors (`Big`, `Mid`) cannot both fit (`120 * 120 = 14,400 > 5,040`),
        // so both orderings must pick the exact same winner (`Big x Small`).
        let big5 = mk_proven("Big", &["b1", "b2", "b3", "b4", "b5"]);
        let mid5 = mk_proven("Mid", &["m1", "m2", "m3", "m4", "m5"]);
        let small = mk_proven("Small", &["s1", "s2"]);
        for refs in [vec![&big5, &mid5, &small], vec![&mid5, &big5, &small], vec![&small, &mid5, &big5]] {
            let (sel, ord) = certify_groups_by(&refs, 16_384, 1_024, |gs| {
                let total: usize = gs.iter().map(|g| (1..=g.keys.len()).product::<usize>()).product();
                Some(total)
            })
            .expect("must select a product");
            let mut names: Vec<&str> = sel.iter().map(|s| s.candidate.name.as_str()).collect();
            names.sort_unstable();
            assert_eq!(names, vec!["Big", "Small"]);
            assert_eq!(ord, 240);
        }
    }

    #[test]
    fn natural_name_order_is_total_and_orders_numeric_suffixes() {
        let mut names = vec!["S12", "S2", "S1", "S10", "Big", "Mid", "S01"];
        names.sort_by(|a, b| cmp_natural(a, b));
        assert_eq!(names, vec!["Big", "Mid", "S01", "S1", "S2", "S10", "S12"]);
    }
}
