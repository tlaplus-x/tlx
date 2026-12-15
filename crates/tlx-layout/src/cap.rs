//! Monotonic inline word budgets for speculative layouts (`tlx-layout`).
//!
//! Unbounded inline collection shapes (`Shape::Seq`, non-bitset `Shape::Set`,
//! `Shape::Fcn`, `Shape::Map`) and wide composite slots (`Record`, `Tuple`,
//! `Union`) can inflate per-state and temporary stack buffers to hundreds of
//! KiB or MiB. This module bounds every node, slot, and total state layout by
//! downgrading overly wide sub-shapes to `Shape::Dyn` (which `StoreMode::Dyn`
//! promotes to 1-word GC'd `Shape::Ref` handles).
//!
//! Invariants:
//! - **Monotonicity:** for every shape `s` and value `v`,
//!   `s.contains(v) ==> cap_shape_words(s, cap).contains(v)`, preserving
//!   termination of layout-miss widening restarts.
//! - **Idempotence:** `cap_shape_words(&cap_shape_words(s, cap), cap) == cap_shape_words(s, cap)`.
//! - **Boundedness:** every node in `cap_shape_words(s, cap)` satisfies
//!   `words(node) <= cap.max(1)`.

use std::cmp::Reverse;
use std::collections::BinaryHeap;

use crate::decisions::{note, summary};
use crate::layout::{bitset_universe, dense_map_dims, state_words, words};
use crate::pack::{product_words, shape_metrics};
use crate::shape::{map_shape, set_shape_with_witness, Shape};

/// Maximum inline words for a single collection node (`Seq`, non-bitset `Set`,
/// `Fcn`, `Map`). Sized generously (8 KiB) so standard protocol benchmark maps
/// and sets stay flat while pathological wide shapes degrade to `Dyn`/`Ref`.
pub const MAX_COLLECTION_WORDS: usize = 1024;

/// Maximum inline words for a single state variable or materialized definition.
pub const MAX_SLOT_WORDS: usize = 1024;

/// Maximum total packed words across all state variables of one `Layout`.
pub const MAX_STATE_WORDS: usize = 4096;

const _: () = assert!(MAX_COLLECTION_WORDS >= 1);
const _: () = assert!(MAX_SLOT_WORDS >= MAX_COLLECTION_WORDS);
const _: () = assert!(MAX_STATE_WORDS >= MAX_SLOT_WORDS);

/// Shrink `s` monotonically bottom-up so every node and the root fit in at
/// most `max_words` words (or 1 word for `Shape::Dyn` when `max_words == 0`).
pub fn cap_shape_words(s: &Shape, max_words: usize) -> Shape {
    cap_node(s, max_words, max_words)
}

fn cap_node(s: &Shape, max_words: usize, col_cap: usize) -> Shape {
    match s {
        Shape::Never | Shape::Bool | Shape::Int { .. } | Shape::Atom(_) | Shape::Dyn | Shape::Ref(_) => s.clone(),
        Shape::Set { elem, max_card, witness } => {
            let cap = max_words.min(col_cap);
            let e = cap_node(elem, cap, col_cap);
            let cur = set_shape_with_witness(e.clone(), *max_card, *witness);
            let w = words(&cur);
            if w <= cap {
                return cur;
            }
            if *max_card > 0 && bitset_universe(&e).is_none() {
                let eb = cap.saturating_sub(1 + witness.extra_words()) / *max_card;
                if eb >= 1 {
                    let s2 = set_shape_with_witness(cap_node(&e, eb, col_cap), *max_card, *witness);
                    if words(&s2) <= cap {
                        return s2;
                    }
                }
            }
            note(|| format!("Dyn: inline set {} needed {w} words, more than {cap}", summary(s)));
            Shape::Dyn
        }
        Shape::Seq { elem, max_len } => {
            let cap = max_words.min(col_cap);
            let e = cap_node(elem, cap, col_cap);
            let cur = Shape::Seq { elem: Box::new(e.clone()), max_len: *max_len };
            let w = words(&cur);
            if w <= cap {
                return cur;
            }
            if *max_len > 0 {
                let eb = cap.saturating_sub(1) / *max_len;
                if eb >= 1 {
                    let s2 = Shape::Seq { elem: Box::new(cap_node(&e, eb, col_cap)), max_len: *max_len };
                    if words(&s2) <= cap {
                        return s2;
                    }
                }
            }
            note(|| format!("Dyn: inline sequence {} needed {w} words, more than {cap}", summary(s)));
            Shape::Dyn
        }
        Shape::Fcn { dom, range, witness, key_variants } => {
            let cap = max_words.min(col_cap);
            let r = cap_node(range, cap, col_cap);
            let cur = Shape::Fcn { dom: dom.clone(), range: Box::new(r.clone()), witness: *witness, key_variants: key_variants.clone() };
            let w = words(&cur);
            if w <= cap {
                return cur;
            }
            if !dom.is_empty() {
                let extra = witness.extra_words().saturating_add(key_variants.len());
                let rb = cap.saturating_sub(extra) / dom.len();
                if rb >= 1 {
                    let s2 = Shape::Fcn {
                        dom: dom.clone(),
                        range: Box::new(cap_node(&r, rb, col_cap)),
                        witness: *witness,
                        key_variants: key_variants.clone(),
                    };
                    if words(&s2) <= cap {
                        return s2;
                    }
                }
            }
            note(|| format!("Dyn: inline function {} needed {w} words, more than {cap}", summary(s)));
            Shape::Dyn
        }
        Shape::Map { key, range, max_card, witness } => {
            let cap = max_words.min(col_cap);
            let k = cap_node(key, cap, col_cap);
            let r = cap_node(range, cap, col_cap);
            let cur = map_shape(k.clone(), r.clone(), *max_card, *witness);
            let w = words(&cur);
            if w <= cap {
                return cur;
            }
            if let Some(dims) = dense_map_dims(&k, &r, *witness) {
                if dims.universe > 0 {
                    let avail = cap.saturating_sub(dims.bitset_words.saturating_add(witness.extra_words()));
                    let rb = avail / dims.universe;
                    if rb >= 1 {
                        let s2 = map_shape(k.clone(), cap_node(&r, rb, col_cap), *max_card, *witness);
                        if words(&s2) <= cap {
                            return s2;
                        }
                    }
                }
            } else if *max_card > 0 {
                let avail = cap.saturating_sub(1usize.saturating_add(witness.extra_words()));
                let entry_budget = avail / *max_card;
                let kw = words(&k);
                if entry_budget > kw {
                    let s2 = map_shape(k.clone(), cap_node(&r, entry_budget - kw, col_cap), *max_card, *witness);
                    if words(&s2) <= cap {
                        return s2;
                    }
                }
            }
            note(|| format!("Dyn: inline map {} needed {w} words, more than {cap}", summary(s)));
            Shape::Dyn
        }
        Shape::Record(fs) => {
            let mut children: Vec<Shape> = fs.iter().map(|(_, f)| cap_node(f, max_words, col_cap)).collect();
            if cap_product_children(&mut children, max_words) {
                Shape::Record(fs.iter().zip(children).map(|((k, _), f)| (*k, f)).collect())
            } else {
                note(|| format!("Dyn: inline record {} exceeded {max_words} words", summary(s)));
                Shape::Dyn
            }
        }
        Shape::Tuple(es) => {
            let mut children: Vec<Shape> = es.iter().map(|e| cap_node(e, max_words, col_cap)).collect();
            if cap_product_children(&mut children, max_words) {
                Shape::Tuple(children.into())
            } else {
                note(|| format!("Dyn: inline tuple {} exceeded {max_words} words", summary(s)));
                Shape::Dyn
            }
        }
        Shape::Union(arms) => {
            let arm_cap = max_words.saturating_sub(1);
            if arm_cap == 0 {
                return Shape::Dyn;
            }
            let capped: Vec<Shape> = arms.iter().map(|a| cap_node(a, arm_cap, col_cap)).collect();
            if capped.iter().any(|a| matches!(a, Shape::Dyn)) {
                note(|| format!("Dyn: union arm exceeded {arm_cap} words in {}", summary(s)));
                return Shape::Dyn;
            }
            let u = Shape::Union(capped.into());
            if words(&u) <= max_words {
                u
            } else {
                note(|| format!("Dyn: inline union {} exceeded {max_words} words", summary(s)));
                Shape::Dyn
            }
        }
    }
}

/// Cap product (`Record` / `Tuple`) children in-place so their packed width is
/// `<= max_words`, returning `false` if even downgrading every `> 1`-word child
/// to `Shape::Dyn` cannot fit.
///
/// Runs in `O(n)` when already within budget or infeasible, and `O(n + k log k)`
/// when downgrading the widest `k` multi-word children: every `words > 1` child
/// has `entry_bits == None`, so replacing it with `Shape::Dyn` (`(None, 1)`)
/// leaves neighboring bit-packing intact and reduces packed width by exactly
/// `w - 1`.
fn cap_product_children(children: &mut [Shape], max_words: usize) -> bool {
    let entries: Vec<(Option<u8>, usize)> = children
        .iter()
        .map(|c| {
            let m = shape_metrics(c);
            (m.entry_bits, m.words)
        })
        .collect();
    let cur_words = product_words(&entries);
    if cur_words <= max_words {
        return true;
    }
    // Compute the exact minimum achievable packed width if every `w > 1` child
    // becomes `Shape::Dyn` (`(None, 1)`), rejecting infeasible wide products in O(n).
    let min_entries: Vec<(Option<u8>, usize)> = entries.iter().map(|&(eb, w)| if w > 1 { (None, 1) } else { (eb, w) }).collect();
    if product_words(&min_entries) > max_words {
        return false;
    }
    let mut wide: Vec<(usize, usize)> = entries.iter().enumerate().filter_map(|(i, &(_, w))| (w > 1).then_some((w, i))).collect();
    // Downgrade widest children first (highest index breaks ties, matching `max_by_key`).
    wide.sort_unstable_by_key(|&(w, i)| (Reverse(w), Reverse(i)));
    let mut excess = cur_words - max_words;
    for (w, idx) in wide {
        if excess == 0 {
            break;
        }
        children[idx] = Shape::Dyn;
        excess = excess.saturating_sub(w - 1);
    }
    debug_assert!(
        product_words(
            &children
                .iter()
                .map(|c| {
                    let m = shape_metrics(c);
                    (m.entry_bits, m.words)
                })
                .collect::<Vec<_>>()
        ) <= max_words
    );
    true
}

/// Enforce `MAX_SLOT_WORDS` on every variable and materialized definition, and
/// `MAX_STATE_WORDS` on the packed total across `vars`, monotonically
/// downgrading the widest slots until all budgets hold.
pub fn cap_layout_words(vars: &mut [Shape], defs: &mut [Shape]) {
    cap_layout_words_with(vars, defs, MAX_SLOT_WORDS, MAX_STATE_WORDS);
}

/// [`cap_layout_words`] with explicit slot and total-state word ceilings.
pub fn cap_layout_words_with(vars: &mut [Shape], defs: &mut [Shape], slot_cap: usize, state_cap: usize) {
    let col_cap = slot_cap.min(MAX_COLLECTION_WORDS);
    for s in vars.iter_mut() {
        *s = cap_node(s, slot_cap, col_cap);
    }
    for s in defs.iter_mut() {
        *s = cap_node(s, slot_cap, col_cap);
    }
    let mut total = state_words(vars);
    if total <= state_cap {
        return;
    }
    let mut heap: BinaryHeap<(usize, usize)> = vars
        .iter()
        .enumerate()
        .filter_map(|(i, s)| {
            let w = words(s);
            (w > 1).then_some((w, i))
        })
        .collect();
    while total > state_cap {
        let Some((w, idx)) = heap.pop() else {
            break;
        };
        let target = (w / 2).max(1);
        let shrunk = cap_node(&vars[idx], target, col_cap.min(target));
        let nw = words(&shrunk);
        if nw < w {
            vars[idx] = shrunk;
            total -= w - nw;
            if nw > 1 {
                heap.push((nw, idx));
            }
        } else {
            vars[idx] = Shape::Dyn;
            total -= w - 1;
        }
    }
    debug_assert_eq!(total, state_words(vars));
}
