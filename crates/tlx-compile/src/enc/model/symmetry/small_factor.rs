//! Precompiled flat word-level orbit canonicalizer for small factor groups
//! (`2 <= |G| <= 256`, witness-free and `Dyn`/`Ref`-free).
//!
//! For each non-identity group element, compiles every active word group into
//! either a register/L1-resident `WordKernel` (stored in one flat `KernelPool`
//! with coalesced shift / LUT4 / LUT8 stages and sound MSB prefix pruning
//! checkpoints) or a direct `PermPlan`. When word 0 begins with a `<= 8`-bit
//! packed MSB field, `TopEntry` pre-dispatch jumps directly to the exact subset
//! of permutations that minimize that field in a single table lookup.

mod kernel;
#[cfg(test)]
mod tests;

use std::cmp::Ordering;
use std::mem::size_of;
use std::sync::Arc;

use tlx_base::partition::for_each_non_identity_factor_img;
use tlx_layout::pack::{bit_mask, BitPos, FieldGroup};
use tlx_layout::permute::{AtomPerm, FactorGroupSpec, FactorPlan, PermPlan};
use tlx_layout::Layout;
use tlx_native::fp_words;
use tlx_value::{ScalarsetLayout, SymAtom, Value};

use kernel::{collect_word_leaves, split_into_msb_segments, CompiledStage, KernelDesc, KernelPool, LeafOp};

/// Maximum group order `|G| = prod_g (|K_g|!)` handled by `SmallFactorTable`.
pub(super) const SMALL_FACTOR_MAX_ORDER: usize = 256;

/// Hard memory ceiling (`2 MiB`) on precompiled `SmallFactorTable` plans and
/// kernel pools; wider layouts exceeding this budget fall back cleanly to
/// factorized branch-and-bound search without allocating expanded tables.
const SMALL_FACTOR_MAX_BYTES: usize = 2 * 1024 * 1024;

/// Stack-allocated state buffer size for zero-TLS-borrow multi-word states.
const INLINE_STATE_WORDS: usize = 8;

/// Maximum total winner-index bytes for `TopDispatch` (`8 KiB`, L1d-resident).
const MAX_DISPATCH_WINNERS: usize = 8192;

/// Precomputed exact-minimizer dispatch entry for one value `x` of a `<= 8`-bit
/// MSB top field on word 0.
#[derive(Clone, Copy, Debug)]
struct TopEntry {
    /// Minimum top-field value achieved across the entire group (including identity).
    min_top: u8,
    /// Whether the identity permutation achieves `min_top`.
    id_wins: bool,
    /// Slice into `winners` holding every non-identity perm index achieving `min_top`.
    start: u16,
    len: u16,
}

/// Active word group metadata in a multi-word `SmallFactorTable`.
#[derive(Clone, Copy)]
struct ActiveGroup {
    offset: usize,
    words: usize,
}

/// Compiled per-group action for one permutation element.
enum GroupAction {
    Identity,
    Kernel(KernelDesc),
    Plan(PermPlan),
}

enum TableKind {
    /// 1-word plain state: all `|G| - 1` non-identity permutations execute in registers/L1.
    One(Box<[KernelDesc]>),
    /// 1-word plain state with exact `<= 8`-bit MSB top-field dispatch.
    OneDispatch { top_shift: u8, top_mask: u8, dispatch: Box<[TopEntry]>, winners: Box<[u8]>, members: Box<[KernelDesc]> },
    /// 2-word plain state: both words execute in registers/L1, skipping word 1 when word 0 loses.
    Two { first: usize, second: usize, kernels: Box<[(KernelDesc, KernelDesc)]> },
    /// 2-word plain state with exact `<= 8`-bit MSB top-field dispatch on `first` word.
    TwoDispatch {
        first: usize,
        second: usize,
        top_shift: u8,
        top_mask: u8,
        dispatch: Box<[TopEntry]>,
        winners: Box<[u8]>,
        members: Box<[(KernelDesc, KernelDesc)]>,
    },
    /// General multi-word plain state (`active_groups` evaluated narrowest-first).
    Multi {
        total_words: usize,
        groups: Box<[ActiveGroup]>,
        num_perms: usize,
        /// Flat row-major `[perm_idx * groups.len() + group_idx]`.
        actions: Box<[GroupAction]>,
    },
}

/// Precompiled flat symmetry canonicalizer for small plain-word factor groups (`2 <= |G| <= 256`).
pub(super) struct SmallFactorTable {
    pool: KernelPool,
    kind: TableKind,
}

/// Decomposed word-0 kernel for exact `<= 8`-bit MSB top-field dispatch when
/// word 0 is a multi-field `FieldGroup::Packed` word.
struct SplitWord0 {
    top_pos: BitPos,
    top_mask: u64,
    fixed_top: u64,
    stage0: Option<CompiledStage>,
    rest_fixed: u64,
    rest_stages: Vec<CompiledStage>,
}

impl SmallFactorTable {
    /// Attempt to compile a `SmallFactorTable` for `(fg, layout, factor_plans)`.
    /// Returns `None` if `|G| <= 1`, `|G| > SMALL_FACTOR_MAX_ORDER`, any variable
    /// contains `Dyn`/`Ref`/dynamic witnesses, or compilation fails.
    pub(super) fn try_compile(
        fg: &FactorGroupSpec,
        layout: &Layout,
        factor_plans: &[FactorPlan],
        var_layouts: Option<&[ScalarsetLayout]>,
    ) -> Option<Self> {
        let order = factor_group_order(fg)?;
        if order <= 1 || order > SMALL_FACTOR_MAX_ORDER || layout.words == 0 {
            return None;
        }
        if (0..layout.vars.len()).any(|i| {
            let n = layout.node(i);
            n.has_dyn_or_ref() || n.has_dynamic_witness()
        }) {
            return None;
        }

        let var_layout = |i: usize| var_layouts.and_then(|ls| ls.get(i)).unwrap_or(&ScalarsetLayout::Plain);
        let active_indices = select_active_groups(layout, factor_plans);
        if active_indices.is_empty() {
            return None;
        }
        let num_perms = order - 1;
        if estimate_table_bytes(layout, &active_indices, factor_plans, &var_layout, num_perms)
            .is_none_or(|est| est > SMALL_FACTOR_MAX_BYTES)
        {
            return None;
        }

        let mut perms = Vec::with_capacity(num_perms);
        for_each_non_identity_factor_img(fg, |img| perms.push(img.to_vec()));
        if perms.is_empty() {
            return None;
        }

        let groups: Vec<ActiveGroup> = active_indices
            .iter()
            .map(|&gi| match &layout.word_groups()[gi] {
                FieldGroup::Packed { word, .. } => ActiveGroup { offset: *word, words: 1 },
                FieldGroup::Word { offset, words, .. } => ActiveGroup { offset: *offset, words: *words },
            })
            .collect();

        let num_perms = perms.len();
        let num_groups = groups.len();
        let mut pool = KernelPool::default();

        // Fast path: 1-word or 2-word all-kernel state with optional top-field dispatch on word 0.
        if (layout.words == 1 && num_groups == 1) || (layout.words == 2 && num_groups == 2 && groups[0].words == 1 && groups[1].words == 1)
        {
            if let Some(table) = try_compile_fast_words(fg, layout, &perms, &active_indices, &groups, &var_layout) {
                return table.finalize();
            }
        }

        let mut actions = Vec::with_capacity(num_perms * num_groups);
        let mut used_bytes = size_of::<Self>()
            .saturating_add(num_groups.saturating_mul(size_of::<ActiveGroup>()))
            .saturating_add(actions.capacity().saturating_mul(size_of::<GroupAction>()));
        for img in &perms {
            let atom_perm = make_atom_perm(fg, img);
            for &gi in &active_indices {
                let action = compile_group_action(&layout.word_groups()[gi], layout, &atom_perm, &var_layout, &mut pool)?;
                if let GroupAction::Plan(plan) = &action {
                    used_bytes = used_bytes.saturating_add(plan.retained_bytes());
                }
                if used_bytes.saturating_add(pool.retained_bytes()) > SMALL_FACTOR_MAX_BYTES {
                    return None;
                }
                actions.push(action);
            }
        }
        Self {
            pool,
            kind: TableKind::Multi {
                total_words: layout.words,
                groups: groups.into_boxed_slice(),
                num_perms,
                actions: actions.into_boxed_slice(),
            },
        }
        .finalize()
    }

    /// Shrink pooled vectors to fit and verify total retained bytes stay within
    /// `SMALL_FACTOR_MAX_BYTES`.
    fn finalize(mut self) -> Option<Self> {
        self.pool.shrink_to_fit();
        (self.retained_bytes() <= SMALL_FACTOR_MAX_BYTES).then_some(self)
    }

    /// Total retained bytes across `self`, `KernelPool` capacities/tables, and
    /// variant-owned boxed slices and `PermPlan` allocations.
    pub(super) fn retained_bytes(&self) -> usize {
        let variant_bytes = match &self.kind {
            TableKind::One(kernels) => kernels.len() * size_of::<KernelDesc>(),
            TableKind::OneDispatch { dispatch, winners, members, .. } => {
                dispatch.len() * size_of::<TopEntry>() + winners.len() * size_of::<u8>() + members.len() * size_of::<KernelDesc>()
            }
            TableKind::Two { kernels, .. } => kernels.len() * size_of::<(KernelDesc, KernelDesc)>(),
            TableKind::TwoDispatch { dispatch, winners, members, .. } => {
                dispatch.len() * size_of::<TopEntry>()
                    + winners.len() * size_of::<u8>()
                    + members.len() * size_of::<(KernelDesc, KernelDesc)>()
            }
            TableKind::Multi { groups, actions, .. } => {
                let plan_bytes: usize = actions
                    .iter()
                    .map(|a| match a {
                        GroupAction::Plan(plan) => plan.retained_bytes(),
                        GroupAction::Identity | GroupAction::Kernel(_) => 0,
                    })
                    .sum();
                groups.len() * size_of::<ActiveGroup>() + actions.len() * size_of::<GroupAction>() + plan_bytes
            }
        };
        size_of::<Self>().saturating_add(self.pool.retained_bytes()).saturating_add(variant_bytes)
    }

    /// Compute the canonical orbit fingerprint of plain-word encoded state `words`.
    #[inline]
    pub(super) fn orbit_fp(&self, words: &[u64]) -> u64 {
        match &self.kind {
            TableKind::One(kernels) => {
                let w0 = words[0];
                let mut best = w0;
                for k in kernels.iter() {
                    if let Some(cand) = self.pool.eval_pruned(k, w0, best) {
                        if cand < best {
                            best = cand;
                        }
                    }
                }
                fp_words(&[best])
            }
            TableKind::OneDispatch { top_shift, top_mask, dispatch, winners, members } => {
                let w0 = words[0];
                let x = ((w0 >> *top_shift) as u8 & *top_mask) as usize;
                let entry = dispatch[x];
                let p0 = (entry.min_top as u64) << *top_shift;
                let mut best = if entry.id_wins { w0 } else { u64::MAX };
                let ws = entry.start as usize;
                for &pi in &winners[ws..ws + entry.len as usize] {
                    let k0 = &members[pi as usize];
                    if let Some(cand) = self.pool.eval_pruned_from(k0, w0, p0 | (w0 & k0.fixed_mask), best) {
                        if cand < best {
                            best = cand;
                        }
                    }
                }
                fp_words(&[best])
            }
            TableKind::Two { first, second, kernels } => {
                let (w0, w1) = (words[*first], words[*second]);
                let (mut b0, mut b1) = (w0, w1);
                for (k0, k1) in kernels.iter() {
                    if let Some(c0) = self.pool.eval_pruned(k0, w0, b0) {
                        if c0 < b0 {
                            b0 = c0;
                            b1 = self.pool.eval(k1, w1);
                        } else if c0 == b0 {
                            if let Some(c1) = self.pool.eval_pruned(k1, w1, b1) {
                                if c1 < b1 {
                                    b1 = c1;
                                }
                            }
                        }
                    }
                }
                let mut out = [0u64; 2];
                out[*first] = b0;
                out[*second] = b1;
                fp_words(&out)
            }
            TableKind::TwoDispatch { first, second, top_shift, top_mask, dispatch, winners, members } => {
                let (w0, w1) = (words[*first], words[*second]);
                let x = ((w0 >> *top_shift) as u8 & *top_mask) as usize;
                let entry = dispatch[x];
                let p0 = (entry.min_top as u64) << *top_shift;
                let (mut b0, mut b1) = if entry.id_wins { (w0, w1) } else { (u64::MAX, u64::MAX) };
                let ws = entry.start as usize;
                for &pi in &winners[ws..ws + entry.len as usize] {
                    let (k0, k1) = &members[pi as usize];
                    if let Some(c0) = self.pool.eval_pruned_from(k0, w0, p0 | (w0 & k0.fixed_mask), b0) {
                        if c0 < b0 {
                            b0 = c0;
                            b1 = self.pool.eval(k1, w1);
                        } else if c0 == b0 {
                            if let Some(c1) = self.pool.eval_pruned(k1, w1, b1) {
                                if c1 < b1 {
                                    b1 = c1;
                                }
                            }
                        }
                    }
                }
                let mut out = [0u64; 2];
                out[*first] = b0;
                out[*second] = b1;
                fp_words(&out)
            }
            TableKind::Multi { total_words, groups, num_perms, actions } => {
                let w = *total_words;
                if w <= INLINE_STATE_WORDS {
                    let mut best = [0u64; INLINE_STATE_WORDS];
                    let mut cur = [0u64; INLINE_STATE_WORDS];
                    best[..w].copy_from_slice(&words[..w]);
                    cur[..w].copy_from_slice(&words[..w]);
                    min_multi_word(&self.pool, words, groups, *num_perms, actions, &mut best[..w], &mut cur[..w]);
                    fp_words(&best[..w])
                } else {
                    super::FACTOR_SCRATCH.with(|s| {
                        let (mut best, mut cur) = {
                            let mut sc = s.borrow_mut();
                            (sc.take_words(w), sc.take_words(w))
                        };
                        best.copy_from_slice(&words[..w]);
                        cur.copy_from_slice(&words[..w]);
                        min_multi_word(&self.pool, words, groups, *num_perms, actions, &mut best, &mut cur);
                        let fp = fp_words(&best);
                        let mut sc = s.borrow_mut();
                        sc.recycle_words(cur);
                        sc.recycle_words(best);
                        fp
                    })
                }
            }
        }
    }

    #[cfg(test)]
    pub(super) fn active_word_ranges(&self) -> Vec<std::ops::Range<usize>> {
        match &self.kind {
            TableKind::One(_) | TableKind::OneDispatch { .. } => std::iter::once(0..1).collect(),
            TableKind::Two { first, second, .. } | TableKind::TwoDispatch { first, second, .. } => {
                vec![*first..*first + 1, *second..*second + 1]
            }
            TableKind::Multi { groups, .. } => groups.iter().map(|g| g.offset..g.offset + g.words).collect(),
        }
    }

    #[cfg(test)]
    pub(super) fn uses_top_dispatch(&self) -> bool {
        matches!(self.kind, TableKind::OneDispatch { .. } | TableKind::TwoDispatch { .. })
    }
}

fn select_active_groups(layout: &Layout, factor_plans: &[FactorPlan]) -> Vec<usize> {
    let mut active_indices: Vec<usize> = Vec::new();
    for (gi, group) in layout.word_groups().iter().enumerate() {
        let active = match group {
            FieldGroup::Word { index, .. } => !factor_plans[*index].is_identity(),
            FieldGroup::Packed { fields, .. } => fields.iter().any(|&(i, _)| !factor_plans[i].is_identity()),
        };
        if active {
            active_indices.push(gi);
        }
    }
    active_indices.sort_by_key(|&gi| match &layout.word_groups()[gi] {
        FieldGroup::Packed { word, .. } => (0usize, 1usize, *word),
        FieldGroup::Word { offset, words, .. } => (1usize, *words, *offset),
    });
    active_indices
}

/// Compile a 1-word or 2-word all-kernel `SmallFactorTable`, building an exact
/// `<= 8`-bit MSB top-field dispatch table on word 0 whenever it prunes.
fn try_compile_fast_words<'a>(
    fg: &FactorGroupSpec,
    layout: &Layout,
    perms: &[Vec<u16>],
    active_indices: &[usize],
    groups: &[ActiveGroup],
    var_layout: &impl Fn(usize) -> &'a ScalarsetLayout,
) -> Option<SmallFactorTable> {
    let two_words = groups.len() == 2;
    let group0 = &layout.word_groups()[active_indices[0]];
    if let Some(table) = try_compile_top_dispatch(fg, layout, perms, active_indices, groups, var_layout) {
        return Some(table);
    }

    // Flat ungrouped 1-word or 2-word kernel table.
    let mut pool = KernelPool::default();
    let mut one = Vec::with_capacity(perms.len());
    let mut two = Vec::with_capacity(perms.len());
    for img in perms {
        let atom_perm = make_atom_perm(fg, img);
        let k0 = match compile_group_action(group0, layout, &atom_perm, var_layout, &mut pool)? {
            GroupAction::Kernel(k) => k,
            GroupAction::Identity => pool.identity_desc(),
            GroupAction::Plan(_) => return None,
        };
        if two_words {
            let k1 = match compile_group_action(&layout.word_groups()[active_indices[1]], layout, &atom_perm, var_layout, &mut pool)? {
                GroupAction::Kernel(k) => k,
                GroupAction::Identity => pool.identity_desc(),
                GroupAction::Plan(_) => return None,
            };
            two.push((k0, k1));
        } else {
            one.push(k0);
        }
    }
    let kind = if two_words {
        TableKind::Two { first: groups[0].offset, second: groups[1].offset, kernels: two.into_boxed_slice() }
    } else {
        TableKind::One(one.into_boxed_slice())
    };
    Some(SmallFactorTable { pool, kind })
}

fn try_compile_top_dispatch<'a>(
    fg: &FactorGroupSpec,
    layout: &Layout,
    perms: &[Vec<u16>],
    active_indices: &[usize],
    groups: &[ActiveGroup],
    var_layout: &impl Fn(usize) -> &'a ScalarsetLayout,
) -> Option<SmallFactorTable> {
    let two_words = groups.len() == 2;
    let group0 = &layout.word_groups()[active_indices[0]];
    let FieldGroup::Packed { fields, .. } = group0 else { return None };
    if fields.len() < 2
        || fields[0].1.bits > 8
        || perms.len() > u8::MAX as usize
        || !fields[1..].iter().all(|&(_, p)| p.shift + p.bits <= fields[0].1.shift)
    {
        return None;
    }

    let mut pool = KernelPool::default();
    let mut splits: Vec<(SplitWord0, KernelDesc)> = Vec::with_capacity(perms.len());
    for img in perms {
        let atom_perm = make_atom_perm(fg, img);
        let sw0 = compile_split_packed(group0, layout, &atom_perm, var_layout, &mut pool)?;
        if sw0.stage0.as_ref().is_some_and(CompiledStage::has_wide_luts) {
            return None;
        }
        let k1 = if two_words {
            match compile_group_action(&layout.word_groups()[active_indices[1]], layout, &atom_perm, var_layout, &mut pool)? {
                GroupAction::Kernel(k) => k,
                GroupAction::Identity => pool.identity_desc(),
                GroupAction::Plan(_) => return None,
            }
        } else {
            pool.identity_desc()
        };
        splits.push((sw0, k1));
    }
    if !splits.iter().any(|(sw, _)| sw.stage0.is_some()) {
        return None;
    }

    let top_pos = splits[0].0.top_pos;
    let top_mask = splits[0].0.top_mask;
    let top_mask_u8 = bit_mask(top_pos.bits) as u8;
    let domain = 1usize << top_pos.bits;
    let mut dispatch = Vec::with_capacity(domain);
    let mut winners: Vec<u8> = Vec::new();
    let mut y_vals = vec![0u8; splits.len()];

    for x in 0..domain {
        let w_syn = (x as u64) << top_pos.shift;
        let mut min_top = x as u8;
        for (pi, (sw, _)) in splits.iter().enumerate() {
            let mut acc = w_syn & sw.fixed_top;
            if let Some(cs) = &sw.stage0 {
                acc = pool.eval_compiled_top(cs, w_syn, acc);
            }
            let y = ((acc >> top_pos.shift) as u8) & top_mask_u8;
            y_vals[pi] = y;
            if y < min_top {
                min_top = y;
            }
        }
        let id_wins = (x as u8) == min_top;
        let start = winners.len();
        for (pi, &y) in y_vals.iter().enumerate() {
            if y == min_top {
                winners.push(pi as u8);
            }
        }
        if winners.len() > MAX_DISPATCH_WINNERS {
            return None;
        }
        dispatch.push(TopEntry { min_top, id_wins, start: start as u16, len: (winners.len() - start) as u16 });
    }
    if winners.len() >= domain * perms.len() {
        return None;
    }

    let mut members_one = Vec::with_capacity(perms.len());
    let mut members_two = Vec::with_capacity(perms.len());
    for (sw, k1) in splits {
        let k0 = pool.push_compiled_kernel(sw.rest_fixed, sw.rest_stages, top_mask);
        if two_words {
            members_two.push((k0, k1));
        } else {
            members_one.push(k0);
        }
    }
    let kind = if two_words {
        TableKind::TwoDispatch {
            first: groups[0].offset,
            second: groups[1].offset,
            top_shift: top_pos.shift,
            top_mask: top_mask_u8,
            dispatch: dispatch.into_boxed_slice(),
            winners: winners.into_boxed_slice(),
            members: members_two.into_boxed_slice(),
        }
    } else {
        TableKind::OneDispatch {
            top_shift: top_pos.shift,
            top_mask: top_mask_u8,
            dispatch: dispatch.into_boxed_slice(),
            winners: winners.into_boxed_slice(),
            members: members_one.into_boxed_slice(),
        }
    };
    Some(SmallFactorTable { pool, kind })
}

fn compile_split_packed<'a>(
    group: &FieldGroup,
    layout: &Layout,
    perm: &AtomPerm,
    var_layout: &impl Fn(usize) -> &'a ScalarsetLayout,
    pool: &mut KernelPool,
) -> Option<SplitWord0> {
    let FieldGroup::Packed { fields, .. } = group else { return None };
    let &(var0, pos0) = fields.first()?;
    let top_mask = pos0.shifted_mask();

    let mut fixed_top = 0u64;
    let plan0 = PermPlan::compile_with_layout(&layout.vars[var0], perm, var_layout(var0))?;
    let stage0 = if plan0.is_identity() {
        fixed_top = top_mask;
        None
    } else {
        let mut seg0 = Vec::new();
        if !collect_word_leaves(&plan0, pos0.shift, pos0.bits, &mut fixed_top, &mut seg0) {
            return None;
        }
        debug_assert_eq!(fixed_top & !top_mask, 0);
        if seg0.is_empty() {
            None
        } else {
            let cs = pool.compile_segment(seg0);
            debug_assert_eq!(cs.dst_mask & !top_mask, 0);
            Some(cs)
        }
    };

    let mut rest_fixed = 0u64;
    let mut rest_stages = Vec::with_capacity(fields.len() - 1);
    for &(var_idx, pos) in &fields[1..] {
        debug_assert!(pos.shift + pos.bits <= pos0.shift);
        let plan = PermPlan::compile_with_layout(&layout.vars[var_idx], perm, var_layout(var_idx))?;
        if plan.is_identity() {
            rest_fixed |= pos.shifted_mask();
        } else {
            let mut seg = Vec::new();
            if !collect_word_leaves(&plan, pos.shift, pos.bits, &mut rest_fixed, &mut seg) {
                return None;
            }
            if !seg.is_empty() {
                rest_stages.push(pool.compile_segment(seg));
            }
        }
    }
    debug_assert_eq!(rest_fixed & top_mask, 0);
    Some(SplitWord0 { top_pos: pos0, top_mask, fixed_top, stage0, rest_fixed, rest_stages })
}

fn min_multi_word(
    pool: &KernelPool,
    words: &[u64],
    groups: &[ActiveGroup],
    num_perms: usize,
    actions: &[GroupAction],
    best: &mut [u64],
    cur: &mut [u64],
) {
    let ng = groups.len();
    'perm: for p in 0..num_perms {
        let base = p * ng;
        let mut less = false;
        for (gi, g) in groups.iter().enumerate() {
            let off = g.offset;
            let len = g.words;
            match &actions[base + gi] {
                GroupAction::Identity => {
                    let src_slice = &words[off..off + len];
                    if !less {
                        match src_slice.cmp(&best[off..off + len]) {
                            Ordering::Greater => continue 'perm,
                            Ordering::Less => {
                                less = true;
                                cur[off..off + len].copy_from_slice(src_slice);
                            }
                            Ordering::Equal => cur[off..off + len].copy_from_slice(src_slice),
                        }
                    } else {
                        cur[off..off + len].copy_from_slice(src_slice);
                    }
                }
                GroupAction::Kernel(k) => {
                    if !less {
                        let Some(v) = pool.eval_pruned(k, words[off], best[off]) else {
                            continue 'perm;
                        };
                        match v.cmp(&best[off]) {
                            Ordering::Greater => continue 'perm,
                            Ordering::Less => {
                                less = true;
                                cur[off] = v;
                            }
                            Ordering::Equal => cur[off] = v,
                        }
                    } else {
                        cur[off] = pool.eval(k, words[off]);
                    }
                }
                GroupAction::Plan(plan) => {
                    plan.apply(&words[off..off + len], &mut cur[off..off + len]);
                    if !less {
                        match cur[off..off + len].cmp(&best[off..off + len]) {
                            Ordering::Greater => continue 'perm,
                            Ordering::Less => less = true,
                            Ordering::Equal => {}
                        }
                    }
                }
            }
        }
        if less {
            for g in groups {
                let r = g.offset..g.offset + g.words;
                best[r.clone()].copy_from_slice(&cur[r]);
            }
        }
    }
}

/// Checked group order `prod_g (|K_g|!)`, returning `None` on overflow or exceeding `SMALL_FACTOR_MAX_ORDER`.
fn factor_group_order(fg: &FactorGroupSpec) -> Option<usize> {
    let mut order = 1usize;
    for f in fg.factors.iter() {
        let n = f.keys.len();
        for k in 2..=n {
            order = order.checked_mul(k)?;
            if order > SMALL_FACTOR_MAX_ORDER {
                return None;
            }
        }
    }
    Some(order)
}

fn make_atom_perm(fg: &FactorGroupSpec, img: &[u16]) -> AtomPerm {
    let mut pairs: Vec<(SymAtom, Value)> = Vec::with_capacity(fg.total_keys);
    for f in fg.factors.iter() {
        for (k, &atom) in f.keys.iter().enumerate() {
            let t = img[f.offset + k] as usize;
            if t != k {
                pairs.push((atom, f.keys[t].to_value()));
            }
        }
    }
    Arc::new(move |v: &Value| {
        if let Some(a) = SymAtom::from_any_value(v) {
            if let Some((_, dst)) = pairs.iter().find(|(src, _)| *src == a) {
                return dst.clone();
            }
        }
        v.clone()
    })
}

fn compile_group_action<'a>(
    group: &FieldGroup,
    layout: &Layout,
    perm: &AtomPerm,
    var_layout: &impl Fn(usize) -> &'a ScalarsetLayout,
    pool: &mut KernelPool,
) -> Option<GroupAction> {
    match group {
        FieldGroup::Word { index, words, .. } => {
            let shape = &layout.vars[*index];
            let plan = PermPlan::compile_with_layout(shape, perm, var_layout(*index))?;
            if plan.is_identity() {
                return Some(GroupAction::Identity);
            }
            if *words == 1 {
                let mut fixed_mask = 0u64;
                let mut leaves = Vec::new();
                let width = tlx_layout::pack::pack_bits(shape).unwrap_or(64);
                if collect_word_leaves(&plan, 0, width, &mut fixed_mask, &mut leaves) {
                    let segments = split_into_msb_segments(leaves);
                    return Some(GroupAction::Kernel(pool.push_kernel(fixed_mask, segments)));
                }
            }
            Some(GroupAction::Plan(plan))
        }
        FieldGroup::Packed { fields, .. } => {
            let mut fixed_mask = 0u64;
            let mut segments: Vec<Vec<LeafOp>> = Vec::with_capacity(fields.len());
            let mut all_id = true;
            for &(var_idx, pos) in fields.iter() {
                let plan = PermPlan::compile_with_layout(&layout.vars[var_idx], perm, var_layout(var_idx))?;
                if plan.is_identity() {
                    fixed_mask |= pos.shifted_mask();
                } else {
                    all_id = false;
                    let mut seg = Vec::new();
                    if !collect_word_leaves(&plan, pos.shift, pos.bits, &mut fixed_mask, &mut seg) {
                        return None;
                    }
                    if !seg.is_empty() {
                        segments.push(seg);
                    }
                }
            }
            if all_id {
                Some(GroupAction::Identity)
            } else {
                Some(GroupAction::Kernel(pool.push_kernel(fixed_mask, segments)))
            }
        }
    }
}

/// Conservative pre-allocation upper-bound estimate (in bytes) for expanding
/// `num_perms` permutations of every active group in `layout`. Returns `None`
/// on overflow so callers reject wide layouts before allocating any `PermPlan`.
fn estimate_table_bytes<'a>(
    layout: &Layout,
    active_indices: &[usize],
    factor_plans: &[FactorPlan],
    var_layout: &impl Fn(usize) -> &'a ScalarsetLayout,
    num_perms: usize,
) -> Option<usize> {
    let mut per_perm = 0usize;
    for &gi in active_indices {
        match &layout.word_groups()[gi] {
            FieldGroup::Word { index, .. } => {
                per_perm = per_perm.checked_add(PermPlan::estimate_bytes(&layout.vars[*index], var_layout(*index))?)?;
            }
            FieldGroup::Packed { fields, .. } => {
                for &(var_idx, _) in fields.iter() {
                    if !factor_plans[var_idx].is_identity() {
                        per_perm = per_perm.checked_add(PermPlan::estimate_bytes(&layout.vars[var_idx], var_layout(var_idx))?)?;
                    }
                }
            }
        }
    }
    let actions_overhead = num_perms.checked_mul(active_indices.len())?.checked_mul(std::mem::size_of::<GroupAction>())?;
    num_perms.checked_mul(per_perm)?.checked_add(actions_overhead)
}
