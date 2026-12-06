//! Map family of the closure compiler: `MapGet`, `MapPut`, `MapBuild` and
//! `MapMerge` (moved verbatim from `encoded.rs`).

use super::super::super::words;
use super::super::Code;
use super::*;
use crate::ir::*;

impl<'c> Compiler<'c> {
    /// The map family.
    pub(super) fn map_expr(&mut self, e: &Expr) -> C<Code> {
        let ty = e.ty;
        Ok(match &*e.kind {
            ExprKind::MapGet { base, rank } => self.map_get(base, rank)?,
            ExprKind::MapPut { base, rank, value, plan } => self.map_put(ty, base, rank, value, plan)?,
            ExprKind::MapDel { base, rank, witness } => self.map_del(ty, base, rank, *witness)?,
            ExprKind::SortedMapGet { base, key } => self.sorted_map_get(base, key)?,
            ExprKind::SortedMapMember { base, key } => self.sorted_map_member(base, key)?,
            ExprKind::SortedMapPut { base, key, value, plan } => self.sorted_map_put(ty, base, key, value, plan)?,
            ExprKind::SortedMapDel { base, key, witness } => self.sorted_map_del(ty, base, key, *witness)?,
            ExprKind::SortedMapBuild { bind, set, key, value, witness } => self.sorted_map_build(ty, *bind, set, key, value, *witness)?,
            ExprKind::SortedMapMerge(a, b) => self.sorted_map_merge(ty, a, b)?,
            ExprKind::SortedMapDom(m) => self.sorted_map_dom(ty, m)?,
            ExprKind::MapBuild { bind, set, rank, value, witness } => {
                let MapDims { universe: u, bitset_words: bw, slot } = self.map_dims(ty)?;
                let n = self.words(ty)?;
                let src = self.src(set, false)?;
                let bind = self.slots[*bind as usize];
                let r = self.int_(rank)?;
                let (v, _) = self.enc(value)?;
                let witness = *witness;
                let out = self.alloc(n);
                self.fresh(
                    Box::new(move |fx| {
                        fx.fr.w[out..out + n].fill(0);
                        if let Some(wv) = witness {
                            fx.fr.w[out + n - 1] = wv;
                        }
                        src.run(fx, bind, &mut |fx| {
                            let r = r(fx)?;
                            if r < 0 || r as usize >= u {
                                return err("function argument outside the layout");
                            }
                            let lv = v.at(fx)?;
                            words::bit_set(&mut fx.fr.w[out..out + bw], r as usize);
                            match slot {
                                SlotLayout::Words(w) => {
                                    fx.copy_to(lv, out + bw + r as usize * w, w);
                                }
                                SlotLayout::Bits(bits) => {
                                    let val = fx.word(lv, 0);
                                    SlotLayout::insert(bits, &mut fx.fr.w[out + bw..out + n], r as usize, val);
                                }
                                SlotLayout::SubWord { .. } => unreachable!("Map uses SlotLayout::of"),
                            }
                            Ok(true)
                        })?;
                        Ok(Loc::frame(out))
                    }),
                    n,
                    out,
                )
            }
            ExprKind::MapMerge(a, b) => {
                let d @ MapDims { bitset_words: bw, slot, .. } = self.map_dims(ty)?;
                let n = self.words(ty)?;
                let dyn_witness = n > d.words();
                let (a, _) = self.enc(a)?;
                let (b, _) = self.enc(b)?;
                let fstage = self.alloc(n);
                let out = self.alloc(n);
                self.fresh(
                    Box::new(move |fx| {
                        let lf = a.at(fx)?;
                        fx.copy_to(lf, fstage, n);
                        let lm = b.at(fx)?;
                        fx.copy_to(lm, out, n);
                        let (lo, hi) = fx.fr.w.split_at_mut(out);
                        let f = &lo[fstage..fstage + n];
                        let m = &mut hi[..n];
                        for r in words::bit_ranks(&f[..bw]) {
                            words::bit_set(m, r);
                            match slot {
                                SlotLayout::Words(w) => {
                                    let off = bw + r * w;
                                    m[off..off + w].copy_from_slice(&f[off..off + w]);
                                }
                                SlotLayout::Bits(bits) => {
                                    let val = SlotLayout::extract(bits, &f[bw..], r);
                                    SlotLayout::insert(bits, &mut m[bw..], r, val);
                                }
                                SlotLayout::SubWord { .. } => unreachable!("Map uses SlotLayout::of"),
                            }
                        }
                        if dyn_witness {
                            m[n - 1] = 1;
                        }
                        Ok(Loc::frame(out))
                    }),
                    n,
                    out,
                )
            }
            _ => unreachable!("not a map expression"),
        })
    }

    fn map_get(&mut self, base: &Expr, rank: &Expr) -> C<Code> {
        let MapDims { universe: u, bitset_words: bw, slot } = self.map_dims(base.ty)?;
        let (b, _) = self.enc(base)?;
        let r = self.int_(rank)?;
        Ok(match slot {
            SlotLayout::Words(w) => Code::E(
                Box::new(move |fx| {
                    let m = b.at(fx)?;
                    let r = r(fx)?;
                    if r < 0 || r as usize >= u || (fx.word(m, r as usize / 64) >> (r % 64)) & 1 == 0 {
                        return err(NOT_IN_DOMAIN);
                    }
                    Ok(m.plus(bw + r as usize * w))
                }),
                w,
            ),
            SlotLayout::Bits(bits) => {
                let out = self.alloc(1);
                self.fresh(
                    Box::new(move |fx| {
                        let m = b.at(fx)?;
                        let r = r(fx)?;
                        if r < 0 || r as usize >= u || (fx.word(m, r as usize / 64) >> (r % 64)) & 1 == 0 {
                            return err(NOT_IN_DOMAIN);
                        }
                        let (sw, sh) = SlotLayout::bit_pos(bits, r as usize);
                        fx.fr.w[out] = tlx_layout::layout::extract_bits(fx.word(m, bw + sw), sh, bits);
                        Ok(Loc::frame(out))
                    }),
                    1,
                    out,
                )
            }
            SlotLayout::SubWord { .. } => unreachable!("Map uses SlotLayout::of"),
        })
    }

    fn map_put(&mut self, ty: Ty, base: &Expr, rank: &Expr, value: &Expr, plan: &MapPutPlan) -> C<Code> {
        let d @ MapDims { universe: u, bitset_words: bw, slot } = self.map_dims(ty)?;
        let n = self.words(ty)?;
        let dyn_witness = n > d.words();
        let r = self.int_(rank)?;
        let (b, _) = self.enc(base)?;
        let place = self.last;
        let (v, _) = self.enc(value)?;
        let insert = plan.inserts();
        let insert_witness = plan.insert_witness;
        let reject_empty = plan.reject_when_empty.clone();
        let reject_canon = plan.reject_when_canonical.clone();
        let out = self.out_slot(place, n);
        Ok(self.fresh(
            Box::new(move |fx| {
                let r = r(fx)?;
                let l = b.at(fx)?;
                fx.copy_to(l, out, n);
                let inside = r >= 0 && (r as usize) < u;
                if insert && !inside {
                    return err("function argument outside the layout");
                }
                if inside && (insert || words::bit_test(&fx.fr.w[out..out + bw], r)) {
                    let lv = v.at(fx)?;
                    words::bit_set(&mut fx.fr.w[out..out + bw], r as usize);
                    match slot {
                        SlotLayout::Words(w) => {
                            fx.copy_to(lv, out + bw + r as usize * w, w);
                        }
                        SlotLayout::Bits(bits) => {
                            let val = fx.word(lv, 0);
                            SlotLayout::insert(bits, &mut fx.fr.w[out + bw..out + n], r as usize, val);
                        }
                        SlotLayout::SubWord { .. } => unreachable!("Map uses SlotLayout::of"),
                    }
                    if let Some(wv) = insert_witness {
                        fx.fr.w[out + n - 1] = wv;
                    }
                } else if !insert && (!dyn_witness || fx.fr.w[out + n - 1] == 0) {
                    let ru = r as u64;
                    if r >= 0
                        && (reject_canon.iter().any(|range| range.contains(&ru))
                            || (reject_empty.iter().any(|range| range.contains(&ru)) && fx.fr.w[out..out + bw].iter().all(|w| *w == 0)))
                    {
                        return err("Attempted to access tuple at a non integral index");
                    }
                }
                Ok(Loc::frame(out))
            }),
            n,
            out,
        ))
    }

    fn map_del(&mut self, ty: Ty, base: &Expr, rank: &Expr, witness: Option<u64>) -> C<Code> {
        let MapDims { universe: u, bitset_words: bw, slot } = self.map_dims(ty)?;
        let n = self.words(ty)?;
        let (b, _) = self.enc(base)?;
        let place = self.last;
        let r = self.int_(rank)?;
        let out = self.out_slot(place, n);
        Ok(self.fresh(
            Box::new(move |fx| {
                let l = b.at(fx)?;
                let r = r(fx)?;
                fx.copy_to(l, out, n);
                if r >= 0 && (r as usize) < u && words::bit_test(&fx.fr.w[out..out + bw], r) {
                    let ru = r as usize;
                    words::bit_clear(&mut fx.fr.w[out..out + bw], ru);
                    match slot {
                        SlotLayout::Words(w) => {
                            fx.fr.w[out + bw + ru * w..out + bw + (ru + 1) * w].fill(0);
                        }
                        SlotLayout::Bits(bits) => {
                            SlotLayout::insert(bits, &mut fx.fr.w[out + bw..out + n], ru, 0);
                        }
                        SlotLayout::SubWord { .. } => unreachable!("Map uses SlotLayout::of"),
                    }
                }
                if let Some(wv) = witness {
                    fx.fr.w[out + n - 1] = wv;
                }
                Ok(Loc::frame(out))
            }),
            n,
            out,
        ))
    }

    fn sorted_map_del(&mut self, ty: Ty, base: &Expr, key: &Expr, witness: Option<u64>) -> C<Code> {
        let d = self.sorted_map_dims(ty)?;
        let n = self.words(ty)?;
        let (kw, rw) = (d.key_words, d.range_words);
        let (b, _) = self.enc(base)?;
        let (k, _) = self.enc(key)?;
        let kstage = self.alloc(kw);
        let mstage = self.alloc(n);
        let out = self.alloc(n);
        Ok(self.fresh(
            Box::new(move |fx| {
                let lm = b.at(fx)?;
                fx.copy_to(lm, mstage, n);
                let lk = k.at(fx)?;
                fx.copy_to(lk, kstage, kw);
                let (lo, hi) = fx.fr.w.split_at_mut(out);
                crate::exec::encops::sorted_map_del(&mut hi[..n], &lo[mstage..mstage + n], &lo[kstage..kstage + kw], kw, rw);
                if let Some(wv) = witness {
                    hi[n - 1] = wv;
                }
                Ok(Loc::frame(out))
            }),
            n,
            out,
        ))
    }

    fn sorted_map_get(&mut self, base: &Expr, key: &Expr) -> C<Code> {
        let d = self.sorted_map_dims(base.ty)?;
        let n = self.words(base.ty)?;
        let (kw, rw, ew) = (d.key_words, d.range_words, d.entry_words());
        let (b, _) = self.enc(base)?;
        let (k, _) = self.enc(key)?;
        Ok(Code::E(
            Box::new(move |fx| {
                let m = b.at(fx)?;
                let lk = k.at(fx)?;
                let Some(idx) = crate::exec::encops::sorted_map_find(fx.get(m, n), fx.get(lk, kw), kw, rw) else {
                    return err(NOT_IN_DOMAIN);
                };
                Ok(m.plus(1 + idx * ew + kw))
            }),
            rw,
        ))
    }

    fn sorted_map_member(&mut self, base: &Expr, key: &Expr) -> C<Code> {
        let d = self.sorted_map_dims(base.ty)?;
        let n = self.words(base.ty)?;
        let (kw, rw) = (d.key_words, d.range_words);
        let (b, _) = self.enc(base)?;
        let (k, _) = self.enc(key)?;
        Ok(Code::B(Box::new(move |fx| {
            let m = b.at(fx)?;
            let lk = k.at(fx)?;
            Ok(crate::exec::encops::sorted_map_find(fx.get(m, n), fx.get(lk, kw), kw, rw).is_some())
        })))
    }

    fn sorted_map_put(&mut self, ty: Ty, base: &Expr, key: &Expr, value: &Expr, plan: &SortedMapPutPlan) -> C<Code> {
        let d = self.sorted_map_dims(ty)?;
        let n = self.words(ty)?;
        let (kw, rw, ew, max_card) = (d.key_words, d.range_words, d.entry_words(), d.max_card as u64);
        let dyn_witness = n > d.words();
        let (b, _) = self.enc(base)?;
        let (k, _) = self.enc(key)?;
        let (v, _) = self.enc(value)?;
        let insert = plan.inserts();
        let overwrite = plan.overwrite;
        let insert_witness = plan.insert_witness;
        let reject_canon = plan.reject_when_canonical;
        let reject_empty = plan.reject_when_empty;
        let kstage = self.alloc(kw);
        let vstage = self.alloc(rw);
        let mstage = self.alloc(n);
        let out = self.alloc(n);
        Ok(self.fresh(
            Box::new(move |fx| {
                let lm = b.at(fx)?;
                fx.copy_to(lm, mstage, n);
                let lk = k.at(fx)?;
                fx.copy_to(lk, kstage, kw);
                if insert {
                    let lv = v.at(fx)?;
                    if rw > 0 {
                        fx.copy_to(lv, vstage, rw);
                    }
                    let (lo, hi) = fx.fr.w.split_at_mut(out);
                    let ok = crate::exec::encops::sorted_map_insert(
                        &mut hi[..n],
                        &lo[mstage..mstage + n],
                        &lo[kstage..kstage + kw],
                        &lo[vstage..vstage + rw],
                        kw,
                        rw,
                        max_card,
                        overwrite,
                    );
                    if !ok {
                        return err("map larger than the layout allows");
                    }
                    if let Some(wv) = insert_witness {
                        hi[n - 1] = wv;
                    }
                } else {
                    let (lo, hi) = fx.fr.w.split_at_mut(out);
                    hi[..n].copy_from_slice(&lo[mstage..mstage + n]);
                    let found = crate::exec::encops::sorted_map_find(&hi[..n], &lo[kstage..kstage + kw], kw, rw);
                    if let Some(idx) = found {
                        let lv = v.at(fx)?;
                        if rw > 0 {
                            fx.copy_to(lv, out + 1 + idx * ew + kw, rw);
                        }
                    } else if (!dyn_witness || hi[n - 1] == 0) && (reject_canon || (reject_empty && hi[0] == 0)) {
                        return err("Attempted to access tuple at a non integral index");
                    }
                }
                Ok(Loc::frame(out))
            }),
            n,
            out,
        ))
    }

    fn sorted_map_build(&mut self, ty: Ty, bind: Temp, set: &Expr, key: &Expr, value: &Expr, witness: Option<u64>) -> C<Code> {
        let d = self.sorted_map_dims(ty)?;
        let n = self.words(ty)?;
        let (kw, rw, max_card) = (d.key_words, d.range_words, d.max_card as u64);
        let src = self.src(set, false)?;
        let bind = self.slots[bind as usize];
        let (k, _) = self.enc(key)?;
        let (v, _) = self.enc(value)?;
        let kstage = self.alloc(kw);
        let vstage = self.alloc(rw);
        let out = self.alloc(n);
        Ok(self.fresh(
            Box::new(move |fx| {
                fx.fr.w[out..out + n].fill(0);
                if let Some(wv) = witness {
                    fx.fr.w[out + n - 1] = wv;
                }
                src.run(fx, bind, &mut |fx| {
                    let lk = k.at(fx)?;
                    fx.copy_to(lk, kstage, kw);
                    let lv = v.at(fx)?;
                    if rw > 0 {
                        fx.copy_to(lv, vstage, rw);
                    }
                    let (lo, hi) = fx.fr.w.split_at_mut(out);
                    let ok = crate::exec::encops::sorted_map_add(
                        &mut hi[..n],
                        &lo[kstage..kstage + kw],
                        &lo[vstage..vstage + rw],
                        kw,
                        rw,
                        max_card,
                    );
                    if !ok {
                        return err("map larger than the layout allows");
                    }
                    Ok(true)
                })?;
                Ok(Loc::frame(out))
            }),
            n,
            out,
        ))
    }

    fn sorted_map_merge(&mut self, ty: Ty, a: &Expr, b: &Expr) -> C<Code> {
        let d = self.sorted_map_dims(ty)?;
        let n = self.words(ty)?;
        let (kw, rw, max_card) = (d.key_words, d.range_words, d.max_card as u64);
        let dyn_witness = n > d.words();
        let (a, _) = self.enc(a)?;
        let (b, _) = self.enc(b)?;
        let astage = self.alloc(n);
        let bstage = self.alloc(n);
        let out = self.alloc(n);
        Ok(self.fresh(
            Box::new(move |fx| {
                let la = a.at(fx)?;
                fx.copy_to(la, astage, n);
                let lb = b.at(fx)?;
                fx.copy_to(lb, bstage, n);
                let (lo, hi) = fx.fr.w.split_at_mut(out);
                let ok =
                    crate::exec::encops::sorted_map_merge(&mut hi[..n], &lo[astage..astage + n], &lo[bstage..bstage + n], kw, rw, max_card);
                if !ok {
                    return err("map larger than the layout allows");
                }
                if dyn_witness {
                    hi[n - 1] = 1;
                }
                Ok(Loc::frame(out))
            }),
            n,
            out,
        ))
    }

    fn sorted_map_dom(&mut self, ty: Ty, m: &Expr) -> C<Code> {
        let d = self.sorted_map_dims(m.ty)?;
        let mn = self.words(m.ty)?;
        let out_n = self.words(ty)?;
        let (kw, rw) = (d.key_words, d.range_words);
        let (m, _) = self.enc(m)?;
        let mstage = self.alloc(mn);
        let out = self.alloc(out_n);
        Ok(self.fresh(
            Box::new(move |fx| {
                let lm = m.at(fx)?;
                fx.copy_to(lm, mstage, mn);
                let (lo, hi) = fx.fr.w.split_at_mut(out);
                crate::exec::encops::sorted_map_dom(&mut hi[..out_n], &lo[mstage..mstage + mn], kw, rw);
                Ok(Loc::frame(out))
            }),
            out_n,
            out,
        ))
    }
}
