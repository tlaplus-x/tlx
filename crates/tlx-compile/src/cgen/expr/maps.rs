//! C generation of the map family of encoded expressions: `MapGet`,
//! `MapPut`, `MapBuild` and `MapMerge` (moved verbatim from `encoded.rs`).

use tlx_layout::layout::MapDims;

use super::super::{no, CGen, R};
use crate::ir::*;

impl CGen<'_> {
    /// The map family.
    pub(super) fn map_expr(&mut self, e: &Expr) -> R<String> {
        Ok(match &*e.kind {
            ExprKind::MapGet { base, rank } => {
                let MapDims { universe: u, bitset_words: bw, slot } = self.map_dims(base.ty)?;
                let (b, r) = (self.expr(base)?, self.int_expr(rank)?);
                let k = self.fresh();
                match slot {
                    SlotLayout::Words(w) => format!(
                        "({{ const uint64_t *m{k} = {b}; int64_t r{k} = {r}; if (!tlx_bit(m{k}, {bw}, r{k}) || r{k} >= {u}) return TLX_ERR; m{k} + {bw} + r{k} * {w}; }})"
                    ),
                    SlotLayout::Bits(bits) => {
                        let buf = self.buf(1);
                        format!(
                            "({{ const uint64_t *m{k} = {b}; int64_t r{k} = {r}; if (!tlx_bit(m{k}, {bw}, r{k}) || r{k} >= {u}) return TLX_ERR; {buf}[0] = tlx_sget(m{k} + {bw}, {bits}, (uint64_t)r{k}); (const uint64_t *){buf}; }})"
                        )
                    }
                    SlotLayout::SubWord { .. } => unreachable!("Map uses SlotLayout::of"),
                }
            }
            ExprKind::MapPut { base, rank, value, plan } => {
                let insert = plan.inserts();
                let Ty::Enc(rsid) = value.ty else { return no("boxed map entry") };
                let d @ MapDims { universe: u, bitset_words: bw, slot } = self.map_dims(e.ty)?;
                let (n, buf) = self.result_buf(e.ty, "boxed map")?;
                let dyn_witness = n > d.words();
                let (b, r, v) = (self.expr(base)?, self.int_expr(rank)?, self.encoded(value, rsid)?);
                let k = self.fresh();
                let (cond, set_w) = if insert {
                    let set_w = match plan.insert_witness {
                        Some(wv) => format!(" {buf}[{}] = {wv}ULL;", n - 1),
                        None => String::new(),
                    };
                    (format!("r{k} >= 0 && r{k} < {u}"), set_w)
                } else {
                    (format!("tlx_bit({buf}, {bw}, r{k}) && r{k} < {u}"), String::new())
                };
                let miss = if insert {
                    "else return TLX_ERR;".to_owned()
                } else if plan.reject_when_canonical.is_empty() && plan.reject_when_empty.is_empty() {
                    String::new()
                } else {
                    let range_expr = |ranks: &[std::ops::Range<u64>]| {
                        ranks.iter().map(|r| format!("(r{k} >= {} && r{k} < {})", r.start, r.end)).collect::<Vec<_>>().join(" || ")
                    };
                    let mut checks = Vec::new();
                    if !plan.reject_when_canonical.is_empty() {
                        checks.push(format!("({})", range_expr(&plan.reject_when_canonical)));
                    }
                    if !plan.reject_when_empty.is_empty() {
                        let empty = (0..bw).map(|i| format!("{buf}[{i}] == 0")).collect::<Vec<_>>().join(" && ");
                        checks.push(format!("(({}) && ({empty}))", range_expr(&plan.reject_when_empty)));
                    }
                    let reject = checks.join(" || ");
                    if dyn_witness {
                        format!("else if ({buf}[{}] == 0 && ({reject})) return TLX_ERR;", n - 1)
                    } else {
                        format!("else if ({reject}) return TLX_ERR;")
                    }
                };
                let write_slot = match slot {
                    SlotLayout::Words(w) => format!("memcpy({buf} + {bw} + r{k} * {w}, v{k}, {w} * 8);"),
                    SlotLayout::Bits(bits) => format!("tlx_sset({buf} + {bw}, {bits}, (uint64_t)r{k}, v{k}[0]);"),
                    SlotLayout::SubWord { .. } => unreachable!("Map uses SlotLayout::of"),
                };
                format!(
                    "({{ int64_t r{k} = {r}; memcpy({buf}, {b}, {n} * 8); if ({cond}) {{ const uint64_t *v{k} = {v}; {buf}[r{k} >> 6] |= 1ULL << (r{k} & 63); {write_slot}{set_w} }} {miss} (const uint64_t *){buf}; }})"
                )
            }
            ExprKind::MapBuild { bind, set, rank, value, witness } => {
                let Ty::Enc(rsid) = value.ty else { return no("boxed map entry") };
                let MapDims { universe: u, bitset_words: bw, slot } = self.map_dims(e.ty)?;
                let (n, buf) = self.result_buf(e.ty, "boxed map")?;
                let h0 = self.loop_start(set)?;
                let (r, v) = (self.int_expr(rank)?, self.encoded(value, rsid)?);
                let k = self.fresh();
                let write_slot = match slot {
                    SlotLayout::Words(w) => format!("memcpy({buf} + {bw} + r{k} * {w}, v{k}, {w} * 8);"),
                    SlotLayout::Bits(bits) => format!("tlx_sset({buf} + {bw}, {bits}, (uint64_t)r{k}, v{k}[0]);"),
                    SlotLayout::SubWord { .. } => unreachable!("Map uses SlotLayout::of"),
                };
                let body = format!(
                    "      {{ int64_t r{k} = {r}; if (r{k} < 0 || r{k} >= {u}) return TLX_ERR; const uint64_t *v{k} = {v}; {buf}[r{k} >> 6] |= 1ULL << (r{k} & 63); {write_slot} }}\n"
                );
                let lp = self.foreach(*bind, set, &body, 3, h0, None, None)?;
                let set_w = match witness {
                    Some(wv) if *wv != 0 => format!(" {buf}[{}] = {wv}ULL;", n - 1),
                    _ => String::new(),
                };
                format!("({{ memset({buf}, 0, {n} * 8);{set_w} {{\n{lp} }} (const uint64_t *){buf}; }})")
            }
            ExprKind::MapMerge(a, b) => {
                let d @ MapDims { bitset_words: bw, slot, .. } = self.map_dims(e.ty)?;
                let (n, buf) = self.result_buf(e.ty, "boxed map")?;
                let set_w = if n > d.words() { format!(" {buf}[{}] = 1ULL;", n - 1) } else { String::new() };
                let (a, b) = (self.expr(a)?, self.expr(b)?);
                let k = self.fresh();
                let copy_slot = match slot {
                    SlotLayout::Words(w) => format!("memcpy({buf} + {bw} + r{k} * {w}, f{k} + {bw} + r{k} * {w}, {w} * 8);"),
                    SlotLayout::Bits(bits) => format!("tlx_sset({buf} + {bw}, {bits}, r{k}, tlx_sget(f{k} + {bw}, {bits}, r{k}));"),
                    SlotLayout::SubWord { .. } => unreachable!("Map uses SlotLayout::of"),
                };
                format!(
                    "({{ const uint64_t *f{k} = {a}; memcpy({buf}, {b}, {n} * 8); for (uint32_t w{k} = 0; w{k} < {bw}; w{k}++) {{ uint64_t B{k} = f{k}[w{k}]; {buf}[w{k}] |= B{k}; \
                     while (B{k}) {{ uint64_t r{k} = w{k} * 64 + (uint64_t)__builtin_ctzll(B{k}); B{k} &= B{k} - 1; {copy_slot} }} }}{set_w} (const uint64_t *){buf}; }})"
                )
            }
            ExprKind::MapDel { base, rank, witness } => {
                let MapDims { universe: u, bitset_words: bw, slot } = self.map_dims(e.ty)?;
                let (n, buf) = self.result_buf(e.ty, "boxed map")?;
                let (b, r) = (self.expr(base)?, self.int_expr(rank)?);
                let k = self.fresh();
                let clear_slot = match slot {
                    SlotLayout::Words(w) => format!("memset({buf} + {bw} + r{k} * {w}, 0, {w} * 8);"),
                    SlotLayout::Bits(bits) => format!("tlx_sset({buf} + {bw}, {bits}, (uint64_t)r{k}, 0ULL);"),
                    SlotLayout::SubWord { .. } => unreachable!("Map uses SlotLayout::of"),
                };
                let set_w = match witness {
                    Some(wv) => format!(" {buf}[{}] = {wv}ULL;", n - 1),
                    None => String::new(),
                };
                format!(
                    "({{ const uint64_t *bm{k} = {b}; int64_t r{k} = {r}; memcpy({buf}, bm{k}, {n} * 8); if (tlx_bit({buf}, {bw}, r{k}) && r{k} < {u}) {{ {buf}[r{k} >> 6] &= ~(1ULL << (r{k} & 63)); {clear_slot} }}{set_w} (const uint64_t *){buf}; }})"
                )
            }
            ExprKind::SortedMapGet { base, key } => {
                let d = self.sorted_map_dims(base.ty)?;
                let (kw, rw, ew) = (d.key_words, d.range_words, d.entry_words());
                let (b, ke) = (self.expr(base)?, self.expr(key)?);
                let k = self.fresh();
                if rw == 0 {
                    format!("({{ const uint64_t *m{k} = {b}; if (tlx_smap_find(m{k}, {ke}, {kw}, 0) < 0) return TLX_ERR; m{k}; }})")
                } else {
                    format!(
                        "({{ const uint64_t *m{k} = {b}; int64_t i{k} = tlx_smap_find(m{k}, {ke}, {kw}, {rw}); if (i{k} < 0) return TLX_ERR; m{k} + 1 + i{k} * {ew} + {kw}; }})"
                    )
                }
            }
            ExprKind::SortedMapMember { base, key } => {
                let d = self.sorted_map_dims(base.ty)?;
                let (b, ke) = (self.expr(base)?, self.expr(key)?);
                format!("(tlx_smap_find({b}, {ke}, {}, {}) >= 0)", d.key_words, d.range_words)
            }
            ExprKind::SortedMapPut { base, key, value, plan } => {
                let Ty::Enc(rsid) = value.ty else { return no("boxed map entry") };
                let d = self.sorted_map_dims(e.ty)?;
                let (n, buf) = self.result_buf(e.ty, "boxed map")?;
                let (kw, rw, ew, mc) = (d.key_words, d.range_words, d.entry_words(), d.max_card);
                let dyn_witness = n > d.words();
                let (b, ke, v) = (self.expr(base)?, self.expr(key)?, self.encoded(value, rsid)?);
                let k = self.fresh();
                if plan.inserts() {
                    let ow = plan.overwrite as i32;
                    let set_w = match plan.insert_witness {
                        Some(wv) => format!(" {buf}[{}] = {wv}ULL;", n - 1),
                        None => String::new(),
                    };
                    format!(
                        "({{ const uint64_t *bm{k} = {b}; const uint64_t *km{k} = {ke}; const uint64_t *vm{k} = {v}; if (!tlx_smap_insert({buf}, {n}, bm{k}, km{k}, vm{k}, {kw}, {rw}, {mc}ULL, {ow})) return TLX_ERR;{set_w} (const uint64_t *){buf}; }})"
                    )
                } else {
                    let write_val = if rw > 0 {
                        format!("const uint64_t *vm{k} = {v}; memcpy({buf} + 1 + im{k} * {ew} + {kw}, vm{k}, {rw} * 8);")
                    } else {
                        format!("(void)({v});")
                    };
                    let miss = if !plan.reject_when_canonical && !plan.reject_when_empty {
                        String::new()
                    } else {
                        let cond = if plan.reject_when_canonical { "1".to_string() } else { format!("({buf}[0] == 0)") };
                        if dyn_witness {
                            format!(" else if ({buf}[{}] == 0 && {cond}) return TLX_ERR;", n - 1)
                        } else {
                            format!(" else if ({cond}) return TLX_ERR;")
                        }
                    };
                    format!(
                        "({{ const uint64_t *bm{k} = {b}; const uint64_t *km{k} = {ke}; memcpy({buf}, bm{k}, {n} * 8); int64_t im{k} = tlx_smap_find({buf}, km{k}, {kw}, {rw}); if (im{k} >= 0) {{ {write_val} }}{miss} (const uint64_t *){buf}; }})"
                    )
                }
            }
            ExprKind::SortedMapDel { base, key, witness } => {
                let d = self.sorted_map_dims(e.ty)?;
                let (n, buf) = self.result_buf(e.ty, "boxed map")?;
                let (kw, rw) = (d.key_words, d.range_words);
                let (b, ke) = (self.expr(base)?, self.expr(key)?);
                let k = self.fresh();
                let set_w = match witness {
                    Some(wv) => format!(" {buf}[{}] = {wv}ULL;", n - 1),
                    None => String::new(),
                };
                format!(
                    "({{ const uint64_t *bm{k} = {b}; const uint64_t *km{k} = {ke}; tlx_smap_del({buf}, {n}, bm{k}, km{k}, {kw}, {rw});{set_w} (const uint64_t *){buf}; }})"
                )
            }
            ExprKind::SortedMapBuild { bind, set, key, value, witness } => {
                let Ty::Enc(ksid) = key.ty else { return no("boxed map key") };
                let Ty::Enc(rsid) = value.ty else { return no("boxed map entry") };
                let d = self.sorted_map_dims(e.ty)?;
                let (n, buf) = self.result_buf(e.ty, "boxed map")?;
                let (kw, rw, mc) = (d.key_words, d.range_words, d.max_card);
                let h0 = self.loop_start(set)?;
                let (ke, v) = (self.encoded(key, ksid)?, self.encoded(value, rsid)?);
                let k = self.fresh();
                let body = format!(
                    "      {{ const uint64_t *km{k} = {ke}; const uint64_t *vm{k} = {v}; if (!tlx_smap_add({buf}, km{k}, vm{k}, {kw}, {rw}, {mc}ULL)) return TLX_ERR; }}\n"
                );
                let lp = self.foreach(*bind, set, &body, 3, h0, None, None)?;
                let set_w = match witness {
                    Some(wv) if *wv != 0 => format!(" {buf}[{}] = {wv}ULL;", n - 1),
                    _ => String::new(),
                };
                format!("({{ memset({buf}, 0, {n} * 8);{set_w} {{\n{lp} }} (const uint64_t *){buf}; }})")
            }
            ExprKind::SortedMapMerge(a, b) => {
                let d = self.sorted_map_dims(e.ty)?;
                let (n, buf) = self.result_buf(e.ty, "boxed map")?;
                let (kw, rw, mc) = (d.key_words, d.range_words, d.max_card);
                let set_w = if n > d.words() { format!(" {buf}[{}] = 1ULL;", n - 1) } else { String::new() };
                let (a, b) = (self.expr(a)?, self.expr(b)?);
                let k = self.fresh();
                format!(
                    "({{ const uint64_t *am{k} = {a}; const uint64_t *bm{k} = {b}; if (!tlx_smap_merge({buf}, {n}, am{k}, bm{k}, {kw}, {rw}, {mc}ULL)) return TLX_ERR;{set_w} (const uint64_t *){buf}; }})"
                )
            }
            ExprKind::SortedMapDom(m) => {
                let d = self.sorted_map_dims(m.ty)?;
                let (out_n, buf) = self.result_buf(e.ty, "boxed map domain")?;
                let mv = self.expr(m)?;
                format!("({{ tlx_smap_dom({buf}, {out_n}, {mv}, {}, {}); (const uint64_t *){buf}; }})", d.key_words, d.range_words)
            }
            _ => unreachable!("not a map expression"),
        })
    }
}
