//! Compiled C symmetry canonicalization (`tlx_state_fp`) for standalone C
//! executables.
//!
//! Translates finite encoded-word symmetry groups (`SymmetryEngine::Explicit`
//! and small `SymmetryEngine::Factorized` with `|G| <= 120` and no wide
//! bitsets / `Dyn` / `Ref` / dynamic witnesses) into a self-contained
//! `static inline uint64_t tlx_state_fp(const uint64_t *s)` that computes the
//! exact same canonical orbit representative and `tlx_fp_words` fingerprint as
//! `enc::model::symmetry::orbit_fp`.

use std::collections::HashMap;
use std::fmt::Write;
use std::sync::Arc;

use tlx_eval::InterpModel;
use tlx_layout::layout::{bitset_universe, dense_map_dims, FieldLayout, SlotLayout};
use tlx_layout::pack::FieldLoc;
use tlx_layout::permute::{AtomPerm, FactorGroupSpec, FactorPlan, FlatOp, PermPlan};
use tlx_layout::shape::FcnWitness;
use tlx_layout::{Layout, LayoutNode, Shape};
use tlx_value::{ScalarsetLayout, SymAtom, Value};

use crate::enc::model::view::ViewCopyStep;

/// Maximum symmetry group size expanded into direct standalone C code.
const MAX_STANDALONE_SYM_ORDER: usize = 120;

/// Maximum generated C source size for `tlx_state_fp` before falling back to
/// the Rust explorer (keeps C compile time fast).
const MAX_SYM_C_BYTES: usize = 384 * 1024;

struct SymCGen {
    u64_tables: HashMap<Vec<u64>, String>,
    u32_tables: HashMap<Vec<u32>, String>,
    statics: String,
    next_id: usize,
    max_sort_ew: usize,
}

impl SymCGen {
    fn new() -> Self {
        Self { u64_tables: HashMap::new(), u32_tables: HashMap::new(), statics: String::new(), next_id: 0, max_sort_ew: 0 }
    }

    fn fresh(&mut self) -> usize {
        let id = self.next_id;
        self.next_id += 1;
        id
    }

    fn u64_table(&mut self, vals: &[u64]) -> String {
        if let Some(name) = self.u64_tables.get(vals) {
            return name.clone();
        }
        let id = self.u64_tables.len();
        let name = format!("tlx_sym_u64_{id}");
        write!(self.statics, "static const uint64_t {name}[{}] = {{", vals.len().max(1)).unwrap();
        for (i, &v) in vals.iter().enumerate() {
            if i > 0 {
                self.statics.push(',');
            }
            write!(self.statics, "{v}ULL").unwrap();
        }
        if vals.is_empty() {
            self.statics.push('0');
        }
        self.statics.push_str("};\n");
        self.u64_tables.insert(vals.to_vec(), name.clone());
        name
    }

    fn u32_table(&mut self, vals: &[u32]) -> String {
        if let Some(name) = self.u32_tables.get(vals) {
            return name.clone();
        }
        let id = self.u32_tables.len();
        let name = format!("tlx_sym_u32_{id}");
        write!(self.statics, "static const uint32_t {name}[{}] = {{", vals.len().max(1)).unwrap();
        for (i, &v) in vals.iter().enumerate() {
            if i > 0 {
                self.statics.push(',');
            }
            write!(self.statics, "{v}u").unwrap();
        }
        if vals.is_empty() {
            self.statics.push('0');
        }
        self.statics.push_str("};\n");
        self.u32_tables.insert(vals.to_vec(), name.clone());
        name
    }

    fn emit_plan(&mut self, plan: &PermPlan, src: &str, dst: &str, ind: usize, out: &mut String) -> Option<()> {
        let pad = "  ".repeat(ind.min(8));
        match plan {
            PermPlan::Copy(0) => {}
            PermPlan::Copy(n) if *n <= 4 => {
                for k in 0..*n {
                    writeln!(out, "{pad}({dst})[{k}] = ({src})[{k}];").unwrap();
                }
            }
            PermPlan::Copy(n) => {
                writeln!(out, "{pad}memcpy({dst}, {src}, {}u);", *n * 8).unwrap();
            }
            PermPlan::Atom(map) => {
                let tbl = self.u64_table(map);
                writeln!(out, "{pad}({dst})[0] = {tbl}[({src})[0]];").unwrap();
            }
            PermPlan::Flat(ops) => {
                let k = self.fresh();
                writeln!(out, "{pad}{{ const uint64_t *fs{k} = {src}; uint64_t *fd{k} = {dst};").unwrap();
                for op in ops.iter() {
                    match op {
                        FlatOp::Zero { dst: d, len: 1 } => writeln!(out, "{pad}  fd{k}[{d}] = 0;").unwrap(),
                        FlatOp::Zero { dst: d, len } => writeln!(out, "{pad}  memset(fd{k} + {d}, 0, {}u);", *len as usize * 8).unwrap(),
                        FlatOp::Copy { src: s, dst: d, len } if *len <= 4 => {
                            for j in 0..*len {
                                writeln!(out, "{pad}  fd{k}[{}] = fs{k}[{}];", d + j, s + j).unwrap();
                            }
                        }
                        FlatOp::Copy { src: s, dst: d, len } => {
                            writeln!(out, "{pad}  memcpy(fd{k} + {d}, fs{k} + {s}, {}u);", *len as usize * 8).unwrap();
                        }
                        FlatOp::Atom { src: s, dst: d, map } => {
                            let tbl = self.u64_table(map);
                            writeln!(out, "{pad}  fd{k}[{d}] = {tbl}[fs{k}[{s}]];").unwrap();
                        }
                        FlatOp::BitCopy { src: s, dst: d } => {
                            writeln!(
                                out,
                                "{pad}  tlx_bset(fd{k}, {}, {}, {}, tlx_bget(fs{k}, {}, {}, {}));",
                                d.word, d.shift, d.bits, s.word, s.shift, s.bits
                            )
                            .unwrap();
                        }
                        FlatOp::BitAtom { src: s, dst: d, map } => {
                            let tbl = self.u64_table(map);
                            writeln!(
                                out,
                                "{pad}  tlx_bset(fd{k}, {}, {}, {}, {tbl}[tlx_bget(fs{k}, {}, {}, {})]);",
                                d.word, d.shift, d.bits, s.word, s.shift, s.bits
                            )
                            .unwrap();
                        }
                    }
                }
                writeln!(out, "{pad}}}").unwrap();
            }
            PermPlan::Bitset { map, words } => {
                let tbl = self.u32_table(map);
                let k = self.fresh();
                writeln!(out, "{pad}{{ const uint64_t *bs{k} = {src}; uint64_t *bd{k} = {dst};").unwrap();
                for w in 0..*words {
                    writeln!(out, "{pad}  bd{k}[{w}] = 0;").unwrap();
                }
                for w in 0..*words {
                    writeln!(
                        out,
                        "{pad}  {{ uint64_t b{k} = bs{k}[{w}]; while (b{k}) {{ uint32_t r{k} = {}u + (uint32_t)__builtin_ctzll(b{k}); b{k} &= b{k} - 1; uint32_t t{k} = {tbl}[r{k}]; bd{k}[t{k} >> 6] |= 1ULL << (t{k} & 63u); }} }}",
                        w * 64
                    )
                    .unwrap();
                }
                writeln!(out, "{pad}}}").unwrap();
            }
            PermPlan::Slots { src: so, dst: do_, plans } => {
                let k = self.fresh();
                writeln!(out, "{pad}{{ const uint64_t *ss{k} = {src}; uint64_t *sd{k} = {dst};").unwrap();
                for ((&s_off, &d_off), p) in so.iter().zip(do_.iter()).zip(plans.iter()) {
                    self.emit_plan(p, &format!("ss{k} + {s_off}"), &format!("sd{k} + {d_off}"), ind + 1, out)?;
                }
                writeln!(out, "{pad}}}").unwrap();
            }
            PermPlan::Seq { elem, elem_words, words } => {
                let k = self.fresh();
                let ew = *elem_words;
                writeln!(
                    out,
                    "{pad}{{ const uint64_t *qs{k} = {src}; uint64_t *qd{k} = {dst}; uint64_t qn{k} = qs{k}[0]; qd{k}[0] = qn{k};"
                )
                .unwrap();
                writeln!(out, "{pad}  for (uint64_t qi{k} = 0; qi{k} < qn{k}; qi{k}++) {{").unwrap();
                self.emit_plan(elem, &format!("qs{k} + 1 + qi{k} * {ew}u"), &format!("qd{k} + 1 + qi{k} * {ew}u"), ind + 2, out)?;
                writeln!(out, "{pad}  }}").unwrap();
                writeln!(
                    out,
                    "{pad}  if (1u + qn{k} * {ew}u < {words}u) memset(qd{k} + 1 + qn{k} * {ew}u, 0, ({words}u - (1u + qn{k} * {ew}u)) * 8u); }}"
                )
                .unwrap();
            }
            PermPlan::SeqBits { bits, map, words } => {
                let tbl = self.u64_table(map);
                let k = self.fresh();
                writeln!(
                    out,
                    "{pad}{{ const uint64_t *qs{k} = {src}; uint64_t *qd{k} = {dst}; uint64_t qn{k} = qs{k}[0]; qd{k}[0] = qn{k}; memset(qd{k} + 1, 0, {}u);",
                    words.saturating_sub(1) * 8
                )
                .unwrap();
                writeln!(
                    out,
                    "{pad}  for (uint64_t qi{k} = 0; qi{k} < qn{k}; qi{k}++) tlx_sset(qd{k} + 1, {bits}u, qi{k}, {tbl}[tlx_sget(qs{k} + 1, {bits}u, qi{k})]); }}"
                )
                .unwrap();
            }
            PermPlan::Union { arms, words } => {
                let k = self.fresh();
                writeln!(
                    out,
                    "{pad}{{ const uint64_t *us{k} = {src}; uint64_t *ud{k} = {dst}; memset(ud{k}, 0, {}u); uint64_t ut{k} = us{k}[0]; ud{k}[0] = ut{k}; switch (ut{k}) {{",
                    *words * 8
                )
                .unwrap();
                for (ai, arm) in arms.iter().enumerate() {
                    writeln!(out, "{pad}  case {ai}ULL: {{").unwrap();
                    self.emit_plan(arm, &format!("us{k} + 1"), &format!("ud{k} + 1"), ind + 2, out)?;
                    writeln!(out, "{pad}    break; }}").unwrap();
                }
                writeln!(out, "{pad}  }} }}").unwrap();
            }
            PermPlan::Sorted { elem, elem_words, words } => {
                let k = self.fresh();
                let ew = *elem_words;
                self.max_sort_ew = self.max_sort_ew.max(ew);
                writeln!(
                    out,
                    "{pad}{{ const uint64_t *as{k} = {src}; uint64_t *ad{k} = {dst}; uint64_t an{k} = as{k}[0]; ad{k}[0] = an{k};"
                )
                .unwrap();
                writeln!(out, "{pad}  for (uint64_t ai{k} = 0; ai{k} < an{k}; ai{k}++) {{").unwrap();
                self.emit_plan(elem, &format!("as{k} + 1 + ai{k} * {ew}u"), &format!("ad{k} + 1 + ai{k} * {ew}u"), ind + 2, out)?;
                writeln!(out, "{pad}  }}").unwrap();
                writeln!(
                    out,
                    "{pad}  if (1u + an{k} * {ew}u < {words}u) memset(ad{k} + 1 + an{k} * {ew}u, 0, ({words}u - (1u + an{k} * {ew}u)) * 8u);"
                )
                .unwrap();
                writeln!(out, "{pad}  tlx_sym_sort_entries(ad{k} + 1, an{k}, {ew}u, {ew}u); }}").unwrap();
            }
            PermPlan::Map { keys, bitset_words, range, range_words, words, dynamic_witness } => {
                if *dynamic_witness {
                    return None;
                }
                let tbl = self.u32_table(keys);
                let k = self.fresh();
                let bw = *bitset_words;
                let rw = *range_words;
                writeln!(out, "{pad}{{ const uint64_t *ms{k} = {src}; uint64_t *md{k} = {dst}; memset(md{k}, 0, {}u);", *words * 8)
                    .unwrap();
                for wi in 0..bw {
                    writeln!(
                        out,
                        "{pad}  {{ uint64_t mb{k} = ms{k}[{wi}]; while (mb{k}) {{ uint32_t mr{k} = {}u + (uint32_t)__builtin_ctzll(mb{k}); mb{k} &= mb{k} - 1; uint32_t mt{k} = {tbl}[mr{k}]; md{k}[mt{k} >> 6] |= 1ULL << (mt{k} & 63u);",
                        wi * 64
                    )
                    .unwrap();
                    self.emit_plan(
                        range,
                        &format!("ms{k} + {bw}u + (size_t)mr{k} * {rw}u"),
                        &format!("md{k} + {bw}u + (size_t)mt{k} * {rw}u"),
                        ind + 2,
                        out,
                    )?;
                    writeln!(out, "{pad}  }} }}").unwrap();
                }
                writeln!(out, "{pad}}}").unwrap();
            }
            PermPlan::MapBits { keys, bitset_words, bits, map, words, dynamic_witness } => {
                if *dynamic_witness {
                    return None;
                }
                let ktbl = self.u32_table(keys);
                let vtbl = map.as_ref().map(|m| self.u64_table(m));
                let k = self.fresh();
                let bw = *bitset_words;
                writeln!(out, "{pad}{{ const uint64_t *ms{k} = {src}; uint64_t *md{k} = {dst}; memset(md{k}, 0, {}u);", *words * 8)
                    .unwrap();
                for wi in 0..bw {
                    writeln!(
                        out,
                        "{pad}  {{ uint64_t mb{k} = ms{k}[{wi}]; while (mb{k}) {{ uint32_t mr{k} = {}u + (uint32_t)__builtin_ctzll(mb{k}); mb{k} &= mb{k} - 1; uint32_t mt{k} = {ktbl}[mr{k}]; md{k}[mt{k} >> 6] |= 1ULL << (mt{k} & 63u);",
                        wi * 64
                    )
                    .unwrap();
                    if let Some(vt) = &vtbl {
                        writeln!(out, "{pad}    tlx_sset(md{k} + {bw}u, {bits}u, mt{k}, {vt}[tlx_sget(ms{k} + {bw}u, {bits}u, mr{k})]);")
                            .unwrap();
                    } else {
                        writeln!(out, "{pad}    tlx_sset(md{k} + {bw}u, {bits}u, mt{k}, tlx_sget(ms{k} + {bw}u, {bits}u, mr{k}));")
                            .unwrap();
                    }
                    writeln!(out, "{pad}  }} }}").unwrap();
                }
                writeln!(out, "{pad}}}").unwrap();
            }
            PermPlan::SortedMap { key, range, dims, words, dynamic_witness } => {
                if *dynamic_witness {
                    return None;
                }
                let k = self.fresh();
                let kw = dims.key_words;
                let rw = dims.range_words;
                let ew = dims.entry_words();
                writeln!(
                    out,
                    "{pad}{{ const uint64_t *sm{k} = {src}; uint64_t *dm{k} = {dst}; uint64_t sn{k} = sm{k}[0]; dm{k}[0] = sn{k};"
                )
                .unwrap();
                writeln!(out, "{pad}  for (uint64_t si{k} = 0; si{k} < sn{k}; si{k}++) {{").unwrap();
                self.emit_plan(key, &format!("sm{k} + 1 + si{k} * {ew}u"), &format!("dm{k} + 1 + si{k} * {ew}u"), ind + 2, out)?;
                if rw > 0 {
                    self.emit_plan(
                        range,
                        &format!("sm{k} + 1 + si{k} * {ew}u + {kw}u"),
                        &format!("dm{k} + 1 + si{k} * {ew}u + {kw}u"),
                        ind + 2,
                        out,
                    )?;
                }
                writeln!(out, "{pad}  }}").unwrap();
                writeln!(
                    out,
                    "{pad}  if (1u + sn{k} * {ew}u < {words}u) memset(dm{k} + 1 + sn{k} * {ew}u, 0, ({words}u - (1u + sn{k} * {ew}u)) * 8u);"
                )
                .unwrap();
                if !key.is_identity() {
                    self.max_sort_ew = self.max_sort_ew.max(ew);
                    writeln!(out, "{pad}  if (sn{k} > 1) tlx_sym_sort_entries(dm{k} + 1, sn{k}, {ew}u, {kw}u);").unwrap();
                }
                writeln!(out, "{pad}}}").unwrap();
            }
            PermPlan::Dyn(..) | PermPlan::Ref(..) => return None,
        }
        Some(())
    }

    /// Emit C statements setting `int {cvar}` (`-1`, `0`, `1`) to match
    /// `enc::model::symmetry::order::cmp_orbit_wide(plan, a, b)` bit-for-bit.
    fn emit_cmp_orbit_wide(&mut self, plan: &FactorPlan, a: &str, b: &str, cvar: &str, ind: usize, out: &mut String) -> Option<()> {
        let pad = "  ".repeat(ind.min(8));
        if !plan.has_wide_bitset() {
            let w = plan.words();
            if w == 0 {
                writeln!(out, "{pad}{cvar} = 0;").unwrap();
            } else if w == 1 {
                let k = self.fresh();
                writeln!(
                    out,
                    "{pad}{{ uint64_t wa{k} = ({a})[0], wb{k} = ({b})[0]; {cvar} = wa{k} < wb{k} ? -1 : wa{k} > wb{k} ? 1 : 0; }}"
                )
                .unwrap();
            } else {
                writeln!(out, "{pad}{cvar} = tlx_cmpw({a}, {b}, {w}u);").unwrap();
            }
            return Some(());
        }
        match plan {
            FactorPlan::BitsetAtom { words, .. } | FactorPlan::BitsetRank { words, .. } => {
                writeln!(out, "{pad}{cvar} = tlx_cmpw_rev({a}, {b}, {words}u);").unwrap();
            }
            FactorPlan::Map { dims, range, words, .. } => {
                let bw = dims.bitset_words;
                let k = self.fresh();
                writeln!(out, "{pad}{{ const uint64_t *ma{k} = {a}, *mb{k} = {b};").unwrap();
                writeln!(out, "{pad}  {cvar} = tlx_cmpw_rev(ma{k}, mb{k}, {bw}u);").unwrap();
                if !range.has_wide_bitset() || !matches!(dims.slot, SlotLayout::Words(_)) {
                    let rem = words.saturating_sub(bw);
                    if rem > 0 {
                        writeln!(out, "{pad}  if ({cvar} == 0) {cvar} = tlx_cmpw(ma{k} + {bw}u, mb{k} + {bw}u, {rem}u);").unwrap();
                    }
                } else if let SlotLayout::Words(rw) = dims.slot {
                    writeln!(out, "{pad}  if ({cvar} == 0) {{").unwrap();
                    for wi in 0..bw {
                        writeln!(
                            out,
                            "{pad}    {{ uint64_t m{k} = ma{k}[{wi}]; while ({cvar} == 0 && m{k}) {{ uint32_t r{k} = {}u + (uint32_t)__builtin_ctzll(m{k}); m{k} &= m{k} - 1; size_t o{k} = {bw}u + (size_t)r{k} * {rw}u;",
                            wi * 64
                        )
                        .unwrap();
                        self.emit_cmp_orbit_wide(range, &format!("ma{k} + o{k}"), &format!("mb{k} + o{k}"), cvar, ind + 3, out)?;
                        writeln!(out, "{pad}    }} }}").unwrap();
                    }
                    writeln!(out, "{pad}  }}").unwrap();
                }
                writeln!(out, "{pad}}}").unwrap();
            }
            FactorPlan::SortedMap { dims, key, range, .. } => {
                let k = self.fresh();
                let (kw, rw, ew) = (dims.key_words, dims.range_words, dims.entry_words());
                writeln!(
                    out,
                    "{pad}{{ const uint64_t *sa{k} = {a}, *sb{k} = {b}; {cvar} = sa{k}[0] < sb{k}[0] ? -1 : sa{k}[0] > sb{k}[0] ? 1 : 0;"
                )
                .unwrap();
                writeln!(out, "{pad}  if ({cvar} == 0) for (uint64_t i{k} = 0; i{k} < sa{k}[0] && {cvar} == 0; i{k}++) {{").unwrap();
                writeln!(out, "{pad}    size_t o{k} = 1u + (size_t)i{k} * {ew}u;").unwrap();
                self.emit_cmp_orbit_wide(key, &format!("sa{k} + o{k}"), &format!("sb{k} + o{k}"), cvar, ind + 2, out)?;
                if rw > 0 {
                    writeln!(out, "{pad}    if ({cvar} == 0) {{").unwrap();
                    self.emit_cmp_orbit_wide(
                        range,
                        &format!("sa{k} + o{k} + {kw}u"),
                        &format!("sb{k} + o{k} + {kw}u"),
                        cvar,
                        ind + 3,
                        out,
                    )?;
                    writeln!(out, "{pad}    }}").unwrap();
                }
                writeln!(out, "{pad}  }} }}").unwrap();
            }
            FactorPlan::Product { fields, .. } => {
                let k = self.fresh();
                writeln!(out, "{pad}{{ const uint64_t *pa{k} = {a}, *pb{k} = {b}; {cvar} = 0;").unwrap();
                for (loc, p) in fields.iter() {
                    writeln!(out, "{pad}  if ({cvar} == 0) {{").unwrap();
                    match *loc {
                        FieldLoc::Bits(pos) => {
                            writeln!(
                                out,
                                "{pad}    uint64_t xa{k} = tlx_bget(pa{k}, {}, {}, {}), xb{k} = tlx_bget(pb{k}, {}, {}, {}); {cvar} = xa{k} < xb{k} ? -1 : xa{k} > xb{k} ? 1 : 0;",
                                pos.word, pos.shift, pos.bits, pos.word, pos.shift, pos.bits
                            )
                            .unwrap();
                        }
                        FieldLoc::Words(o) => {
                            self.emit_cmp_orbit_wide(p, &format!("pa{k} + {o}u"), &format!("pb{k} + {o}u"), cvar, ind + 2, out)?;
                        }
                    }
                    writeln!(out, "{pad}  }}").unwrap();
                }
                writeln!(out, "{pad}}}").unwrap();
            }
            FactorPlan::Fcn { dom, slot: SlotLayout::Words(rw), range, .. } => {
                let k = self.fresh();
                writeln!(
                    out,
                    "{pad}{{ const uint64_t *fa{k} = {a}, *fb{k} = {b}; {cvar} = 0; for (size_t i{k} = 0; i{k} < {}u && {cvar} == 0; i{k}++) {{",
                    dom.len()
                )
                .unwrap();
                self.emit_cmp_orbit_wide(range, &format!("fa{k} + i{k} * {rw}u"), &format!("fb{k} + i{k} * {rw}u"), cvar, ind + 2, out)?;
                writeln!(out, "{pad}  }} }}").unwrap();
            }
            FactorPlan::Seq { elem, elem_words, .. } => {
                let k = self.fresh();
                let ew = *elem_words;
                writeln!(
                    out,
                    "{pad}{{ const uint64_t *qa{k} = {a}, *qb{k} = {b}; {cvar} = qa{k}[0] < qb{k}[0] ? -1 : qa{k}[0] > qb{k}[0] ? 1 : 0;"
                )
                .unwrap();
                writeln!(out, "{pad}  if ({cvar} == 0) for (uint64_t i{k} = 0; i{k} < qa{k}[0] && {cvar} == 0; i{k}++) {{").unwrap();
                self.emit_cmp_orbit_wide(
                    elem,
                    &format!("qa{k} + 1u + (size_t)i{k} * {ew}u"),
                    &format!("qb{k} + 1u + (size_t)i{k} * {ew}u"),
                    cvar,
                    ind + 2,
                    out,
                )?;
                writeln!(out, "{pad}  }} }}").unwrap();
            }
            FactorPlan::Union { arms, .. } => {
                let k = self.fresh();
                writeln!(
                    out,
                    "{pad}{{ const uint64_t *ua{k} = {a}, *ub{k} = {b}; {cvar} = ua{k}[0] < ub{k}[0] ? -1 : ua{k}[0] > ub{k}[0] ? 1 : 0;"
                )
                .unwrap();
                writeln!(out, "{pad}  if ({cvar} == 0) switch (ua{k}[0]) {{").unwrap();
                for (ai, arm) in arms.iter().enumerate() {
                    writeln!(out, "{pad}    case {ai}ULL: {{").unwrap();
                    self.emit_cmp_orbit_wide(arm, &format!("ua{k} + 1u"), &format!("ub{k} + 1u"), cvar, ind + 3, out)?;
                    writeln!(out, "{pad}      break; }}").unwrap();
                }
                writeln!(out, "{pad}  }} }}").unwrap();
            }
            _ => {
                writeln!(out, "{pad}{cvar} = tlx_cmpw({a}, {b}, {}u);", plan.words()).unwrap();
            }
        }
        Some(())
    }

    /// Emit C statements setting `int {cvar}` (`-1`, `0`, `1`) to match
    /// `LayoutNode::cmp_tlc_words(a, b)` bit-for-bit on orbit-safe nodes.
    #[allow(clippy::too_many_arguments)]
    fn emit_cmp_tlc(&mut self, shape: &Shape, node: &LayoutNode, a: &str, b: &str, cvar: &str, ind: usize, out: &mut String) -> Option<()> {
        if !node.is_orbit_cmp_safe() || node.has_dyn_or_ref() || node.has_dynamic_witness() {
            return None;
        }
        let pad = "  ".repeat(ind.min(8));
        if node.is_raw_word_order() {
            if let Shape::Seq { elem, .. } = shape {
                let slot = SlotLayout::of(elem);
                let k = self.fresh();
                writeln!(
                    out,
                    "{pad}{{ const uint64_t *qa{k} = {a}, *qb{k} = {b}; {cvar} = qa{k}[0] < qb{k}[0] ? -1 : qa{k}[0] > qb{k}[0] ? 1 : 0;"
                )
                .unwrap();
                match slot {
                    SlotLayout::Words(ew) => {
                        writeln!(
                            out,
                            "{pad}  if ({cvar} == 0 && qa{k}[0] > 0) {cvar} = tlx_cmpw(qa{k} + 1u, qb{k} + 1u, (uint32_t)(qa{k}[0] * {ew}u)); }}"
                        )
                        .unwrap();
                    }
                    SlotLayout::Bits(bits) => {
                        let per = SlotLayout::per_word(bits);
                        writeln!(
                            out,
                            "{pad}  if ({cvar} == 0 && qa{k}[0] > 0) {cvar} = tlx_cmpw(qa{k} + 1u, qb{k} + 1u, (uint32_t)((qa{k}[0] + {}u) / {}u)); }}",
                            per - 1,
                            per
                        )
                        .unwrap();
                    }
                }
                return Some(());
            }
            let w = node.words();
            if w == 0 {
                writeln!(out, "{pad}{cvar} = 0;").unwrap();
            } else if w == 1 {
                let k = self.fresh();
                writeln!(
                    out,
                    "{pad}{{ uint64_t wa{k} = ({a})[0], wb{k} = ({b})[0]; {cvar} = wa{k} < wb{k} ? -1 : wa{k} > wb{k} ? 1 : 0; }}"
                )
                .unwrap();
            } else {
                writeln!(out, "{pad}{cvar} = tlx_cmpw({a}, {b}, {w}u);").unwrap();
            }
            return Some(());
        }
        match shape {
            Shape::Set { elem, .. } if bitset_universe(elem).is_some() => {
                let u = bitset_universe(elem)?;
                let enode = LayoutNode::new(elem);
                if !enode.is_rank_in_tlc_order() {
                    return None;
                }
                let bw = u.div_ceil(64) as usize;
                writeln!(out, "{pad}{cvar} = tlx_cmp_bitset_tlc({a}, {b}, {bw}u);").unwrap();
            }
            Shape::Fcn { dom, range, witness, key_variants } if *witness != FcnWitness::Dynamic && key_variants.is_empty() => {
                if dom.is_empty() {
                    writeln!(out, "{pad}{cvar} = 0;").unwrap();
                    return Some(());
                }
                let slot = SlotLayout::of(range);
                let rnode = LayoutNode::new(range);
                let k = self.fresh();
                match slot {
                    SlotLayout::Words(rw) => {
                        writeln!(
                            out,
                            "{pad}{{ const uint64_t *fa{k} = {a}, *fb{k} = {b}; {cvar} = 0; for (size_t i{k} = 0; i{k} < {}u && {cvar} == 0; i{k}++) {{",
                            dom.len()
                        )
                        .unwrap();
                        self.emit_cmp_tlc(
                            range,
                            &rnode,
                            &format!("fa{k} + i{k} * {rw}u"),
                            &format!("fb{k} + i{k} * {rw}u"),
                            cvar,
                            ind + 2,
                            out,
                        )?;
                        writeln!(out, "{pad}  }} }}").unwrap();
                    }
                    SlotLayout::Bits(bits) => {
                        writeln!(
                            out,
                            "{pad}{{ const uint64_t *fa{k} = {a}, *fb{k} = {b}; {cvar} = 0; for (size_t i{k} = 0; i{k} < {}u && {cvar} == 0; i{k}++) {{",
                            dom.len()
                        )
                        .unwrap();
                        writeln!(out, "{pad}    uint64_t xa{k} = tlx_sget(fa{k}, {bits}u, i{k}), xb{k} = tlx_sget(fb{k}, {bits}u, i{k});")
                            .unwrap();
                        self.emit_cmp_tlc_word1(range, &rnode, &format!("xa{k}"), &format!("xb{k}"), cvar, ind + 2, out)?;
                        writeln!(out, "{pad}  }} }}").unwrap();
                    }
                }
            }
            Shape::Record(fields) => {
                let fl = FieldLayout::of_shapes(fields.iter().map(|(_, s)| s));
                let k = self.fresh();
                writeln!(out, "{pad}{{ const uint64_t *pa{k} = {a}, *pb{k} = {b}; {cvar} = 0;").unwrap();
                for ((_, s), &loc) in fields.iter().zip(fl.locs.iter()) {
                    let fnode = LayoutNode::new(s);
                    writeln!(out, "{pad}  if ({cvar} == 0) {{").unwrap();
                    self.emit_cmp_tlc_loc(s, &fnode, &format!("pa{k}"), &format!("pb{k}"), loc, cvar, ind + 2, out)?;
                    writeln!(out, "{pad}  }}").unwrap();
                }
                writeln!(out, "{pad}}}").unwrap();
            }
            Shape::Tuple(elems) => {
                let fl = FieldLayout::of_shapes(elems.iter());
                let k = self.fresh();
                writeln!(out, "{pad}{{ const uint64_t *pa{k} = {a}, *pb{k} = {b}; {cvar} = 0;").unwrap();
                for (s, &loc) in elems.iter().zip(fl.locs.iter()) {
                    let enode = LayoutNode::new(s);
                    writeln!(out, "{pad}  if ({cvar} == 0) {{").unwrap();
                    self.emit_cmp_tlc_loc(s, &enode, &format!("pa{k}"), &format!("pb{k}"), loc, cvar, ind + 2, out)?;
                    writeln!(out, "{pad}  }}").unwrap();
                }
                writeln!(out, "{pad}}}").unwrap();
            }
            Shape::Seq { elem, .. } => {
                let slot = SlotLayout::of(elem);
                let enode = LayoutNode::new(elem);
                let k = self.fresh();
                writeln!(
                    out,
                    "{pad}{{ const uint64_t *qa{k} = {a}, *qb{k} = {b}; {cvar} = qa{k}[0] < qb{k}[0] ? -1 : qa{k}[0] > qb{k}[0] ? 1 : 0;"
                )
                .unwrap();
                writeln!(out, "{pad}  if ({cvar} == 0) for (uint64_t i{k} = 0; i{k} < qa{k}[0] && {cvar} == 0; i{k}++) {{").unwrap();
                match slot {
                    SlotLayout::Words(ew) => {
                        self.emit_cmp_tlc(
                            elem,
                            &enode,
                            &format!("qa{k} + 1u + (size_t)i{k} * {ew}u"),
                            &format!("qb{k} + 1u + (size_t)i{k} * {ew}u"),
                            cvar,
                            ind + 2,
                            out,
                        )?;
                    }
                    SlotLayout::Bits(bits) => {
                        writeln!(
                            out,
                            "{pad}    uint64_t xa{k} = tlx_sget(qa{k} + 1u, {bits}u, i{k}), xb{k} = tlx_sget(qb{k} + 1u, {bits}u, i{k});"
                        )
                        .unwrap();
                        self.emit_cmp_tlc_word1(elem, &enode, &format!("xa{k}"), &format!("xb{k}"), cvar, ind + 2, out)?;
                    }
                }
                writeln!(out, "{pad}  }} }}").unwrap();
            }
            Shape::Map { key, range, witness, .. } if *witness != FcnWitness::Dynamic => {
                let dims = dense_map_dims(key, range, *witness)?;
                let knode = LayoutNode::new(key);
                if !knode.is_rank_in_tlc_order() {
                    return None;
                }
                let rnode = LayoutNode::new(range);
                let bw = dims.bitset_words;
                let k = self.fresh();
                writeln!(out, "{pad}{{ const uint64_t *ma{k} = {a}, *mb{k} = {b}; {cvar} = tlx_cmp_bitset_tlc(ma{k}, mb{k}, {bw}u);")
                    .unwrap();
                writeln!(out, "{pad}  if ({cvar} == 0) {{").unwrap();
                for wi in 0..bw {
                    writeln!(
                        out,
                        "{pad}    {{ uint64_t m{k} = ma{k}[{wi}]; while ({cvar} == 0 && m{k}) {{ uint32_t r{k} = {}u + (uint32_t)__builtin_ctzll(m{k}); m{k} &= m{k} - 1;",
                        wi * 64
                    )
                    .unwrap();
                    match dims.slot {
                        SlotLayout::Words(rw) => {
                            self.emit_cmp_tlc(
                                range,
                                &rnode,
                                &format!("ma{k} + {bw}u + (size_t)r{k} * {rw}u"),
                                &format!("mb{k} + {bw}u + (size_t)r{k} * {rw}u"),
                                cvar,
                                ind + 3,
                                out,
                            )?;
                        }
                        SlotLayout::Bits(bits) => {
                            writeln!(
                                out,
                                "{pad}      uint64_t xa{k} = tlx_sget(ma{k} + {bw}u, {bits}u, r{k}), xb{k} = tlx_sget(mb{k} + {bw}u, {bits}u, r{k});"
                            )
                            .unwrap();
                            self.emit_cmp_tlc_word1(range, &rnode, &format!("xa{k}"), &format!("xb{k}"), cvar, ind + 3, out)?;
                        }
                    }
                    writeln!(out, "{pad}    }} }}").unwrap();
                }
                writeln!(out, "{pad}  }} }}").unwrap();
            }
            Shape::Union(arms) => {
                let ranks = tlx_layout::layout_tree::union_arm_tlc_ranks(arms)?;
                let rtbl = self.u64_table(&ranks);
                let k = self.fresh();
                writeln!(out, "{pad}{{ const uint64_t *ua{k} = {a}, *ub{k} = {b}; uint64_t ta{k} = ua{k}[0], tb{k} = ub{k}[0];").unwrap();
                writeln!(
                    out,
                    "{pad}  if (ta{k} != tb{k}) {{ uint64_t ra{k} = {rtbl}[ta{k}], rb{k} = {rtbl}[tb{k}]; {cvar} = ra{k} < rb{k} ? -1 : 1; }} else switch (ta{k}) {{"
                )
                .unwrap();
                for (ai, arm) in arms.iter().enumerate() {
                    let anode = LayoutNode::new(arm);
                    writeln!(out, "{pad}    case {ai}ULL: {{").unwrap();
                    self.emit_cmp_tlc(arm, &anode, &format!("ua{k} + 1u"), &format!("ub{k} + 1u"), cvar, ind + 3, out)?;
                    writeln!(out, "{pad}      break; }}").unwrap();
                }
                writeln!(out, "{pad}  }} }}").unwrap();
            }
            _ => return None,
        }
        Some(())
    }

    #[allow(clippy::too_many_arguments)]
    fn emit_cmp_tlc_word1(
        &mut self,
        shape: &Shape,
        node: &LayoutNode,
        xa: &str,
        xb: &str,
        cvar: &str,
        ind: usize,
        out: &mut String,
    ) -> Option<()> {
        let pad = "  ".repeat(ind.min(8));
        if node.is_raw_word_order() {
            writeln!(out, "{pad}{cvar} = ({xa}) < ({xb}) ? -1 : ({xa}) > ({xb}) ? 1 : 0;").unwrap();
            return Some(());
        }
        if let Shape::Set { elem, .. } = shape {
            if let Some(u) = bitset_universe(elem) {
                if u <= 64 && LayoutNode::new(elem).is_rank_in_tlc_order() {
                    let k = self.fresh();
                    writeln!(out, "{pad}{{ uint64_t ba{k} = {xa}, bb{k} = {xb}; {cvar} = tlx_cmp_bitset_tlc(&ba{k}, &bb{k}, 1u); }}")
                        .unwrap();
                    return Some(());
                }
            }
        }
        None
    }

    #[allow(clippy::too_many_arguments)]
    fn emit_cmp_tlc_loc(
        &mut self,
        shape: &Shape,
        node: &LayoutNode,
        a: &str,
        b: &str,
        loc: FieldLoc,
        cvar: &str,
        ind: usize,
        out: &mut String,
    ) -> Option<()> {
        let pad = "  ".repeat(ind.min(8));
        match loc {
            FieldLoc::Words(o) => self.emit_cmp_tlc(shape, node, &format!("{a} + {o}u"), &format!("{b} + {o}u"), cvar, ind, out),
            FieldLoc::Bits(pos) => {
                let k = self.fresh();
                writeln!(
                    out,
                    "{pad}uint64_t xa{k} = tlx_bget({a}, {}, {}, {}), xb{k} = tlx_bget({b}, {}, {}, {});",
                    pos.word, pos.shift, pos.bits, pos.word, pos.shift, pos.bits
                )
                .unwrap();
                self.emit_cmp_tlc_word1(shape, node, &format!("xa{k}"), &format!("xb{k}"), cvar, ind, out)
            }
        }
    }
}

/// Enumerate all permutations of `0..n` (for small `n`, total product `<= 120`).
fn all_perms(n: usize) -> Vec<Vec<usize>> {
    let mut cur: Vec<usize> = (0..n).collect();
    let mut out = Vec::new();
    fn rec(k: usize, cur: &mut [usize], out: &mut Vec<Vec<usize>>) {
        if k == cur.len() {
            out.push(cur.to_vec());
            return;
        }
        for i in k..cur.len() {
            cur.swap(k, i);
            rec(k + 1, cur, out);
            cur.swap(k, i);
        }
    }
    rec(0, &mut cur, &mut out);
    out
}

/// Expand a small factorized symmetric-group product `prod_g S_{k_g}` into
/// explicit `Vec<Vec<PermPlan>>` when `|G| <= MAX_STANDALONE_SYM_ORDER`.
pub(crate) fn expand_factor_group(fg: &FactorGroupSpec, base: &InterpModel, layout: &Layout) -> Option<Vec<Vec<PermPlan>>> {
    let mut total = 1usize;
    for f in &fg.factors {
        let k = f.keys.len();
        for m in 2..=k {
            total = total.checked_mul(m)?;
            if total > MAX_STANDALONE_SYM_ORDER {
                return None;
            }
        }
    }
    if total <= 1 {
        return None;
    }
    let factor_perms: Vec<Vec<Vec<usize>>> = fg.factors.iter().map(|f| all_perms(f.keys.len())).collect();
    let var_layouts = base.scalarset_layouts();
    let var_layout = |i: usize| var_layouts.and_then(|ls| ls.get(i)).unwrap_or(&ScalarsetLayout::Plain);

    let mut group = Vec::with_capacity(total);
    let mut idxs = vec![0usize; factor_perms.len()];
    loop {
        let mut map: HashMap<SymAtom, Value> = HashMap::new();
        for (fi, f) in fg.factors.iter().enumerate() {
            let p = &factor_perms[fi][idxs[fi]];
            for (k_i, &dst_i) in p.iter().enumerate() {
                map.insert(f.keys[k_i], f.keys[dst_i].to_value());
            }
        }
        let perm: AtomPerm =
            Arc::new(move |v: &Value| SymAtom::from_any_value(v).and_then(|a| map.get(&a)).cloned().unwrap_or_else(|| v.clone()));
        let mut plans = Vec::with_capacity(layout.vars.len());
        for (i, s) in layout.vars.iter().enumerate() {
            plans.push(PermPlan::compile_with_layout(s, &perm, var_layout(i))?);
        }
        group.push(plans);

        // Next tuple in Cartesian product.
        let mut carry = true;
        for fi in (0..factor_perms.len()).rev() {
            if carry {
                idxs[fi] += 1;
                if idxs[fi] < factor_perms[fi].len() {
                    carry = false;
                } else {
                    idxs[fi] = 0;
                }
            }
        }
        if carry {
            break;
        }
    }
    Some(group)
}

/// Generate C code defining `static inline uint64_t tlx_state_fp(const uint64_t *s)`
/// matching `orbit_fp` for `group` and variable comparison order `order`.
/// When `factor_plans` is `Some`, variables containing `>= 2`-word bitsets are
/// compared with `cmp_orbit_wide` order matching `orbit_fp_factorized`.
pub(crate) fn generate_sym_fp_c(
    group: &[Vec<PermPlan>],
    order: &[usize],
    layout: &Layout,
    factor_plans: Option<&[FactorPlan]>,
) -> Option<String> {
    if group.is_empty() || group.len() > MAX_STANDALONE_SYM_ORDER || layout.words == 0 {
        return None;
    }
    if (0..layout.vars.len()).any(|i| {
        let n = layout.node(i);
        n.has_dyn_or_ref() || n.has_dynamic_witness()
    }) {
        return None;
    }

    // Collect non-identity permutations.
    let non_id: Vec<&Vec<PermPlan>> = group.iter().filter(|ps| ps.iter().any(|p| !p.is_identity())).collect();
    if non_id.is_empty() {
        return Some("static inline uint64_t tlx_state_fp(const uint64_t *s) { return tlx_fp_words(s, TLX_WORDS); }\n".into());
    }

    // Only variables that can actually change under at least one permutation
    // need to be permuted and compared (invariant variables always compare Equal).
    let moved_vars: Vec<usize> = order.iter().copied().filter(|&i| non_id.iter().any(|ps| !ps[i].is_identity())).collect();
    if moved_vars.is_empty() {
        return Some("static inline uint64_t tlx_state_fp(const uint64_t *s) { return tlx_fp_words(s, TLX_WORDS); }\n".into());
    }

    let mut cg = SymCGen::new();
    let mut body = String::with_capacity(8192);
    writeln!(body, "static inline uint64_t tlx_state_fp(const uint64_t *s) {{").unwrap();
    writeln!(body, "  uint64_t best[TLX_WORD_STORAGE], buf[TLX_WORD_STORAGE];").unwrap();
    writeln!(body, "  memcpy(best, s, TLX_WORDS * 8u);").unwrap();
    writeln!(body, "  memcpy(buf, s, TLX_WORDS * 8u);").unwrap();

    for (pi, plans) in non_id.iter().enumerate() {
        writeln!(body, "  {{ int less_ = 0;").unwrap();
        for &vi in &moved_vars {
            let plan = &plans[vi];
            match layout.var_loc(vi) {
                FieldLoc::Words(lo) => {
                    let w = layout.node(vi).words();
                    if w == 0 {
                        continue;
                    }
                    cg.emit_plan(plan, &format!("s + {lo}"), &format!("buf + {lo}"), 2, &mut body)?;
                    let wide_fp = factor_plans.and_then(|fps| fps.get(vi)).filter(|fp| fp.has_wide_bitset());
                    if let Some(fp) = wide_fp {
                        writeln!(body, "    if (!less_) {{ int c_ = 0;").unwrap();
                        cg.emit_cmp_orbit_wide(fp, &format!("buf + {lo}"), &format!("best + {lo}"), "c_", 3, &mut body)?;
                        writeln!(body, "      if (c_ > 0) goto sym_next_{pi}; if (c_ < 0) less_ = 1; }}").unwrap();
                    } else if w == 1 {
                        writeln!(
                            body,
                            "    if (!less_) {{ uint64_t a_ = buf[{lo}], b_ = best[{lo}]; if (a_ > b_) goto sym_next_{pi}; if (a_ < b_) less_ = 1; }}"
                        )
                        .unwrap();
                    } else {
                        writeln!(
                            body,
                            "    if (!less_) {{ int c_ = tlx_cmpw(buf + {lo}, best + {lo}, {w}u); if (c_ > 0) goto sym_next_{pi}; if (c_ < 0) less_ = 1; }}"
                        )
                        .unwrap();
                    }
                }
                FieldLoc::Bits(pos) => {
                    writeln!(body, "    {{ uint64_t raw_ = tlx_bget(s, {}, {}, {});", pos.word, pos.shift, pos.bits).unwrap();
                    if plan.is_identity() {
                        writeln!(body, "      uint64_t out_ = raw_;").unwrap();
                    } else {
                        writeln!(body, "      uint64_t in1_[1] = {{raw_}}, out1_[1] = {{0}};").unwrap();
                        cg.emit_plan(plan, "in1_", "out1_", 3, &mut body)?;
                        writeln!(body, "      uint64_t out_ = out1_[0];").unwrap();
                    }
                    writeln!(body, "      tlx_bset(buf, {}, {}, {}, out_);", pos.word, pos.shift, pos.bits).unwrap();
                    writeln!(
                        body,
                        "      if (!less_) {{ uint64_t b_ = tlx_bget(best, {}, {}, {}); if (out_ > b_) goto sym_next_{pi}; if (out_ < b_) less_ = 1; }} }}",
                        pos.word, pos.shift, pos.bits
                    )
                    .unwrap();
                }
            }
            if body.len() + cg.statics.len() > MAX_SYM_C_BYTES {
                return None;
            }
        }
        writeln!(body, "    if (less_) memcpy(best, buf, TLX_WORDS * 8u);").unwrap();
        writeln!(body, "  }} sym_next_{pi}: ;").unwrap();
    }
    writeln!(body, "  return tlx_fp_words(best, TLX_WORDS);").unwrap();
    writeln!(body, "}}\n").unwrap();

    Some(assemble_sym_helpers(&cg.statics, &body, cg.max_sort_ew))
}

/// VIEW payload for standalone C `View` / `SymView` fingerprint generation.
pub(crate) enum StandaloneView<'a> {
    Projected { steps: &'a [ViewCopyStep], words: usize },
    Compiled { view_words: usize, view_c_defs: String },
}

/// Generate C code for `Fingerprint::View` (when `sym` is `None`) or
/// `Fingerprint::SymView` (when `sym` is `Some((group, visit, order))`),
/// matching `EncModel::view_fp` / `EncModel::sym_view_fp` bit-for-bit.
/// Returns `(c_code, fp_fallible)`: when `fp_fallible` is `true`, defines
/// `tlx_state_fp_checked(const uint64_t *s, uint64_t *fp_out)`; otherwise
/// defines `tlx_state_fp(const uint64_t *s)`.
pub(crate) fn generate_view_fp_c(
    sym: Option<(&[Vec<PermPlan>], &[usize], &[usize])>,
    layout: &Layout,
    view: StandaloneView<'_>,
) -> Option<(String, bool)> {
    let mut cg = SymCGen::new();
    let mut body = String::with_capacity(8192);
    let (fallible, compiled_defs) = match &view {
        StandaloneView::Projected { .. } => (false, None),
        StandaloneView::Compiled { view_c_defs, .. } => (true, Some(view_c_defs.as_str())),
    };

    if fallible {
        writeln!(body, "static inline int tlx_state_fp_checked(const uint64_t *s, uint64_t *fp_out) {{").unwrap();
    } else {
        writeln!(body, "static inline uint64_t tlx_state_fp(const uint64_t *s) {{").unwrap();
    }

    let state_ptr = if let Some((group, visit, order)) = sym {
        if group.is_empty() || group.len() > MAX_STANDALONE_SYM_ORDER || layout.words == 0 {
            return None;
        }
        if (0..layout.vars.len()).any(|i| {
            let n = layout.node(i);
            n.has_dyn_or_ref() || n.has_dynamic_witness() || !n.is_orbit_cmp_safe()
        }) {
            return None;
        }
        let non_id: Vec<&Vec<PermPlan>> = visit.iter().map(|&idx| &group[idx]).filter(|ps| ps.iter().any(|p| !p.is_identity())).collect();
        let moved_vars: Vec<usize> = order.iter().copied().filter(|&i| non_id.iter().any(|ps| !ps[i].is_identity())).collect();
        if !non_id.is_empty() && !moved_vars.is_empty() {
            writeln!(body, "  uint64_t best[TLX_WORD_STORAGE], buf[TLX_WORD_STORAGE];").unwrap();
            writeln!(body, "  memcpy(best, s, TLX_WORDS * 8u);").unwrap();
            writeln!(body, "  memcpy(buf, s, TLX_WORDS * 8u);").unwrap();
            for (pi, plans) in non_id.iter().enumerate() {
                writeln!(body, "  {{ int less_ = 0;").unwrap();
                for &vi in &moved_vars {
                    let plan = &plans[vi];
                    let shape = &layout.vars[vi];
                    let node = layout.node(vi);
                    match layout.var_loc(vi) {
                        FieldLoc::Words(lo) => {
                            let w = node.words();
                            if w == 0 {
                                continue;
                            }
                            cg.emit_plan(plan, &format!("s + {lo}"), &format!("buf + {lo}"), 2, &mut body)?;
                            writeln!(body, "    if (!less_) {{ int c_ = 0;").unwrap();
                            cg.emit_cmp_tlc(shape, node, &format!("buf + {lo}"), &format!("best + {lo}"), "c_", 3, &mut body)?;
                            writeln!(body, "      if (c_ > 0) goto sym_next_{pi}; if (c_ < 0) less_ = 1; }}").unwrap();
                        }
                        FieldLoc::Bits(pos) => {
                            writeln!(body, "    {{ uint64_t raw_ = tlx_bget(s, {}, {}, {});", pos.word, pos.shift, pos.bits).unwrap();
                            if plan.is_identity() {
                                writeln!(body, "      uint64_t out_ = raw_;").unwrap();
                            } else {
                                writeln!(body, "      uint64_t in1_[1] = {{raw_}}, out1_[1] = {{0}};").unwrap();
                                cg.emit_plan(plan, "in1_", "out1_", 3, &mut body)?;
                                writeln!(body, "      uint64_t out_ = out1_[0];").unwrap();
                            }
                            writeln!(body, "      tlx_bset(buf, {}, {}, {}, out_);", pos.word, pos.shift, pos.bits).unwrap();
                            writeln!(
                                body,
                                "      if (!less_) {{ uint64_t b_ = tlx_bget(best, {}, {}, {}); int c_ = 0;",
                                pos.word, pos.shift, pos.bits
                            )
                            .unwrap();
                            cg.emit_cmp_tlc_word1(shape, node, "out_", "b_", "c_", 4, &mut body)?;
                            writeln!(body, "        if (c_ > 0) goto sym_next_{pi}; if (c_ < 0) less_ = 1; }} }}").unwrap();
                        }
                    }
                    if body.len() + cg.statics.len() > MAX_SYM_C_BYTES {
                        return None;
                    }
                }
                writeln!(body, "    if (less_) memcpy(best, buf, TLX_WORDS * 8u);").unwrap();
                writeln!(body, "  }} sym_next_{pi}: ;").unwrap();
            }
            "best"
        } else {
            "s"
        }
    } else {
        "s"
    };

    match view {
        StandaloneView::Projected { steps, words } => {
            if let [ViewCopyStep::Words(span)] = steps {
                writeln!(body, "  return tlx_fp_words({state_ptr} + {}u, {}u);", span.start, span.len()).unwrap();
            } else {
                writeln!(body, "  uint64_t vbuf[{}];", words.max(1)).unwrap();
                let mut off = 0usize;
                for step in steps {
                    match step {
                        ViewCopyStep::Words(r) => {
                            let len = r.len();
                            if len <= 4 {
                                for j in 0..len {
                                    writeln!(body, "  vbuf[{}] = {state_ptr}[{}];", off + j, r.start + j).unwrap();
                                }
                            } else {
                                writeln!(body, "  memcpy(vbuf + {off}u, {state_ptr} + {}u, {}u);", r.start, len * 8).unwrap();
                            }
                            off += len;
                        }
                        ViewCopyStep::Bits(pos) => {
                            writeln!(body, "  vbuf[{off}] = tlx_bget({state_ptr}, {}, {}, {});", pos.word, pos.shift, pos.bits).unwrap();
                            off += 1;
                        }
                    }
                }
                writeln!(body, "  return tlx_fp_words(vbuf, {words}u);").unwrap();
            }
            writeln!(body, "}}\n").unwrap();
        }
        StandaloneView::Compiled { view_words, .. } => {
            writeln!(body, "  uint64_t vbuf[{}];", view_words.max(1)).unwrap();
            writeln!(body, "  int rc_ = tlx_view_eval({state_ptr}, vbuf);").unwrap();
            writeln!(body, "  if (__builtin_expect(rc_ < 0, 0)) return rc_;").unwrap();
            writeln!(body, "  *fp_out = tlx_fp_words(vbuf, {view_words}u);").unwrap();
            writeln!(body, "  return TLX_OK;").unwrap();
            writeln!(body, "}}\n").unwrap();
        }
    }

    let mut prefix = String::new();
    if let Some(defs) = compiled_defs {
        prefix.push_str(defs);
    }
    prefix.push_str(&assemble_sym_helpers(&cg.statics, &body, cg.max_sort_ew));
    Some((prefix, fallible))
}

fn assemble_sym_helpers(statics: &str, body: &str, max_sort_ew: usize) -> String {
    let mut out = String::with_capacity(statics.len() + body.len() + 1024);
    if body.contains("tlx_cmpw_rev") {
        out.push_str(
            "static inline int tlx_cmpw_rev(const uint64_t *a, const uint64_t *b, uint32_t n) {\n\
               for (uint32_t i = n; i-- > 0;) {\n\
                 if (a[i] != b[i]) return a[i] < b[i] ? -1 : 1;\n\
               }\n\
               return 0;\n\
             }\n",
        );
    }
    if body.contains("tlx_cmp_bitset_tlc") {
        out.push_str(
            "static inline int tlx_cmp_bitset_tlc(const uint64_t *a, const uint64_t *b, uint32_t n) {\n\
               if (n == 1u) {\n\
                 uint64_t wa = a[0], wb = b[0];\n\
                 int ca = __builtin_popcountll(wa), cb = __builtin_popcountll(wb);\n\
                 if (ca != cb) return ca < cb ? -1 : 1;\n\
                 if (wa == wb) return 0;\n\
                 uint64_t bit = 1ULL << __builtin_ctzll(wa ^ wb);\n\
                 return (wa & bit) ? -1 : 1;\n\
               }\n\
               uint32_t ca = 0, cb = 0;\n\
               for (uint32_t i = 0; i < n; i++) { ca += (uint32_t)__builtin_popcountll(a[i]); cb += (uint32_t)__builtin_popcountll(b[i]); }\n\
               if (ca != cb) return ca < cb ? -1 : 1;\n\
               for (uint32_t i = 0; i < n; i++) {\n\
                 uint64_t d = a[i] ^ b[i];\n\
                 if (d) {\n\
                   uint64_t bit = 1ULL << __builtin_ctzll(d);\n\
                   return (a[i] & bit) ? -1 : 1;\n\
                 }\n\
               }\n\
               return 0;\n\
             }\n",
        );
    }
    if max_sort_ew > 0 {
        writeln!(
            out,
            "static void tlx_sym_sort_entries(uint64_t *arr, uint64_t n, uint32_t ew, uint32_t kw) {{\n\
               uint64_t key[{max_sort_ew}];\n\
               for (uint64_t i = 1; i < n; i++) {{\n\
                 memcpy(key, arr + i * ew, (size_t)ew * 8u);\n\
                 uint64_t j = i;\n\
                 while (j > 0 && tlx_cmpw(arr + (j - 1) * ew, key, kw) > 0) {{\n\
                   memcpy(arr + j * ew, arr + (j - 1) * ew, (size_t)ew * 8u);\n\
                   j--;\n\
                 }}\n\
                 memcpy(arr + j * ew, key, (size_t)ew * 8u);\n\
               }}\n\
             }}"
        )
        .unwrap();
    }
    out.push_str(statics);
    out.push_str(body);
    out
}
