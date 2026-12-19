//! C generation for statements and loops over iteration sources.

use std::fmt::Write;

use tlx_layout::layout::bitset_universe;
use tlx_layout::Shape;

use super::{no, temp, CGen, R};
use crate::inplace::Plan;
use crate::ir::*;

impl CGen<'_> {
    /// Append the code of `s` (indented `ind` levels) to `out`.
    pub(super) fn stmt(&mut self, s: &Stmt, ind: usize, out: &mut String) -> R<()> {
        let pad = "  ".repeat(ind.min(8));
        match s {
            Stmt::Compose { .. } => return no("action composition uses the compiled executor"),
            Stmt::Stop => {}
            Stmt::Emit => match &self.emit_target {
                Some(super::EmitTarget::Flag { flag, label }) => writeln!(out, "{pad}{{ {flag} = 1; goto {label}; }}").unwrap(),
                Some(super::EmitTarget::Then { flag, label, masks }) => {
                    let idx = if masks.len() == 1 {
                        0
                    } else {
                        masks.iter().position(|m| m == &self.assigned).expect("verified then assignment mask")
                    };
                    writeln!(out, "{pad}{{ {flag} = {}; goto {label}; }}", idx + 1).unwrap();
                }
                None => match self.action_id {
                    Some(id) => {
                        let w = self.ty.layout.words;
                        writeln!(out, "{pad}{{ emitted_ = 1; if (tlx_emit_state(h, cx, s1, {id}u, {w}u)) return TLX_STOP; }}").unwrap()
                    }
                    None => {
                        let w = self.ty.layout.words;
                        writeln!(out, "{pad}if (tlx_emit_state(h, cx, s1, 0u, {w}u)) return TLX_STOP;").unwrap()
                    }
                },
            },
            Stmt::Branches(bs) => {
                for b in bs {
                    writeln!(out, "{pad}{{").unwrap();
                    self.stmt(b, ind + 1, out)?;
                    writeln!(out, "{pad}}}").unwrap();
                }
            }
            Stmt::Guard { cond, then } => {
                let c = self.bool_expr(cond)?;
                writeln!(out, "{pad}if ({c}) {{").unwrap();
                self.stmt(then, ind + 1, out)?;
                writeln!(out, "{pad}}}").unwrap();
            }
            Stmt::If { cond, then, els } => {
                let c = self.bool_expr(cond)?;
                writeln!(out, "{pad}if ({c}) {{").unwrap();
                self.stmt(then, ind + 1, out)?;
                writeln!(out, "{pad}}} else {{").unwrap();
                self.stmt(els, ind + 1, out)?;
                writeln!(out, "{pad}}}").unwrap();
            }
            Stmt::Then { first, paths } => {
                let k = self.fresh();
                let (flag, label) = (format!("jn{k}"), format!("jn{k}_done"));
                writeln!(out, "{pad}{{ int {flag} = 0;").unwrap();
                let masks: Vec<Vec<bool>> = paths.iter().map(|p| p.assigned.clone()).collect();
                let saved = self.emit_target.replace(super::EmitTarget::Then { flag: flag.clone(), label: label.clone(), masks });
                let r = self.stmt(first, ind + 1, out);
                self.emit_target = saved;
                r?;
                writeln!(out, "{pad}{label}: ;").unwrap();
                if paths.len() == 1 {
                    writeln!(out, "{pad}if ({flag}) {{").unwrap();
                    let outer_assigned = self.assigned.clone();
                    for (a, b) in self.assigned.iter_mut().zip(&paths[0].assigned) {
                        *a |= *b;
                    }
                    let r = self.stmt(&paths[0].rest, ind + 1, out);
                    self.assigned = outer_assigned;
                    r?;
                    writeln!(out, "{pad}}} }}").unwrap();
                } else {
                    writeln!(out, "{pad}switch ({flag}) {{").unwrap();
                    for (idx, path) in paths.iter().enumerate() {
                        writeln!(out, "{pad}  case {}: {{", idx + 1).unwrap();
                        let outer_assigned = self.assigned.clone();
                        for (a, b) in self.assigned.iter_mut().zip(&path.assigned) {
                            *a |= *b;
                        }
                        let r = self.stmt(&path.rest, ind + 2, out);
                        self.assigned = outer_assigned;
                        r?;
                        writeln!(out, "{pad}    break;").unwrap();
                        writeln!(out, "{pad}  }}").unwrap();
                    }
                    writeln!(out, "{pad}}} }}").unwrap();
                }
            }
            Stmt::Let { temp: t, value, body } => {
                let v = self.expr(value)?;
                let ct = self.c_ty(value.ty)?;
                writeln!(out, "{pad}{{ {ct} {} = {v};", temp(*t)).unwrap();
                self.stmt(body, ind + 1, out)?;
                writeln!(out, "{pad}}}").unwrap();
            }
            Stmt::ForEach { bind, set, iter, body } => {
                // Inside a `Stmt::Repeat` path-counting body, loops count
                // paths rather than emitting successors: pass `None` so typed
                // `Subsets` streams uncapped and boxed sets route to the
                // streaming IR closure executor instead of `h->elems`.
                let mode = if self.in_count { None } else { Some(false) };
                let sorted = match iter {
                    IterMode::Enumerate => mode,
                    // `x' \subseteq S` streams `SUBSET S` in normalized order;
                    // `h->elems` materializes every element upfront, so route
                    // this loop to the streaming closure executor (as a host
                    // region inside `ENABLED`, or via action/init fallback).
                    IterMode::Normalized => return no("streaming normalized enumeration"),
                    // A quantifier's bound domain: in mixed mode `h->elems`
                    // refuses overflowing domains and streaming domains
                    // (`SUBSET S`, `kSubset(k, S)`) above `INLINE_STREAM_CAP`
                    // (or with statically unknown size) in O(1) memory so the
                    // caller falls back to the streaming interpreter, and
                    // enforces `-maxSetSize` on materialized domains via
                    // `ops::enumerate`.
                    IterMode::Bound => mode,
                };
                let h0 = self.handles;
                let mut inner = String::new();
                self.loop_body(*bind, body, |g| g.stmt(body, ind + 2, &mut inner))?;
                // (A guarded body does nothing where its guard is false.)
                let pred = match &**body {
                    Stmt::Guard { cond, .. } => Some(cond),
                    _ => None,
                };
                let lp = self.foreach(*bind, set, &inner, ind, h0, sorted, pred)?;
                out.push_str(&lp);
            }
            Stmt::Assign { var, value, body } => {
                if let Some(run) = crate::types::collect_unchanged_run(self.ty, s, |_| false) {
                    for &(_, w, mask, full) in &run.packed {
                        if full {
                            writeln!(out, "{pad}s1[{w}] = s0[{w}];").unwrap();
                        } else {
                            writeln!(out, "{pad}s1[{w}] = (s1[{w}] & 0x{:x}ULL) | (s0[{w}] & 0x{:x}ULL);", !mask, mask).unwrap();
                        }
                    }
                    for &(i, _) in &run.words {
                        let r = self.ty.var_word_range(i).expect("word-aligned unchanged var");
                        if !r.is_empty() {
                            writeln!(out, "{pad}memcpy(s1 + {}, s0 + {}, {} * 8);", r.start, r.start, r.len()).unwrap();
                        }
                    }
                    let saved: Vec<(usize, bool)> = run.vars.iter().map(|&v| (v, std::mem::replace(&mut self.assigned[v], true))).collect();
                    let r = self.stmt(run.rest, ind, out);
                    for (v, was) in saved {
                        self.assigned[v] = was;
                    }
                    r?;
                    return Ok(());
                }
                // Computed in place into the next state (an update writes
                // only its slots; `inplace`). The words of an unassigned
                // variable are never read (`NextVar` reads assigned ones,
                // regions get the statically assigned set, `Emit` runs
                // when all are assigned), so nothing is restored.
                let i = *var as usize;
                let sid = self.ty.var_sid[i];
                match self.ty.var_loc(i) {
                    FieldLoc::Words(off) => {
                        let n = self.words(sid);
                        let d = format!("d{}", self.fresh());
                        let mut code = String::new();
                        let planned = if value.ty == Ty::Enc(sid) {
                            let snap = self.snapshot();
                            let r = self.plan_into(&crate::inplace::plan(value, self.ty), &d, ind.min(8) + 1, &mut code);
                            if r.is_err() {
                                self.rollback(snap);
                                code.clear();
                            }
                            r.is_ok()
                        } else {
                            false
                        };
                        if !planned {
                            let src = self.encoded(value, sid)?;
                            writeln!(code, "{pad}  memmove({d}, {src}, {n} * 8);").unwrap();
                        }
                        writeln!(out, "{pad}{{ uint64_t *{d} = s1 + {off};").unwrap();
                        out.push_str(&code);
                        writeln!(out, "{pad}}}").unwrap();
                    }
                    FieldLoc::Bits(pos) => match (value.ty, self.ty.shape(sid).clone()) {
                        (Ty::Int, Shape::Int { lo, hi }) => {
                            let k = self.fresh();
                            let v = self.expr(value)?;
                            writeln!(
                                out,
                                "{pad}{{ int64_t v{k} = {v}; if (v{k} < {lo}LL || v{k} > {hi}LL) return TLX_ERR; tlx_bset(s1, {}, {}, {}, (uint64_t)(v{k} - ({lo}LL))); }}",
                                pos.word, pos.shift, pos.bits
                            )
                            .unwrap();
                        }
                        (Ty::Bool, Shape::Bool) => {
                            let v = self.expr(value)?;
                            writeln!(out, "{pad}tlx_bset(s1, {}, {}, {}, ({v}) ? 1ULL : 0ULL);", pos.word, pos.shift, pos.bits).unwrap();
                        }
                        _ => {
                            let src = self.encoded(value, sid)?;
                            writeln!(out, "{pad}tlx_bset(s1, {}, {}, {}, ({src})[0]);", pos.word, pos.shift, pos.bits).unwrap();
                        }
                    },
                }
                let was = std::mem::replace(&mut self.assigned[i], true);
                let r = self.stmt(body, ind, out);
                self.assigned[i] = was;
                r?;
            }
            Stmt::Error(_) => writeln!(out, "{pad}return TLX_ERR;").unwrap(),
            Stmt::Count(id) => writeln!(out, "{pad}cnt{id}++;").unwrap(),
            Stmt::Repeat { id, bind, set, body, rest } => {
                // tot = product over the elements of the paths through body
                // (stopping at 0); then run rest tot times.
                let h0 = self.handles;
                let mut inner = String::new();
                writeln!(inner, "{pad}    {{ uint64_t cnt{id} = 0;").unwrap();
                let saved_count = std::mem::replace(&mut self.in_count, true);
                let body_res = self.loop_body(*bind, body, |g| g.stmt(body, ind + 3, &mut inner));
                self.in_count = saved_count;
                body_res?;
                writeln!(
                    inner,
                    "{pad}    if (!cnt{id}) {{ tot{id} = 0; goto rep{id}_done; }} \
                     if (tot{id} > UINT64_MAX / cnt{id}) tot{id} = UINT64_MAX; else tot{id} *= cnt{id}; }}"
                )
                .unwrap();
                // Path-counting loop: pass `sorted = None` so typed `Subsets`
                // streams without the batch emission cap (short-circuiting at
                // `cnt == 0`) and boxed sets decline native materialization to
                // stream in the IR closure executor instead of `h->elems`.
                let lp = self.foreach(*bind, set, &inner, ind + 1, h0, None, None)?;
                writeln!(out, "{pad}{{ uint64_t tot{id} = 1;").unwrap();
                out.push_str(&lp);
                writeln!(out, "{pad}  rep{id}_done: ;").unwrap();
                writeln!(out, "{pad}  for (uint64_t rr{id} = 0; rr{id} < tot{id}; rr{id}++) {{").unwrap();
                let h1 = self.handles;
                let mut again = String::new();
                self.stmt(rest, ind + 2, &mut again)?;
                let again = self.released(&again, self.made_handles(h1), &format!("{pad}    "));
                out.push_str(&again);
                writeln!(out, "{pad}  }}").unwrap();
                writeln!(out, "{pad}}}").unwrap();
            }
        }
        Ok(())
    }

    /// Append statements computing the plan `p` into the words at `d` (a
    /// `uint64_t *` variable; see `inplace`).
    pub(super) fn plan_into(&mut self, p: &Plan, d: &str, ind: usize, out: &mut String) -> R<()> {
        let pad = "  ".repeat(ind);
        match p {
            Plan::Keep => {}
            Plan::Copy(e) => {
                let Ty::Enc(sid) = e.ty else { return no("boxed update") };
                let n = self.words(sid);
                let v = self.expr(e)?;
                writeln!(out, "{pad}memmove({d}, {v}, {n} * 8);").unwrap();
            }
            Plan::Let { temp: t, value, body } => {
                let ct = self.c_ty(value.ty)?;
                let v = self.expr(value)?;
                writeln!(out, "{pad}{{ {ct} {} = {v};", temp(*t)).unwrap();
                self.plan_into(body, d, ind + 1, out)?;
                writeln!(out, "{pad}}}").unwrap();
            }
            Plan::LetHere { temp: t, value, body } => {
                self.plan_into(value, d, ind, out)?;
                writeln!(out, "{pad}{{ const uint64_t *{} = {d};", temp(*t)).unwrap();
                self.plan_into(body, d, ind + 1, out)?;
                writeln!(out, "{pad}}}").unwrap();
            }
            Plan::At { base, update } => {
                self.plan_into(base, d, ind, out)?;
                match update {
                    crate::inplace::AtUpdate::Word { offset, value } => {
                        let d1 = format!("d{}", self.fresh());
                        writeln!(out, "{pad}{{ uint64_t *{d1} = {d} + {offset};").unwrap();
                        self.plan_into(value, &d1, ind + 1, out)?;
                        writeln!(out, "{pad}}}").unwrap();
                    }
                    crate::inplace::AtUpdate::Bits { pos, value: Some(ve) } => {
                        let v = self.expr(ve)?;
                        writeln!(out, "{pad}tlx_bset({d}, {}, {}, {}, ({v})[0]);", pos.word, pos.shift, pos.bits).unwrap();
                    }
                    crate::inplace::AtUpdate::Bits { value: None, .. } => {}
                }
            }
            Plan::AtIndex { base, arg, map, update } => {
                self.plan_into(base, d, ind, out)?;
                let k = self.fresh();
                let sl = self.slot_or(arg, map, "-1")?;
                match update {
                    crate::inplace::IndexUpdate::Words { elem_words, value } => {
                        writeln!(out, "{pad}{{ int64_t sl{k} = {sl}; if (sl{k} >= 0) {{ uint64_t *d{k} = {d} + sl{k} * {elem_words};")
                            .unwrap();
                        self.plan_into(value, &format!("d{k}"), ind + 1, out)?;
                        writeln!(out, "{pad}}} }}").unwrap();
                    }
                    crate::inplace::IndexUpdate::Bits { slot, value: Some(ve) } => {
                        let v = self.expr(ve)?;
                        let SlotLayout::Bits { bits, top } = *slot else {
                            unreachable!("word slot in IndexUpdate::Bits");
                        };
                        writeln!(
                            out,
                            "{pad}{{ int64_t sl{k} = {sl}; if (sl{k} >= 0) {{ const uint64_t *v{k} = {v}; tlx_sset({d}, {bits}, {top}, (uint64_t)sl{k}, v{k}[0]); }} }}"
                        )
                        .unwrap();
                    }
                    crate::inplace::IndexUpdate::Bits { value: None, .. } => {
                        writeln!(out, "{pad}(void)({sl});").unwrap();
                    }
                }
            }
            Plan::If { cond, then, els } => {
                let c = self.bool_expr(cond)?;
                writeln!(out, "{pad}if ({c}) {{").unwrap();
                self.plan_into(then, d, ind + 1, out)?;
                writeln!(out, "{pad}}} else {{").unwrap();
                self.plan_into(els, d, ind + 1, out)?;
                writeln!(out, "{pad}}}").unwrap();
            }
            Plan::Concat(parts) => {
                for (off, part) in parts {
                    let d1 = format!("d{}", self.fresh());
                    writeln!(out, "{pad}{{ uint64_t *{d1} = {d} + {off};").unwrap();
                    self.plan_into(part, &d1, ind + 1, out)?;
                    writeln!(out, "{pad}}}").unwrap();
                }
            }
            Plan::Insert { set, elem, elem_words, max_card } => {
                self.plan_into(set, d, ind, out)?;
                let x = self.expr(elem)?;
                writeln!(out, "{pad}if (!tlx_sorted_add({d}, {x}, {elem_words}, {max_card})) return TLX_ERR;").unwrap();
            }
            Plan::Bits { op, a, b } => {
                self.plan_into(a, d, ind, out)?;
                let Ty::Enc(sid) = b.ty else { return no("boxed set") };
                let n = self.words(sid);
                let y = self.expr(b)?;
                let o = match op {
                    SetOp::Union => "|= y_[i_]",
                    SetOp::Inter => "&= y_[i_]",
                    SetOp::Diff => "&= ~y_[i_]",
                };
                writeln!(out, "{pad}{{ const uint64_t *y_ = {y}; for (int i_ = 0; i_ < {n}; i_++) {d}[i_] {o}; }}").unwrap();
            }
        }
        Ok(())
    }

    /// Generate the body `body` of a statement loop binding `bind` with
    /// `f`, noting (mixed mode) the temps that depend on the element.
    fn loop_body(&mut self, bind: Temp, body: &Stmt, f: impl FnOnce(&mut Self) -> R<()>) -> R<()> {
        if !self.mixing {
            return f(self);
        }
        let mut bound = std::collections::HashSet::from([bind]);
        crate::lower::stmt_bound_temps(body, &mut bound);
        self.stmt_loops.push(bound);
        let r = f(self);
        self.stmt_loops.pop();
        r
    }

    /// Loop over the elements of an iteration source, binding `bind` and
    /// running `body`, which releases the handles it makes if any were made
    /// since `handles` (a value of `self.handles`, taken before generating
    /// `body`). `sorted`: a statement loop (in normalized order if true),
    /// which (mixed mode) may loop over the elements of a boxed set; None:
    /// an expression loop (over typed sources only). `pred`: the body does
    /// nothing for an element on which it is false (a filter, an existential
    /// quantifier...): its leading tests of constant fields select the ranks
    /// of a bitset of union elements looped over (`rankmask`).
    #[allow(clippy::too_many_arguments)] // the loop's source, body text and position, and how it may be narrowed: every caller passes all of them
    pub(super) fn foreach(
        &mut self,
        bind: Temp,
        set: &Expr,
        body: &str,
        ind: usize,
        handles: usize,
        sorted: Option<bool>,
        pred: Option<&Expr>,
    ) -> R<String> {
        let pad = "  ".repeat(ind);
        let body = &self.released(body, self.made_handles(handles), &format!("{pad}  "));
        let t = temp(bind);
        // (A stored set's elements are normalized: also the sorted order.)
        if let ExprKind::RefElems(x) = &*set.kind {
            return self.ref_elems_loop(x, &t, body, &pad);
        }
        if !set.is_typed_source() || sorted == Some(true) {
            if !self.mixing || sorted.is_none() || set.ty != Ty::Val || self.temps[bind as usize] != Ty::Val {
                return no(if sorted == Some(true) { "sorted enumeration" } else { "iteration over a boxed set" });
            }
            // The elements as consecutive handles.
            let s = self.expr(set)?;
            let k = self.fresh();
            self.handles += 1;
            let mut out = String::new();
            writeln!(
                out,
                "{pad}{{ uint64_t f{k}, n{k}; if (h->elems(cx, {s}, {}, &f{k}, &n{k})) return TLX_ERR;",
                (sorted == Some(true)) as u32
            )
            .unwrap();
            writeln!(out, "{pad}for (uint64_t i{k} = 0; i{k} < n{k}; i{k}++) {{ uint64_t {t} = f{k} + i{k};").unwrap();
            out.push_str(body);
            writeln!(out, "{pad}}} }}").unwrap();
            return Ok(out);
        }
        if let ExprKind::SortedMapKeys { map, plan } = &*set.kind {
            let Ty::Enc(sid) = map.ty else { return no("sorted map keys of boxed value") };
            let Some(d) = crate::types::sorted_map_dims(self.ty.shape(sid)) else { return no("not a sorted map") };
            let ew = d.entry_words();
            let m = self.expr(map)?;
            let k = self.fresh();
            if let Some(plan) = plan {
                let cap = d.max_card.max(1);
                self.charge_stack_words(cap)?;
                let p = self.static_words(plan);
                return Ok(format!(
                    "{pad}{{ const uint64_t *M{k} = {m}; uint64_t I{k}[{cap}]; tlx_order_strided_indices({p}, M{k}, {ew}, I{k});\n{pad}for (uint64_t i{k} = 0; i{k} < M{k}[0]; i{k}++) {{ const uint64_t *{t} = M{k} + 1 + I{k}[i{k}] * {ew};\n{body}{pad}}} }}\n"
                ));
            }
            return Ok(format!(
                "{pad}{{ const uint64_t *M{k} = {m};\n{pad}for (uint64_t i{k} = 0; i{k} < M{k}[0]; i{k}++) {{ const uint64_t *{t} = M{k} + 1 + i{k} * {ew};\n{body}{pad}}} }}\n"
            ));
        }
        if let ExprKind::OrderedSet { set, plan } = &*set.kind {
            let Ty::Enc(sid) = set.ty else { return no("ordered boxed set") };
            let Shape::Set { elem, max_card, .. } = self.ty.shape(sid).clone() else { return no("ordered non-set") };
            if let Some(u) = bitset_universe(&elem) {
                let nw = self.words(sid);
                let keys = self.static_words(&plan[plan[crate::encoded_order::schema::SPAN] as usize..]);
                let s = self.expr(set)?;
                let k = self.fresh();
                let (en, digits) = self.unrank_code(&elem, k)?;
                let u_usize = usize::try_from(u).map_err(|_| super::Unsupported("native stack frame exceeds budget".into()))?;
                self.charge_stack_words(u_usize.max(1))?;
                self.charge_stack_words(en)?;
                return Ok(format!("{pad}{{ uint64_t I{k}[{u}]; uint64_t N{k} = tlx_order_bit_indices({keys}, {s}, {nw}, I{k});\n{pad}for (uint64_t i{k} = 0; i{k} < N{k}; i{k}++) {{ uint64_t q{k} = I{k}[i{k}]; uint64_t R{k}[{en}]; {digits} const uint64_t *{t} = R{k};\n{body}{pad}}} }}\n"));
            }
            let cap = max_card.max(1);
            self.charge_stack_words(cap)?;
            let en = plan[crate::encoded_order::schema::WIDTH];
            let p = self.static_words(plan);
            let s = self.expr(set)?;
            let k = self.fresh();
            return Ok(format!("{pad}{{ const uint64_t *S{k} = {s}; uint64_t I{k}[{cap}]; tlx_order_indices({p}, S{k}, I{k});\n{pad}for (uint64_t i{k} = 0; i{k} < S{k}[0]; i{k}++) {{ const uint64_t *{t} = S{k} + 1 + I{k}[i{k}] * {en};\n{body}{pad}}} }}\n"));
        }
        if let ExprKind::ConstElems { elem, words, count } = &*set.kind {
            let n = self.words(*elem);
            let arr = self.static_words(words);
            let k = self.fresh();
            return Ok(format!(
                "{pad}for (uint32_t c{k} = 0; c{k} < {count}; c{k}++) {{ const uint64_t *{t} = {arr} + c{k} * {n};\n{body}{pad}}}\n"
            ));
        }
        if let ExprKind::IntRange(lo, hi) = &*set.kind {
            let (lo, hi) = (self.int_expr(lo)?, self.int_expr(hi)?);
            return Ok(format!("{pad}for (int64_t {t} = {lo}, {t}_hi = {hi}; {t} <= {t}_hi; {t}++) {{\n{body}{pad}}}\n"));
        }
        if let ExprKind::Subsets { set: x, min_card, max_card } = &*set.kind {
            // Ranks of the elements, then each k-combination of them in
            // lexicographic order, for the sizes in min_card..=max_card.
            let Ty::Enc(sid) = x.ty else { return no("subsets of a boxed set") };
            let n = self.words(sid);
            // `uint32_t ssRK[64]` + `uint32_t ssI[64]` = 512 bytes, plus `uint64_t ssT[n]`.
            self.charge_stack_bytes(64 * 4 * 2)?;
            self.charge_stack_words(n.max(1))?;
            let s = self.expr(x)?;
            let k = self.fresh();
            let mut out = String::new();
            writeln!(out, "{pad}{{ const uint64_t *ssS{k} = {s}; uint32_t ssRK{k}[64]; uint32_t ssn{k} = 0;").unwrap();
            writeln!(out, "{pad}for (uint32_t ssw{k} = 0; ssw{k} < {n}; ssw{k}++) {{ uint64_t ssB{k} = ssS{k}[ssw{k}]; while (ssB{k}) {{ if (ssn{k} == 24) return TLX_ERR; ssRK{k}[ssn{k}++] = ssw{k} * 64 + (uint32_t)__builtin_ctzll(ssB{k}); ssB{k} &= ssB{k} - 1; }} }}").unwrap();
            let hi = if *max_card == u32::MAX { format!("ssn{k}") } else { format!("({max_card} < ssn{k} ? {max_card} : ssn{k})") };
            if sorted.is_some() && !self.in_enabled && !self.in_count {
                let mask =
                    tlx_native::mixed::subset_range_refusal_mask(*min_card, *max_card, tlx_native::mixed::INLINE_STREAM_CAP as usize);
                if mask != 0 {
                    writeln!(out, "{pad}if ((0x{mask:x}U >> ssn{k}) & 1U) return TLX_ERR;").unwrap();
                }
            }
            writeln!(out, "{pad}for (uint32_t ssk{k} = {min_card}; ssk{k} <= {hi}; ssk{k}++) {{ uint32_t ssI{k}[64]; for (uint32_t ssj{k} = 0; ssj{k} < ssk{k}; ssj{k}++) ssI{k}[ssj{k}] = ssj{k};").unwrap();
            writeln!(out, "{pad}for (;;) {{ uint64_t ssT{k}[{n}] = {{0}}; for (uint32_t ssj{k} = 0; ssj{k} < ssk{k}; ssj{k}++) ssT{k}[ssRK{k}[ssI{k}[ssj{k}]] / 64] |= 1ULL << (ssRK{k}[ssI{k}[ssj{k}]] % 64);").unwrap();
            writeln!(out, "{pad}  const uint64_t *{t} = ssT{k};").unwrap();
            out.push_str(body);
            writeln!(out, "{pad}  uint32_t ssi{k} = ssk{k}; while (ssi{k} > 0 && ssI{k}[ssi{k} - 1] == ssn{k} - ssk{k} + ssi{k} - 1) ssi{k}--; if (ssi{k} == 0) break;").unwrap();
            writeln!(out, "{pad}  ssI{k}[ssi{k} - 1]++; for (uint32_t ssj{k} = ssi{k}; ssj{k} < ssk{k}; ssj{k}++) ssI{k}[ssj{k}] = ssI{k}[ssj{k} - 1] + 1; }} }} }}").unwrap();
            return Ok(out);
        }
        let Ty::Enc(sid) = set.ty else { return no("iteration over a boxed set") };
        let Shape::Set { elem, .. } = self.ty.shape(sid).clone() else { return no("iteration over a non-set") };
        let s = self.expr(set)?;
        let k = self.fresh();
        let mut out = String::new();
        if bitset_universe(&elem).is_some() {
            let (kk, digits) = self.unrank_code(&elem, k)?;
            self.charge_stack_words(kk)?;
            let n = self.words(sid);
            let mask = self.mask_of(&elem, n, bind, pred, k);
            writeln!(out, "{pad}{{ const uint64_t *S{k} = {s};").unwrap();
            writeln!(out, "{pad}for (uint32_t w{k} = 0; w{k} < {n}; w{k}++) {{ uint64_t B{k} = S{k}[w{k}]{mask};").unwrap();
            writeln!(out, "{pad}while (B{k}) {{ uint64_t q{k} = w{k} * 64 + (uint64_t)__builtin_ctzll(B{k}); uint64_t R{k}[{kk}]; {digits}B{k} &= B{k} - 1;").unwrap();
            writeln!(out, "{pad}  const uint64_t *{t} = R{k};").unwrap();
            out.push_str(body);
            writeln!(out, "{pad}}} }} }}").unwrap();
        } else {
            let en = self.words(self.find_sid(&elem)?);
            writeln!(out, "{pad}{{ const uint64_t *S{k} = {s};").unwrap();
            writeln!(out, "{pad}for (uint64_t i{k} = 0; i{k} < S{k}[0]; i{k}++) {{").unwrap();
            writeln!(out, "{pad}  const uint64_t *{t} = S{k} + 1 + i{k} * {en};").unwrap();
            out.push_str(body);
            writeln!(out, "{pad}}} }}").unwrap();
        }
        Ok(out)
    }

    /// ` & <mask>[w{k}]` restricting the loop over the `n`-word bitset of
    /// `elem` elements to the ranks that can pass `pred` (`rankmask`), or
    /// nothing (`k`: the loop's number, see the variable `w{k}`).
    pub(super) fn mask_of(&mut self, elem: &Shape, n: usize, bind: Temp, pred: Option<&Expr>, k: usize) -> String {
        let Some(m) = pred.and_then(|p| crate::rankmask::rank_mask(self.ty, elem, n, bind, p)) else { return String::new() };
        let name = self.static_words(&m);
        format!(" & {name}[w{k}]")
    }

    /// C code computing, from a rank in `q{k}`, the element's encoding in a
    /// local array `R{k}` (its size is returned): scalars are their rank,
    /// flat products their digits (mixed radix), unions of those an arm
    /// index followed by the arm's digits (zero-padded).
    pub(super) fn unrank_code(&mut self, elem: &Shape, k: usize) -> R<(usize, String)> {
        let digits_into = |shape: &Shape, radices: &[u64], first: usize| -> String {
            let mut d = String::new();
            let parts: Option<Vec<&Shape>> = match shape {
                Shape::Tuple(es) => Some(es.iter().collect()),
                Shape::Record(fs) => Some(fs.iter().map(|(_, f)| f).collect()),
                _ => None,
            };
            let fl = FieldLayout::of_shape(shape);
            for (i, c) in radices.iter().enumerate().rev() {
                match (&fl, &parts) {
                    (Some(fl), Some(ps)) => {
                        if tlx_layout::layout::words(ps[i]) == 0 {
                            write!(d, "q{k} /= {c}ULL; ").unwrap();
                        } else {
                            match fl.locs[i] {
                                FieldLoc::Words(w) => {
                                    write!(d, "R{k}[{}] = q{k} % {c}ULL; q{k} /= {c}ULL; ", first + w).unwrap();
                                }
                                FieldLoc::Bits(pos) => {
                                    write!(
                                        d,
                                        "tlx_bset(R{k}, {}, {}, {}, q{k} % {c}ULL); q{k} /= {c}ULL; ",
                                        first + pos.word,
                                        pos.shift,
                                        pos.bits
                                    )
                                    .unwrap();
                                }
                            }
                        }
                    }
                    _ => {
                        if tlx_layout::layout::words(shape) > 0 {
                            write!(d, "R{k}[{}] = q{k} % {c}ULL; q{k} /= {c}ULL; ", first + i).unwrap();
                        } else {
                            write!(d, "q{k} /= {c}ULL; ").unwrap();
                        }
                    }
                }
            }
            d
        };
        if elem.is_scalar() {
            let w = tlx_layout::layout::words(elem).max(1);
            return Ok((w, digits_into(elem, &[elem.cardinality().unwrap_or(1)], 0)));
        }
        if let Some(r) = crate::lower::flat_radices(elem) {
            let w = tlx_layout::layout::words(elem).max(1);
            let mut d = format!("memset(R{k}, 0, sizeof R{k}); ");
            d.push_str(&digits_into(elem, &r, 0));
            return Ok((w, d));
        }
        if let Some(arms) = crate::lower::union_radices(elem) {
            let Shape::Union(arm_shapes) = elem else { unreachable!() };
            let w = self.words(self.find_sid(elem)?).max(1);
            let mut d = format!("memset(R{k}, 0, sizeof R{k}); ");
            for (i, r) in arms.iter().enumerate() {
                let card: u64 = r.iter().product();
                write!(d, "if (q{k} < {card}ULL) {{ R{k}[0] = {i}; {}}} else {{ q{k} -= {card}ULL; ", digits_into(&arm_shapes[i], r, 1))
                    .unwrap();
            }
            d.push_str(&"} ".repeat(arms.len()));
            return Ok((w, d));
        }
        if crate::lower::rankable(elem) {
            // Products and unions of those: digits recursively, each part
            // from its own rank.
            let w = self.words(self.find_sid(elem)?).max(1);
            let mut d = format!("memset(R{k}, 0, sizeof R{k}); ");
            let mut fresh = 0;
            self.unrank_nested(elem, &format!("q{k}"), 0, k, &mut fresh, &mut d)?;
            return Ok((w, d));
        }
        no("bitset of composite elements")
    }

    /// C code writing the encoding of the value of rank `q` (a variable it
    /// may modify) of rankable shape `s` into `R{k}[off..]`.
    fn unrank_nested(&mut self, s: &Shape, q: &str, off: usize, k: usize, fresh: &mut usize, d: &mut String) -> R<()> {
        self.unrank_nested_into(s, q, (&format!("R{k}"), off), k, fresh, d)
    }

    fn unrank_nested_into(&mut self, s: &Shape, q: &str, (dst, off): (&str, usize), k: usize, fresh: &mut usize, d: &mut String) -> R<()> {
        let var = |fresh: &mut usize| {
            *fresh += 1;
            format!("q{k}_{fresh}")
        };
        match s {
            Shape::Int { .. } | Shape::Atom(_) | Shape::Bool => {
                if tlx_layout::layout::words(s) > 0 {
                    write!(d, "{dst}[{off}] = {q}; ").unwrap();
                }
            }
            // A set whose rank is its bitset (none: a set over an empty
            // universe has no words).
            Shape::Set { .. } if crate::lower::word_ranked_set(s) => {
                if self.words(self.find_sid(s)?) > 0 {
                    write!(d, "{dst}[{off}] = {q}; ").unwrap();
                }
            }
            Shape::Set { .. } if crate::lower::interval_ranked_set(s) => {
                let tbl_words = crate::lower::interval_unrank_table(s).expect("interval_ranked_set");
                let items: Vec<String> = tbl_words.iter().map(|w| format!("{w}ULL")).collect();
                let tbl = self.static_array("iv", "uint64_t", &items, "0ULL");
                write!(d, "{dst}[{off}] = {tbl}[{q}]; ").unwrap();
            }
            Shape::Set { elem, witness: tlx_layout::SetWitness::Interval, .. } if **elem == Shape::Never => {}
            Shape::Tuple(_) | Shape::Record(_) => {
                let parts: Vec<Shape> = match s {
                    Shape::Tuple(es) => es.to_vec(),
                    Shape::Record(fs) => fs.iter().map(|(_, f)| f.clone()).collect(),
                    _ => unreachable!(),
                };
                let fl = FieldLayout::of_shape(s).expect("Tuple or Record");
                for (p, loc) in parts.iter().zip(fl.locs.iter().copied()).rev() {
                    let Some(c) = p.cardinality() else { return no("unranked part without cardinality") };
                    let v = var(fresh);
                    write!(d, "uint64_t {v} = {q} % {c}ULL; {q} /= {c}ULL; ").unwrap();
                    match loc {
                        FieldLoc::Bits(pos) => {
                            if p.is_scalar() || crate::lower::word_ranked_set(p) {
                                write!(d, "tlx_bset({dst}, {}, {}, {}, {v}); ", off + pos.word, pos.shift, pos.bits).unwrap();
                            } else {
                                self.charge_stack_words(1)?;
                                let sub = var(fresh);
                                write!(d, "uint64_t {sub}[1] = {{0}}; ").unwrap();
                                self.unrank_nested_into(p, &v, (&sub, 0), k, fresh, d)?;
                                write!(d, "tlx_bset({dst}, {}, {}, {}, {sub}[0]); ", off + pos.word, pos.shift, pos.bits).unwrap();
                            }
                        }
                        FieldLoc::Words(w) => {
                            if tlx_layout::layout::words(p) > 0 {
                                self.unrank_nested_into(p, &v, (dst, off + w), k, fresh, d)?;
                            }
                        }
                    }
                }
            }
            Shape::Union(arms) => {
                for (i, a) in arms.iter().enumerate() {
                    let Some(c) = a.cardinality() else { return no("unranked arm without cardinality") };
                    write!(d, "if ({q} < {c}ULL) {{ {dst}[{off}] = {i}; ").unwrap();
                    self.unrank_nested_into(a, q, (dst, off + 1), k, fresh, d)?;
                    write!(d, "}} else {{ {q} -= {c}ULL; ").unwrap();
                }
                d.push_str(&"} ".repeat(arms.len()));
            }
            _ => return no("bitset of composite elements"),
        }
        Ok(())
    }
}
