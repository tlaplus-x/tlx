//! Compile-time column projection of constant indexed tables (`C[idx].f1...fk`,
//! `C[idx]...[const_key]`, `Len(C[idx]...)`, and `const_key \in DOMAIN C[idx]...`).
//!
//! Trace-validation and table-driven specifications commonly index a large
//! constant sequence or integer-keyed function `C` (such as a heterogeneous log
//! of event records) by a runtime integer `idx` and project scalar or compact
//! fields from it. Because `C` is heterogeneous across rows, encoding `C` as a
//! whole fails and leaves boxed `Apply` / `ValField` / `ValOp` host callbacks at
//! every projection site.
//!
//! For any specific projection chain `P(C[idx])`, evaluating `P` on each entry
//! of `C` at lowering time produces a homogeneous column (with missing-field /
//! out-of-domain rows marked by a sentinel). Lowering that column directly to
//! `ExprKind::Lookup` (for `Bool` / `Int` / `InDomain` / `Len`) or
//! `ExprKind::Recode` (for `Atom` and compact `<= 4`-word encoded shapes)
//! compiles every projection into $O(1)$ table loads across all four backends
//! while preserving exact TLC errors via `ExprKind::Fail` / sentinel checks.

use std::sync::Arc;

use tlx_sema::builtins::Builtin as B;
use tlx_sema::hir::{self, DefKind, ExprKind as H, OpRef};
use tlx_value::{Sym, Value};

use super::*;

/// Maximum row span `hi - lo + 1` of a constant indexed table projected into a
/// static lookup/recode column (covers multi-thousand-line trace logs).
const MAX_CONST_TABLE_LEN: usize = 16_384;

/// Maximum projection chain depth unwrapped along a constant-table spine.
const MAX_PROJ_DEPTH: usize = 32;

/// Maximum encoded word width for non-scalar compact column projections.
const MAX_COMPACT_WORDS: usize = 4;

/// One compile-time projection step applied to each entry of a constant table.
#[derive(Clone, Debug)]
enum ProjStep {
    Field(Sym),
    Subscript(Value),
    Len,
    InDomain(Value),
}

/// Unwrapped constant-table projection spine `steps(table[idx])`.
struct TableSpine {
    table: Value,
    idx: hir::Expr,
    idx_env: LEnv,
    idx_primed: bool,
    steps: Vec<ProjStep>,
}

/// How the runtime index `idx` is prepared for an $O(1)$ table load.
enum IdxPlan {
    /// Already an encoded zero-based scalar in `Shape::Int { lo, hi }` (or
    /// `lo..=ehi` when `allow_direct_hi_oob` is true).
    Direct { idx_enc: Expr, always_in_range: bool },
    /// General `Ty::Int` index guarded by `lo <= idx && idx <= hi`.
    Guarded { bind: Option<(Temp, Expr)>, in_range: Expr, idx_enc: Expr },
}

impl Lowerer<'_> {
    /// Lower `record.field` as a constant-table column projection if `record`
    /// peels to `C[idx]` (possibly through intermediate projections / aliases).
    pub(super) fn try_const_table_field(&mut self, record: &hir::Expr, field: &str, env: &LEnv, st: &St) -> Option<Expr> {
        let spine = self.extract_const_table_spine(record, env, st, Some(ProjStep::Field(Sym::new(field))))?;
        self.lower_const_table_spine(spine, st)
    }

    /// Lower `func[arg]` as a constant-table column projection when `arg` is a
    /// constant key indexing a projected constant table.
    pub(super) fn try_const_table_subscript(&mut self, func: &hir::Expr, arg: &hir::Expr, env: &LEnv, st: &St) -> Option<Expr> {
        let key = self.const_value(arg, env)?;
        let spine = self.extract_const_table_spine(func, env, st, Some(ProjStep::Subscript(key)))?;
        self.lower_const_table_spine(spine, st)
    }

    /// Lower `Len(s)` as a constant-table column projection.
    pub(super) fn try_const_table_len(&mut self, s: &hir::Expr, env: &LEnv, st: &St) -> Option<Expr> {
        let spine = self.extract_const_table_spine(s, env, st, Some(ProjStep::Len))?;
        self.lower_const_table_spine(spine, st)
    }

    /// Lower `key \in DOMAIN target` as a constant-table boolean column
    /// projection when `key` is a compile-time constant.
    pub(super) fn try_const_table_in_domain(
        &mut self,
        key: &hir::Expr,
        target: &hir::Expr,
        key_env: &LEnv,
        target_env: &LEnv,
        st: &St,
    ) -> Option<Expr> {
        let key_val = self.const_value(key, key_env)?;
        let spine = self.extract_const_table_spine(target, target_env, st, Some(ProjStep::InDomain(key_val)))?;
        self.lower_const_table_spine(spine, st)
    }

    /// Whether `e` peels to a constant-table indexed expression (`C[idx]` or a
    /// projection of one), so `let_temps` can defer boxing a 0-ary `LET` alias
    /// whose uses are all projections.
    pub(super) fn is_const_table_spine(&self, e: &hir::Expr, env: &LEnv, st: &St) -> bool {
        self.extract_const_table_spine(e, env, st, None).is_some()
    }

    /// Whether every syntactic reference to 0-ary `LET` definition `target` in
    /// `defs` and `body` sits directly inside a projection (`.field`,
    /// `[const_key]`, `Len`, `DOMAIN`, or another projected `LET` alias).
    pub(super) fn let_def_all_projected(&self, target: hir::DefId, defs: &[hir::DefId], body: &hir::Expr) -> bool {
        let target = self.ip.redirect_def(target);
        // Fixed-point: a sibling 0-ary LET def whose body is a projection chain
        // rooted at a projected def is itself transparent if all its uses are
        // also projected.
        let mut projected = vec![target];
        loop {
            let mut added = false;
            for d in defs {
                let rd = self.ip.redirect_def(*d);
                if projected.contains(&rd) {
                    continue;
                }
                let def = &self.ip.prog.defs[rd.idx()];
                if !def.params.is_empty() {
                    continue;
                }
                if let DefKind::Op(b) = &def.kind {
                    if expr_mentions_any_def(self.ip, b, &projected) && is_projection_chain_of(self.ip, b, &projected) {
                        projected.push(rd);
                        added = true;
                    }
                }
            }
            if !added {
                break;
            }
        }
        for &rd in &projected {
            if !uses_only_projected(self.ip, body, rd) {
                return false;
            }
            for o in defs {
                let ro = self.ip.redirect_def(*o);
                if let DefKind::Op(b) = &self.ip.prog.defs[ro.idx()].kind {
                    if projected.contains(&ro) && is_projection_chain_of(self.ip, b, &projected) {
                        continue;
                    }
                    if !uses_only_projected(self.ip, b, rd) {
                        return false;
                    }
                }
            }
        }
        true
    }

    /// Peel 0-ary defs, thunks, and deferring pure operator calls while
    /// respecting the current `primed` flag (never reading an unprimed LET
    /// cache under a prime).
    fn peel_for_spine(&self, e: &hir::Expr, env: &LEnv, primed: bool) -> Option<(hir::Expr, LEnv)> {
        if primed == self.primed {
            self.peel_call(e, env)
        } else {
            self.peel_in(e, env, primed)
        }
    }

    fn extract_const_table_spine(&self, start: &hir::Expr, env: &LEnv, st: &St, outer_step: Option<ProjStep>) -> Option<TableSpine> {
        let mut steps: Vec<ProjStep> = outer_step.into_iter().collect();
        let mut cur = start.clone();
        let mut cur_env = env.clone();
        let mut idx_primed = self.primed;

        for _ in 0..MAX_PROJ_DEPTH {
            let (p, penv) = self.peel_for_spine(&cur, &cur_env, idx_primed)?;
            match &*p.kind {
                H::Field { record, field } => {
                    steps.push(ProjStep::Field(Sym::new(field)));
                    cur = record.clone();
                    cur_env = penv;
                }
                H::FnApp { func, args } if args.len() == 1 => {
                    if let Some(table) = self.const_value(func, &penv) {
                        if is_int_indexed_table(&table) {
                            steps.reverse();
                            return Some(TableSpine { table, idx: args[0].clone(), idx_env: penv, idx_primed, steps });
                        }
                    }
                    let key = self.const_value(&args[0], &penv)?;
                    steps.push(ProjStep::Subscript(key));
                    cur = func.clone();
                    cur_env = penv;
                }
                H::Builtin { op: B::Prime, args } if args.len() == 1 && !idx_primed && !st.init => {
                    idx_primed = true;
                    cur = args[0].clone();
                    cur_env = penv;
                }
                _ => return None,
            }
        }
        None
    }

    fn lower_const_table_spine(&mut self, spine: TableSpine, st: &St) -> Option<Expr> {
        let (lo, entries) = extract_int_table_entries(&spine.table)?;
        let span = entries.len();
        let hi = lo.checked_add(span as i64 - 1)?;

        let mut leaves = Vec::with_capacity(span);
        let mut ok_vals = Vec::new();
        for entry in &entries {
            let leaf = entry.as_ref().and_then(|v| eval_proj_steps(v, &spine.steps));
            if let Some(ref v) = leaf {
                ok_vals.push(v.clone());
            }
            leaves.push(leaf);
        }
        if ok_vals.is_empty() || ok_vals.iter().any(typed::has_non_reducible_lazy_set) {
            return None;
        }
        let has_missing = ok_vals.len() < span;

        let mark = self.frame.snapshot();
        let saved_primed = std::mem::replace(&mut self.primed, spine.idx_primed);
        let raw_idx = self.expr(&spine.idx, &spine.idx_env, st);
        self.primed = saved_primed;

        let out = if ok_vals.iter().all(|v| matches!(v, Value::Bool(_))) {
            self.emit_bool_column(lo, hi, &leaves, has_missing, raw_idx)
        } else if ok_vals.iter().all(|v| matches!(v, Value::Int(_))) {
            self.emit_int_column(lo, hi, &leaves, &ok_vals, has_missing, raw_idx)
        } else {
            self.emit_encoded_column(lo, hi, &leaves, &ok_vals, has_missing, raw_idx)
        };
        if out.is_none() {
            self.frame.restore(mark);
        }
        out
    }

    fn prepare_idx(&mut self, raw_idx: Expr, lo: i64, hi: i64, allow_direct_hi_oob: bool) -> Option<IdxPlan> {
        if let Some(Shape::Int { lo: elo, hi: ehi }) = self.shape_of(raw_idx.ty).cloned() {
            if elo == lo && (ehi <= hi || allow_direct_hi_oob) {
                return Some(IdxPlan::Direct { idx_enc: raw_idx, always_in_range: ehi <= hi });
            }
        }
        let i = self.as_int(raw_idx).ok()?;
        let statically_in_range = self.int_range(&i).is_some_and(|(rlo, rhi)| rlo >= lo && rhi <= hi);
        let idx_sid = self.sid(&Shape::Int { lo, hi });
        if statically_in_range {
            let idx_enc = Expr::new(Ty::Enc(idx_sid), ExprKind::Convert(i));
            return Some(IdxPlan::Direct { idx_enc, always_in_range: true });
        }
        let (i, bind) = self.share(i);
        let in_range = and(vec![
            Expr::new(Ty::Bool, ExprKind::IntCmp(CmpOp::Ge, i.clone(), int_lit(lo))),
            Expr::new(Ty::Bool, ExprKind::IntCmp(CmpOp::Le, i.clone(), int_lit(hi))),
        ]);
        let idx_enc = Expr::new(Ty::Enc(idx_sid), ExprKind::Convert(i));
        Some(IdxPlan::Guarded { bind, in_range, idx_enc })
    }

    fn emit_bool_column(&mut self, lo: i64, hi: i64, leaves: &[Option<Value>], has_missing: bool, raw_idx: Expr) -> Option<Expr> {
        let plan = self.prepare_idx(raw_idx, lo, hi, true)?;
        let table: Vec<i32> = leaves
            .iter()
            .map(|leaf| match leaf {
                Some(Value::Bool(false)) => 0,
                Some(Value::Bool(true)) => 1,
                None => -1,
                _ => unreachable!("verified all Bool"),
            })
            .collect();
        let make_body = |this: &mut Self, idx_enc: Expr, check_sentinel: bool| {
            let lookup = Expr::new(Ty::Int, ExprKind::Lookup { x: idx_enc, table: table.into() });
            if !check_sentinel {
                return eq(lookup, int_lit(1));
            }
            let (r, rb) = this.share(lookup);
            let valid = Expr::new(Ty::Bool, ExprKind::IntCmp(CmpOp::Ge, r.clone(), int_lit(0)));
            let fail = Expr::new(Ty::Bool, ExprKind::Fail("constant-table projection failed".into()));
            let_in(rb, Expr::new(Ty::Bool, ExprKind::If(valid, eq(r, int_lit(1)), fail)))
        };
        Some(match plan {
            IdxPlan::Direct { idx_enc, always_in_range } => make_body(self, idx_enc, has_missing || !always_in_range),
            IdxPlan::Guarded { bind, in_range, idx_enc } => {
                let inner = make_body(self, idx_enc, has_missing);
                let fail = Expr::new(Ty::Bool, ExprKind::Fail("Attempted to apply function to an argument not in its domain.".into()));
                let_in(bind, Expr::new(Ty::Bool, ExprKind::If(in_range, inner, fail)))
            }
        })
    }

    fn emit_int_column(
        &mut self,
        lo: i64,
        hi: i64,
        leaves: &[Option<Value>],
        ok_vals: &[Value],
        has_missing: bool,
        raw_idx: Expr,
    ) -> Option<Expr> {
        let all_i32 = ok_vals.iter().all(|v| matches!(v, Value::Int(n) if i32::try_from(*n).is_ok()));
        let sentinel = if !has_missing {
            None
        } else if all_i32 && !ok_vals.contains(&Value::Int(i32::MIN as i64)) {
            Some(i32::MIN)
        } else if all_i32 && !ok_vals.contains(&Value::Int(i32::MAX as i64)) {
            Some(i32::MAX)
        } else {
            // Fall back to `Recode` over `Shape::Int` + unbox when i32 sentinel
            // collides or a constant exceeds i32.
            let enc = self.emit_encoded_column(lo, hi, leaves, ok_vals, has_missing, raw_idx)?;
            return Some(Expr::new(Ty::Int, ExprKind::Convert(enc)));
        };
        if !all_i32 {
            let enc = self.emit_encoded_column(lo, hi, leaves, ok_vals, has_missing, raw_idx)?;
            return Some(Expr::new(Ty::Int, ExprKind::Convert(enc)));
        }
        // Never allow `allow_direct_hi_oob`: `Lookup` returns -1 on OOB, which
        // can collide with a valid `-1` integer entry.
        let plan = self.prepare_idx(raw_idx, lo, hi, false)?;
        let table: Vec<i32> = leaves
            .iter()
            .map(|leaf| match leaf {
                Some(Value::Int(n)) => *n as i32,
                None => sentinel.expect("missing entry has sentinel"),
                _ => unreachable!("verified all Int"),
            })
            .collect();
        let make_body = |this: &mut Self, idx_enc: Expr| {
            let lookup = Expr::new(Ty::Int, ExprKind::Lookup { x: idx_enc, table: table.into() });
            match sentinel {
                None => lookup,
                Some(sent) => {
                    let (r, rb) = this.share(lookup);
                    let is_err = eq(r.clone(), int_lit(sent as i64));
                    let fail = Expr::new(Ty::Int, ExprKind::Fail("constant-table projection failed".into()));
                    let_in(rb, Expr::new(Ty::Int, ExprKind::If(is_err, fail, r)))
                }
            }
        };
        Some(match plan {
            IdxPlan::Direct { idx_enc, .. } => make_body(self, idx_enc),
            IdxPlan::Guarded { bind, in_range, idx_enc } => {
                let inner = make_body(self, idx_enc);
                let fail = Expr::new(Ty::Int, ExprKind::Fail("Attempted to apply function to an argument not in its domain.".into()));
                let_in(bind, Expr::new(Ty::Int, ExprKind::If(in_range, inner, fail)))
            }
        })
    }

    fn emit_encoded_column(
        &mut self,
        lo: i64,
        hi: i64,
        leaves: &[Option<Value>],
        ok_vals: &[Value],
        has_missing: bool,
        raw_idx: Expr,
    ) -> Option<Expr> {
        let shape = self.fit_shape(ok_vals)?;
        if matches!(shape, Shape::Dyn | Shape::Never | Shape::Ref(_)) || select::has_dyn_or_ref(&shape) {
            return None;
        }
        let w = tlx_layout::layout::words(&shape);
        if w > MAX_COMPACT_WORDS {
            return None;
        }
        if let Shape::Union(arms) = &shape {
            for arm in arms.iter() {
                self.sid(arm);
            }
        }
        let sid = self.sid(&shape);
        if w == 0 {
            return self.emit_zero_word_column(lo, hi, leaves, has_missing, raw_idx, sid);
        }
        let mut table = Vec::with_capacity(leaves.len() * w);
        let mut slot = vec![0u64; w];
        for leaf in leaves {
            match leaf {
                Some(v) => {
                    let norm = consts::with_const_fuel(|| v.normalize()).ok()?;
                    slot.fill(0);
                    tlx_layout::layout::encode(&shape, &norm, &mut slot).ok()?;
                    // `Recode` reserves `u64::MAX` in word 0 as its error sentinel.
                    if slot[0] == u64::MAX {
                        return None;
                    }
                    table.extend_from_slice(&slot);
                }
                None => {
                    table.push(u64::MAX);
                    table.extend(std::iter::repeat_n(0u64, w - 1));
                }
            }
        }
        let plan = self.prepare_idx(raw_idx, lo, hi, true)?;
        let make_recode = |idx_enc: Expr| {
            Expr::new(Ty::Enc(sid), ExprKind::Recode { x: idx_enc, arm_base: Arc::from([]), table: table.into(), words: w as u32 })
        };
        Some(match plan {
            IdxPlan::Direct { idx_enc, .. } => make_recode(idx_enc),
            IdxPlan::Guarded { bind, in_range, idx_enc } => {
                let inner = make_recode(idx_enc);
                let fail = Expr::new(Ty::Enc(sid), ExprKind::Fail("Attempted to apply function to an argument not in its domain.".into()));
                let_in(bind, Expr::new(Ty::Enc(sid), ExprKind::If(in_range, inner, fail)))
            }
        })
    }

    fn emit_zero_word_column(
        &mut self,
        lo: i64,
        hi: i64,
        leaves: &[Option<Value>],
        has_missing: bool,
        raw_idx: Expr,
        sid: ShapeId,
    ) -> Option<Expr> {
        let plan = self.prepare_idx(raw_idx, lo, hi, true)?;
        let unit = Expr::new(Ty::Enc(sid), ExprKind::ConstWords(Arc::from([])));
        let fail = || Expr::new(Ty::Enc(sid), ExprKind::Fail("constant-table projection failed".into()));
        let mut make_valid = |idx_enc: Expr, check_table: bool| {
            if !check_table {
                return self.after_eval(idx_enc, unit.clone());
            }
            let table: Vec<i32> = leaves.iter().map(|l| i32::from(l.is_some())).collect();
            let lookup = Expr::new(Ty::Int, ExprKind::Lookup { x: idx_enc, table: table.into() });
            Expr::new(Ty::Enc(sid), ExprKind::If(eq(lookup, int_lit(1)), unit.clone(), fail()))
        };
        Some(match plan {
            IdxPlan::Direct { idx_enc, always_in_range } => make_valid(idx_enc, has_missing || !always_in_range),
            IdxPlan::Guarded { bind, in_range, idx_enc } => {
                let inner = make_valid(idx_enc, has_missing);
                let_in(bind, Expr::new(Ty::Enc(sid), ExprKind::If(in_range, inner, fail())))
            }
        })
    }
}

fn is_int_indexed_table(v: &Value) -> bool {
    match v {
        Value::Tuple(es) => !es.is_empty() && es.len() <= MAX_CONST_TABLE_LEN,
        Value::Fcn(ps, _) => {
            if ps.is_empty() || ps.len() > MAX_CONST_TABLE_LEN {
                return false;
            }
            let (mut lo, mut hi) = (i64::MAX, i64::MIN);
            for (k, _) in ps.iter() {
                let Value::Int(i) = k else { return false };
                lo = lo.min(*i);
                hi = hi.max(*i);
            }
            hi.checked_sub(lo).and_then(|d| d.checked_add(1)).is_some_and(|s| (1..=MAX_CONST_TABLE_LEN as i64).contains(&s))
        }
        _ => false,
    }
}

fn extract_int_table_entries(v: &Value) -> Option<(i64, Vec<Option<Value>>)> {
    match v {
        Value::Tuple(es) if !es.is_empty() && es.len() <= MAX_CONST_TABLE_LEN => Some((1, es.iter().cloned().map(Some).collect())),
        Value::Fcn(ps, _) if !ps.is_empty() && ps.len() <= MAX_CONST_TABLE_LEN => {
            let (mut lo, mut hi) = (i64::MAX, i64::MIN);
            for (k, _) in ps.iter() {
                let Value::Int(i) = k else { return None };
                lo = lo.min(*i);
                hi = hi.max(*i);
            }
            let span = usize::try_from(hi.checked_sub(lo)?.checked_add(1)?).ok()?;
            if span == 0 || span > MAX_CONST_TABLE_LEN {
                return None;
            }
            let mut entries = vec![None; span];
            for (k, val) in ps.iter() {
                let Value::Int(i) = k else { return None };
                let off = usize::try_from(i.checked_sub(lo)?).ok()?;
                entries[off] = Some(val.clone());
            }
            Some((lo, entries))
        }
        _ => None,
    }
}

fn eval_proj_steps(entry: &Value, steps: &[ProjStep]) -> Option<Value> {
    consts::with_const_fuel(|| {
        let mut cur = entry.clone();
        for step in steps {
            cur = match step {
                ProjStep::Field(sym) => tlx_value::ops::field(&cur, *sym).ok()?,
                ProjStep::Subscript(k) => tlx_value::ops::apply(&cur, k).ok()?,
                ProjStep::Len => Value::Int(tlx_value::ops::len(&cur).ok()?),
                ProjStep::InDomain(k) => {
                    let dom = tlx_value::ops::domain(&cur).ok()?;
                    Value::Bool(tlx_value::ops::member(k, &dom).ok()?)
                }
            };
        }
        Some(cur)
    })
}

fn is_zero_arity_ref(ip: &Interp, e: &hir::Expr, targets: &[hir::DefId]) -> bool {
    matches!(&*e.kind, H::Apply { op: OpRef::Def(d), args } if args.is_empty() && targets.contains(&ip.redirect_def(*d)))
}

fn is_projection_chain_of(ip: &Interp, e: &hir::Expr, targets: &[hir::DefId]) -> bool {
    match &*e.kind {
        _ if is_zero_arity_ref(ip, e, targets) => true,
        H::Field { record, .. } => is_projection_chain_of(ip, record, targets),
        H::FnApp { func, args } if args.len() == 1 => is_projection_chain_of(ip, func, targets),
        H::Builtin { op: B::Prime, args } if args.len() == 1 => is_projection_chain_of(ip, &args[0], targets),
        _ => false,
    }
}

fn expr_mentions_any_def(ip: &Interp, e: &hir::Expr, targets: &[hir::DefId]) -> bool {
    let here = matches!(&*e.kind, H::Apply { op: OpRef::Def(d), .. } | H::OpArg(OpRef::Def(d)) if targets.contains(&ip.redirect_def(*d)));
    let mut found = here;
    if !found {
        tlx_sema::visit::children(e, &mut |c| found |= expr_mentions_any_def(ip, c, targets));
    }
    found
}

fn uses_only_projected(ip: &Interp, e: &hir::Expr, target: hir::DefId) -> bool {
    match &*e.kind {
        H::Apply { op: OpRef::Def(d), .. } | H::OpArg(OpRef::Def(d)) if ip.redirect_def(*d) == target => false,
        H::Field { record, .. } if is_zero_arity_ref(ip, record, &[target]) => true,
        H::FnApp { func, args } if args.len() == 1 && is_zero_arity_ref(ip, func, &[target]) => uses_only_projected(ip, &args[0], target),
        H::Builtin { op: B::Len | B::Domain | B::Prime, args } if args.len() == 1 && is_zero_arity_ref(ip, &args[0], &[target]) => true,
        H::Let { defs, body } => {
            uses_only_projected(ip, body, target)
                && defs.iter().all(|d| match &ip.prog.defs[d.idx()].kind {
                    DefKind::Op(b) => uses_only_projected(ip, b, target),
                    DefKind::Fn { bounds, body: fb } => {
                        bounds.iter().all(|b| uses_only_projected(ip, &b.set, target)) && uses_only_projected(ip, fb, target)
                    }
                    DefKind::Pending => false,
                })
        }
        _ => {
            let mut ok = true;
            tlx_sema::visit::children(e, &mut |c| ok = ok && uses_only_projected(ip, c, target));
            ok
        }
    }
}
