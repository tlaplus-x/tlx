//! Mixed mode: host region calls (docs/mixed-mode.md §2, §4).
//!
//! `CGen` consumes an immutable [`NativePlan`](crate::native_plan::NativePlan)
//! through its [`RegionCursor`](crate::native_plan::RegionCursor): whenever an
//! expression (or `encoded` representation conversion) matches a planned
//! region site, `CGen` emits a `host->eval` call for that planned region id
//! instead of discovering or mutating regions during emission (`ARCH-08`).

use std::fmt::Write;

use super::{no, temp, CGen, R};
use crate::enc::mixed::RegionCtx;
use crate::ir::*;
use crate::native_plan::site;

/// What `CGen` rolls back when a speculative in-place plan or predicate prefix
/// conjunct does not translate natively.
pub(super) struct Snapshot {
    bufs: usize,
    nbuf: usize,
    stack_bytes: usize,
    statics: usize,
    nstatic: usize,
    nstatic_u64: usize,
    nstatic_arr: usize,
    regions_mark: usize,
    handles: usize,
}

impl CGen<'_> {
    /// C code of `e`: native code, or (mixed mode) a call of the planned host
    /// region at `site(e, false)`.
    pub(super) fn expr(&mut self, e: &Expr) -> R<String> {
        if self.mixing {
            let call_site = site(e, false);
            if self.has_region(call_site) {
                return self.region_call(call_site, e.ty);
            }
            if e.has_boxed_operand() {
                return no("boxed operand");
            }
        }
        self.expr_native(e)
    }

    pub(super) fn snapshot(&self) -> Snapshot {
        Snapshot {
            bufs: self.bufs.len(),
            nbuf: self.nbuf,
            stack_bytes: self.stack.bytes(),
            statics: self.statics.len(),
            nstatic: self.nstatic,
            nstatic_u64: self.static_u64_keys.len(),
            nstatic_arr: self.static_arr_keys.len(),
            regions_mark: self.regions.as_ref().map_or(0, |r| r.checkpoint()),
            handles: self.handles,
        }
    }

    pub(super) fn rollback(&mut self, s: Snapshot) {
        self.bufs.truncate(s.bufs);
        self.nbuf = s.nbuf;
        self.stack.restore(s.stack_bytes);
        self.statics.truncate(s.statics);
        self.nstatic = s.nstatic;
        for key in self.static_u64_keys.drain(s.nstatic_u64..) {
            self.static_u64_dedup.remove(&key);
        }
        for key in self.static_arr_keys.drain(s.nstatic_arr..) {
            self.static_arr_dedup.remove(&key);
        }
        if let Some(r) = &mut self.regions {
            r.rollback(s.regions_mark);
        }
        self.handles = s.handles;
    }

    /// Whether a planned region is still pending at `call_site`.
    pub(super) fn has_region(&self, call_site: usize) -> bool {
        self.regions.as_ref().is_some_and(|r| r.has(call_site))
    }

    /// Region calls emitted so far.
    pub(super) fn region_calls(&self) -> usize {
        self.regions.as_ref().map_or(0, |r| r.calls())
    }

    /// Whether code generated since `handles` (a value of `self.handles`)
    /// makes handles: a loop around it releases them after each iteration.
    pub(super) fn made_handles(&self, handles: usize) -> bool {
        self.handles > handles
    }

    /// Start of an expression-level loop over `set`: C only loops over
    /// typed sources (a loop over a boxed set is a region as a whole).
    /// Returns `self.handles` (see `foreach`).
    pub(super) fn loop_start(&self, set: &Expr) -> R<usize> {
        if !set.is_typed_source() {
            return no("iteration over a boxed set");
        }
        Ok(self.handles)
    }

    /// `code` (of a boolean or integer) releasing the handles it makes, if
    /// it made any since `handles`.
    pub(super) fn scoped_scalar(&mut self, code: &str, handles: usize) -> String {
        if !self.made_handles(handles) {
            return code.to_string();
        }
        let k = self.fresh();
        format!("({{ uint64_t mk{k} = h->mark(cx); int64_t v{k} = {code}; h->release(cx, mk{k}); v{k}; }})")
    }

    /// `body` (code of a loop iteration) releasing the handles it makes,
    /// if `release`. (Leaving the loop early skips the release: the
    /// handles then live until the function returns.)
    pub(super) fn released(&mut self, body: &str, release: bool, pad: &str) -> String {
        if !release {
            return body.to_string();
        }
        let k = self.fresh();
        format!("{pad}{{ uint64_t mk{k} = h->mark(cx);\n{body}{pad}h->release(cx, mk{k}); }}\n")
    }

    /// Emit a call of the planned region at `call_site` (used by `encoded`).
    pub(super) fn region_at(&mut self, e: &Expr, call_site: usize) -> R<String> {
        if !self.has_region(call_site) {
            return no("unplanned host region");
        }
        self.region_call(call_site, e.ty)
    }

    /// Take the next planned region at `call_site` and emit its `h->eval` call.
    fn region_call(&mut self, call_site: usize, result: Ty) -> R<String> {
        let rid = self.regions.as_mut().expect("regions in mixed mode only").take(call_site);
        let inputs = {
            let table = self.regions.as_ref().expect("regions in mixed mode only").table;
            let r = &table.regions[rid as usize];
            let ctx = if self.in_enabled { RegionCtx::Action } else { self.rctx };
            crate::verify::enforce(crate::verify::region_call(r, &self.temps, result, ctx)).map_err(super::Unsupported)?;
            r.inputs.clone()
        };
        let mut args = Vec::with_capacity(inputs.len());
        for t in &inputs {
            let field = match self.temps[*t as usize] {
                Ty::Bool | Ty::Int => "i",
                Ty::Enc(_) => "w",
                Ty::Val => "h",
            };
            args.push(format!("{{.{field} = {}}}", temp(*t)));
        }
        let mut a = String::new();
        if args.is_empty() {
            a.push_str("const tlx_arg *a_ = 0;");
        } else {
            self.charge_stack_words(args.len())?;
            write!(a, "tlx_arg a_[{}] = {{{}}};", args.len(), args.join(", ")).unwrap();
        }
        let call = |out: &str| format!("if (h->eval(cx, {rid}, s0, s1, a_, {out})) return TLX_ERR;");
        Ok(match result {
            Ty::Bool | Ty::Int => format!("({{ {a} int64_t r_; {} r_; }})", call("(uint64_t *)&r_")),
            Ty::Enc(sid) => {
                let b = self.buf(self.words(sid))?;
                format!("({{ {a} {} (const uint64_t *){b}; }})", call(&b))
            }
            Ty::Val => {
                self.handles += 1;
                format!("({{ {a} uint64_t r_; {} r_; }})", call("&r_"))
            }
        })
    }
}
