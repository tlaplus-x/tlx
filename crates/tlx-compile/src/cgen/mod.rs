//! C code generation from typed IR (design.md §6.7).
//!
//! `CGen` consumes an immutable pre-emission [`NativePlan`] (`ARCH-08`):
//! functions planned as native are emitted into C, while non-native functions
//! return `TLX_UNSUPPORTED`, and the host runs them through the IR executor /
//! interpreter. Any runtime problem in generated code (overflow, argument
//! outside a function's domain, value not fitting a layout) returns
//! `TLX_ERR`: the host then discards that call's buffered successors and
//! re-runs the (state, action) pair in the interpreter, which reproduces
//! TLC's exact behaviour.
//!
//! Mixed mode (docs/mixed-mode.md §4): planned host regions are consumed in
//! exact plan order through [`RegionCursor`] and invoked via `host->eval`.
//! A region failing is a runtime error like any other (`TLX_ERR`).
//!
//! Representation: Bool/Int are `int64_t`; encoded values are
//! `const uint64_t *` pointing into the states, static constants, or
//! function-scope buffers; boxed values (mixed mode) are `uint64_t` handles,
//! valid until the generated function returns (loops whose bodies make
//! handles release them after each iteration). Expressions use GCC/clang
//! statement expressions.
//!
//! Statements are generated in `stmt`, expressions in `expr`, region calls
//! in `region`.

mod expr;
mod region;
mod stmt;

use std::cell::Cell;
use std::collections::HashMap;
use std::fmt::Write;
use std::sync::Arc;

use tlx_layout::Shape;

use crate::enc::mixed::RegionCtx;
use crate::ir::*;
use crate::native_plan::{NativePlan, PredMode, PredPrefix, PrefixCutoff, RegionCursor, StackBudget};
use crate::types::Typing;

/// Return code of a generated function that is not implemented natively.
pub const UNSUPPORTED: i32 = tlx_native::native::UNSUPPORTED;

/// Helpers shared by generated code (TLC's 32-bit integer semantics,
/// bitsets, sorted-array sets).
const RUNTIME: &str = include_str!("runtime.h");

thread_local! {
    static LIBRARY_CALLS: Cell<u64> = const { Cell::new(0) };
}

/// Number of `CGen::library` invocations on the calling thread (diagnostic/test
/// seam proving `TLX_JIT=1` skips C emission).
pub fn thread_library_calls() -> u64 {
    LIBRARY_CALLS.with(Cell::get)
}

/// Why an IR construct has no C translation.
pub struct Unsupported(pub String);

type R<T> = Result<T, Unsupported>;

fn no<T>(msg: impl Into<String>) -> R<T> {
    Err(Unsupported(msg.into()))
}

/// Where `Stmt::Emit` transfers control when redirected away from `h->emit`.
pub(super) enum EmitTarget {
    /// Inside `ENABLED`: set flag to 1 and jump to label.
    Flag { flag: String, label: String },
    /// Inside `Stmt::Then::first`: set flag to `path_index + 1` (matched by
    /// the current static `assigned` mask) and jump to label.
    Then { flag: String, label: String, masks: Vec<Vec<bool>> },
}

/// Generates one C translation unit from an immutable [`NativePlan`].
pub struct CGen<'a> {
    ty: &'a Typing,
    verified: &'a crate::verify::Program<'a>,
    /// File-scope constant arrays.
    statics: String,
    nstatic: usize,
    /// Deduplication tables for file-scope static arrays (rollback-safe via `*_keys`).
    static_u64_dedup: HashMap<Vec<u64>, String>,
    static_u64_keys: Vec<Vec<u64>>,
    static_arr_dedup: HashMap<(&'static str, Vec<String>, &'static str), String>,
    static_arr_keys: Vec<(&'static str, Vec<String>, &'static str)>,
    // Per-function state.
    /// Declarations of the function-scope buffers.
    bufs: String,
    nbuf: usize,
    /// Checked stack-frame byte accounting shared with `native_plan`.
    stack: StackBudget,
    /// Counter for fresh local names.
    ntmp: usize,
    temps: Vec<Ty>,
    /// Inside `ENABLED`: regions see the local scratch next state.
    in_enabled: bool,
    /// Inside a `Stmt::Repeat` path-counting body (no successor emissions).
    in_count: bool,
    /// Redirect `Stmt::Emit` inside `ENABLED` or `Stmt::Then::first`.
    emit_target: Option<EmitTarget>,
    /// Which compiled functions (`Typing::funcs`) are native (from `NativePlan`).
    fn_native: Vec<bool>,
    /// Generating the body of a compiled function.
    in_fn: bool,
    /// Planned host regions not emitted yet, consumed immutably in plan order.
    pub(super) regions: Option<RegionCursor<'a>>,
    /// The current function emits with mixed-mode enabled (per `NativePlan`).
    mixing: bool,
    /// Current function's region context (for `verify::region_call` & `ENABLED`).
    rctx: RegionCtx,
    /// Next-state variables statically assigned at the current point (of
    /// the `ENABLED`'s next state inside one).
    assigned: Vec<bool>,
    /// Region calls making handles, emitted so far.
    handles: usize,
    /// The value store operations the code may call (`host->ref_op`).
    refops: Option<Arc<crate::exec::refops::RefOpTable>>,
    /// Current action index when generating `act_i` (`None` in `init_fn`).
    action_id: Option<u32>,
}

/// C name of an IR temporary.
fn temp(t: Temp) -> String {
    format!("t{t}")
}

impl<'a> CGen<'a> {
    pub fn new(verified: &'a crate::verify::Program<'a>) -> CGen<'a> {
        CGen {
            ty: verified.typing(),
            verified,
            statics: String::new(),
            nstatic: 0,
            static_u64_dedup: HashMap::new(),
            static_u64_keys: Vec::new(),
            static_arr_dedup: HashMap::new(),
            static_arr_keys: Vec::new(),
            bufs: String::new(),
            nbuf: 0,
            stack: StackBudget::new(crate::MAX_NATIVE_STACK_BYTES),
            ntmp: 0,
            temps: Vec::new(),
            in_enabled: false,
            in_count: false,
            emit_target: None,
            fn_native: Vec::new(),
            in_fn: false,
            regions: None,
            mixing: false,
            rctx: RegionCtx::Action,
            assigned: Vec::new(),
            handles: 0,
            refops: None,
            action_id: None,
        }
    }

    /// Generate calls of the value store operations of `table` (the
    /// table of the program, `RefOpTable::of`).
    pub fn with_refops(mut self, table: Option<Arc<crate::exec::refops::RefOpTable>>) -> CGen<'a> {
        self.refops = table;
        self
    }

    /// Generate the whole C translation unit following the immutable `plan`:
    /// one function per action, invariant and action property (or a stub),
    /// plus the ABI entry points. Fails if C emission disagrees with `plan`
    /// or misses/reorders any planned host region call.
    pub fn library(&mut self, plan: &'a NativePlan, action_names: &[String], inv_names: &[String]) -> Result<String, String> {
        LIBRARY_CALLS.with(|c| c.set(c.get() + 1));
        plan.verify_for(self.verified)?;
        self.regions = plan.cursor();
        let mut funcs = self.functions(&plan.fn_native)?;

        self.emit_init(plan, &mut funcs)?;
        self.emit_actions(plan, &mut funcs)?;
        self.emit_invariants(plan, inv_names.len(), &mut funcs)?;
        self.emit_action_properties(plan, &mut funcs)?;

        if let Some(cursor) = &self.regions {
            cursor.finish_exact_order("C")?;
        }
        Ok(self.assemble_tu(plan, &funcs, action_names, inv_names))
    }

    fn emit_init(&mut self, plan: &NativePlan, funcs: &mut String) -> Result<(), String> {
        let words = self.ty.layout.words;
        let s1 = format!("  uint64_t s1[{}];\n", words.max(1));
        let prologue = format!("{s1}  memset(s1, 0, sizeof s1);\n  const uint64_t *s0 = 0; (void)s0;\n");
        let sig = "static int init_fn(const tlx_host *h, tlx_ctx *cx)";
        if !plan.native.init {
            writeln!(funcs, "{sig} {{ return {UNSUPPORTED}; }}\n").unwrap();
            return Ok(());
        }
        let f = self.verified.init().ok_or_else(|| "CGen plan marked missing Init as native".to_string())?;
        let r0 = self.region_calls();
        self.action_id = None;
        let body = self
            .action(f, RegionCtx::Init, plan.init_mixing)
            .map_err(|Unsupported(why)| format!("CGen disagreed with NativePlan on Init: {why}"))?;
        let mixed = self.region_calls() > r0;
        if mixed != plan.native.mixed_init {
            return Err(format!("CGen Init mixed-mode mismatch: emitted {mixed}, planned {}", plan.native.mixed_init));
        }
        writeln!(funcs, "{sig} {{\n{prologue}{body}  return TLX_OK;\n}}\n").unwrap();
        Ok(())
    }

    fn emit_actions(&mut self, plan: &NativePlan, funcs: &mut String) -> Result<(), String> {
        let actions = self.verified.actions();
        let words = self.ty.layout.words;
        let mut s1_act = format!("  uint64_t s1[{}];\n", words.max(1));
        for &(w, _) in self.ty.layout.bit_words() {
            writeln!(s1_act, "  s1[{w}] = 0;").unwrap();
        }
        let mut act_bodies: Vec<(Option<String>, usize)> = Vec::with_capacity(actions.len());
        let mut act_total_bytes = 0usize;
        for (i, a) in actions.iter().enumerate() {
            if !plan.native.actions[i] {
                act_bodies.push((None, 0));
                continue;
            }
            let f = a.as_ref().ok_or_else(|| format!("CGen plan marked missing action {i} as native"))?;
            let r0 = self.region_calls();
            self.action_id = Some(i as u32);
            let body = self
                .action(f, RegionCtx::Action, plan.action_mixing[i])
                .map_err(|Unsupported(why)| format!("CGen disagreed with NativePlan on action {}: {why}", f.name))?;
            let mixed = self.region_calls() > r0;
            if mixed != plan.native.mixed_actions[i] {
                return Err(format!(
                    "CGen action {} mixed-mode mismatch: emitted {mixed}, planned {}",
                    f.name, plan.native.mixed_actions[i]
                ));
            }
            act_total_bytes += body.len();
            act_bodies.push((Some(body), self.stack.bytes()));
        }
        self.action_id = None;
        let inline_acts = actions.len() <= INLINE_MAX_FNS && act_total_bytes <= INLINE_MAX_TOTAL_BYTES;
        let mut inlined_act_stack = 0usize;
        let act_prologue = format!("{s1_act}  int emitted_ = 0;\n");
        for (i, (body, stack_bytes)) in act_bodies.into_iter().enumerate() {
            let qual = match &body {
                Some(b)
                    if inline_acts
                        && b.len() <= INLINE_MAX_ONE_BYTES
                        && inlined_act_stack.saturating_add(stack_bytes) <= crate::MAX_INLINE_STACK_BYTES =>
                {
                    inlined_act_stack += stack_bytes;
                    "static inline"
                }
                Some(_) if stack_bytes > 256 => "static __attribute__((noinline))",
                _ => "static",
            };
            let sig = format!("{qual} int act_{i}(const tlx_host *h, tlx_ctx *cx, const uint64_t *s0)");
            match body {
                Some(b) => writeln!(funcs, "{sig} {{\n{act_prologue}{b}  return emitted_ ? TLX_OK_EMITTED : TLX_OK;\n}}\n").unwrap(),
                None => writeln!(funcs, "{sig} {{ return {UNSUPPORTED}; }}\n").unwrap(),
            }
        }
        Ok(())
    }

    fn emit_invariants(&mut self, plan: &NativePlan, inv_names_len: usize, funcs: &mut String) -> Result<(), String> {
        let invariants = self.verified.predicates();
        let n_user_invs = inv_names_len.min(invariants.len());
        let mut inv_bodies: Vec<(Option<String>, usize)> = Vec::with_capacity(invariants.len());
        let mut user_inv_total_bytes = 0usize;
        for (i, p) in invariants.iter().enumerate() {
            let mode = plan.inv_modes[i];
            if mode == PredMode::Unsupported {
                inv_bodies.push((None, 0));
                continue;
            }
            let r0 = self.region_calls();
            let body = self
                .pred(p, RegionCtx::StatePred, mode)
                .map_err(|Unsupported(why)| format!("CGen disagreed with NativePlan on invariant {}: {why}", p.name))?;
            let mixed = self.region_calls() > r0;
            if mixed != plan.native.mixed_invariants[i] {
                return Err(format!(
                    "CGen invariant {} mixed-mode mismatch: emitted {mixed}, planned {}",
                    p.name, plan.native.mixed_invariants[i]
                ));
            }
            if i < n_user_invs {
                user_inv_total_bytes += body.len();
            }
            inv_bodies.push((Some(body), self.stack.bytes()));
        }
        let inline_invs = n_user_invs <= INLINE_MAX_FNS && user_inv_total_bytes <= INLINE_MAX_TOTAL_BYTES;
        let mut inlined_inv_stack = 0usize;
        // No next state (compiled functions and regions take one).
        let prologue = "  const uint64_t *s1 = 0; (void)s1;\n";
        for (i, (body, stack_bytes)) in inv_bodies.into_iter().enumerate() {
            let qual = match &body {
                Some(b)
                    if i < n_user_invs
                        && inline_invs
                        && b.len() <= INLINE_MAX_ONE_BYTES
                        && inlined_inv_stack.saturating_add(stack_bytes) <= crate::MAX_INLINE_STACK_BYTES =>
                {
                    inlined_inv_stack += stack_bytes;
                    "static inline"
                }
                Some(_) if stack_bytes > 256 => "static __attribute__((noinline))",
                _ => "static",
            };
            let sig = format!("{qual} int inv_{i}(const tlx_host *h, tlx_ctx *cx, const uint64_t *s0)");
            match body {
                Some(b) => writeln!(funcs, "{sig} {{\n{prologue}{b}}}\n").unwrap(),
                None => writeln!(funcs, "{sig} {{ return {UNSUPPORTED}; }}\n").unwrap(),
            }
        }
        Ok(())
    }

    fn emit_action_properties(&mut self, plan: &NativePlan, funcs: &mut String) -> Result<(), String> {
        let aprops = self.verified.transitions();
        for (i, p) in aprops.iter().enumerate() {
            let sig = format!("static int aprop_{i}(const tlx_host *h, tlx_ctx *cx, const uint64_t *s0, const uint64_t *s1)");
            let mode = plan.aprop_modes[i];
            if mode == PredMode::Unsupported {
                writeln!(funcs, "{sig} {{ return {UNSUPPORTED}; }}\n").unwrap();
                continue;
            }
            let r0 = self.region_calls();
            let body = self
                .pred(p, RegionCtx::TransPred, mode)
                .map_err(|Unsupported(why)| format!("CGen disagreed with NativePlan on action property {}: {why}", p.name))?;
            let mixed = self.region_calls() > r0;
            if mixed != plan.native.mixed_action_properties[i] {
                return Err(format!(
                    "CGen action property {} mixed-mode mismatch: emitted {mixed}, planned {}",
                    p.name, plan.native.mixed_action_properties[i]
                ));
            }
            writeln!(funcs, "{sig} {{\n{body}}}\n").unwrap();
        }
        Ok(())
    }

    fn assemble_tu(&self, plan: &NativePlan, funcs: &str, action_names: &[String], inv_names: &[String]) -> String {
        let actions = self.verified.actions();
        let invariants = self.verified.predicates();
        let aprops = self.verified.transitions();
        let n_user_invs = inv_names.len().min(invariants.len());
        let words = self.ty.layout.words;
        let regions = &plan.regions;

        let mut src = String::new();
        if !regions.is_empty() {
            // What the regions are is part of what the library means: in
            // the source, it is part of the build cache key. (Their
            // description itself can be hundreds of MB: its hashes.)
            writeln!(src, "/* host regions: {}, digest {} */", regions.len(), regions.digest()).unwrap();
        }
        if let Some(t) = &self.refops {
            // (Likewise the value store operations the code calls by id.)
            writeln!(src, "/* value store operations:\n{}*/", t.text()).unwrap();
        }
        src.push_str("#include <stdint.h>\n#include <string.h>\n#include \"tlx_abi.h\"\n");
        writeln!(src, "#define TLX_UNSUPPORTED ({UNSUPPORTED})\n").unwrap();
        src.push_str(RUNTIME);
        src.push_str(&self.statics);
        src.push_str(funcs);
        let quote = |s: &String| format!("\"{}\"", s.replace('\\', "\\\\").replace('"', "\\\""));
        let names = |v: &[String]| {
            if v.is_empty() {
                "{0}".to_string()
            } else {
                format!("{{{}}}", v.iter().map(quote).collect::<Vec<_>>().join(", "))
            }
        };
        writeln!(src, "static const char *act_names[] = {};", names(action_names)).unwrap();
        writeln!(src, "static const char *inv_names[] = {};", names(inv_names)).unwrap();
        writeln!(src, "static const char *err_msgs[] = {{\"runtime error\"}};").unwrap();
        writeln!(
            src,
            "static const tlx_spec_info info = {{TLX_ABI_VERSION, {words}, {}, {}, act_names, inv_names, 1, err_msgs, {}, {}ULL, {}, {}ULL}};",
            action_names.len(),
            inv_names.len(),
            regions.len(),
            if regions.is_empty() { 0 } else { regions.hash() },
            self.refops.as_ref().map_or(0, |t| tlx_native::mixed::RefOps::len(&**t)),
            self.refops.as_ref().map_or(0, |t| tlx_native::mixed::RefOps::hash(&**t))
        )
        .unwrap();
        src.push_str("const tlx_spec_info *tlx_info(void) { return &info; }\n");
        src.push_str("int tlx_init(const tlx_host *h, tlx_ctx *cx) { return init_fn(h, cx); }\n");
        emit_next(&mut src, actions.len());
        emit_next_all(&mut src, actions.len());
        dispatch(
            &mut src,
            "int tlx_invariant(const tlx_host *h, tlx_ctx *cx, const uint64_t *s, uint32_t i)",
            "i",
            invariants.len(),
            |i| format!("inv_{i}(h, cx, s)"),
        );
        emit_inv_all(&mut src, n_user_invs);
        dispatch(
            &mut src,
            "int tlx_action_property(const tlx_host *h, tlx_ctx *cx, const uint64_t *s, const uint64_t *t, uint32_t i)",
            "i",
            aprops.len(),
            |i| format!("aprop_{i}(h, cx, s, t)"),
        );
        src
    }

    /// Emit prototypes and definitions for the compiled functions (`Typing::funcs`)
    /// marked native in `plan.fn_native`.
    fn functions(&mut self, planned_native: &[bool]) -> Result<String, String> {
        let n = self.ty.funcs.len();
        if planned_native.len() != n {
            return Err(format!("NativePlan compiled-function mask length {} != {n}", planned_native.len()));
        }
        self.fn_native = planned_native.to_vec();
        let mut defs = Vec::with_capacity(n);
        for i in 0..n {
            if !self.fn_native[i] {
                continue;
            }
            let d = self
                .function(i)
                .map_err(|Unsupported(why)| format!("CGen disagreed with NativePlan on function {}: {why}", self.ty.funcs[i].name))?;
            defs.push((i, d));
        }
        let mut out = String::new();
        for &(i, _) in &defs {
            writeln!(out, "{};", self.fn_signature(i).unwrap_or_default()).unwrap();
        }
        for (_, d) in defs {
            out.push_str(&d);
        }
        Ok(out)
    }

    /// C signature of compiled function `i`: the states, the call depth,
    /// the parameters and the result slot; returns TLX_OK or TLX_ERR.
    fn fn_signature(&self, i: usize) -> R<String> {
        let f = &self.ty.funcs[i];
        let mut parts = vec![
            "const uint64_t *s0".to_string(),
            "const uint64_t *s1".to_string(),
            "int depth".to_string(),
            "uint64_t *calls".to_string(),
        ];
        for p in &f.params {
            parts.push(format!("{} {}", self.c_ty(f.temps[*p as usize])?, temp(*p)));
        }
        parts.push(match f.ret {
            Ty::Bool | Ty::Int => "int64_t *out_".to_string(),
            Ty::Enc(_) => "uint64_t *out_".to_string(),
            Ty::Val => return no("boxed result"),
        });
        Ok(format!("static int fn_{i}({})", parts.join(", ")))
    }

    /// Definition of compiled function `i`.
    fn function(&mut self, i: usize) -> R<String> {
        let f = self.ty.funcs[i].clone();
        let sig = self.fn_signature(i)?;
        self.reset_with_limit(&f.temps, crate::MAX_NATIVE_FN_STACK_BYTES);
        self.in_fn = true;
        let body = self.expr(&f.body);
        self.in_fn = false;
        let body = body?;
        let set = match f.ret {
            Ty::Enc(sid) => format!("memcpy(out_, {body}, {} * 8)", self.words(sid)),
            _ => format!("*out_ = {body}"),
        };
        let budget = if f.budgeted {
            format!("  if (++*calls > {}) return TLX_ERR;\n", crate::exec::eval::MAX_BUDGETED_CALLS)
        } else {
            String::new()
        };
        Ok(format!(
            "{sig} {{
  if (depth > {}) return TLX_ERR;
{budget}{}  {set};
  return TLX_OK;
}}

",
            crate::exec::eval::MAX_CALL_DEPTH,
            self.bufs
        ))
    }

    fn reset(&mut self, temps: &[Ty]) {
        self.reset_with_limit(temps, crate::MAX_NATIVE_STACK_BYTES);
    }

    fn reset_with_limit(&mut self, temps: &[Ty], stack_limit: usize) {
        self.bufs.clear();
        self.nbuf = 0;
        self.stack.reset(stack_limit);
        self.ntmp = 0;
        self.temps = temps.to_vec();
        self.assigned = vec![false; self.ty.layout.vars.len()];
    }

    /// Charge `bytes` to the current function's stack-frame budget, failing
    /// cleanly with `Unsupported` if arithmetic overflows or the hard ceiling
    /// is exceeded.
    pub(super) fn charge_stack_bytes(&mut self, bytes: usize) -> R<()> {
        self.stack.charge_bytes(bytes).map_err(Unsupported)
    }

    /// Charge `words * 8` bytes to the current function's stack-frame budget.
    pub(super) fn charge_stack_words(&mut self, words: usize) -> R<()> {
        self.stack.charge_words(words).map_err(Unsupported)
    }

    /// Body of an action / Init function (emits into `s1`).
    fn action(&mut self, f: &ActionFn, ctx: RegionCtx, mixing: bool) -> R<String> {
        self.reset(&f.temps);
        self.rctx = ctx;
        self.mixing = mixing;
        let mut body = String::new();
        let r = self.charge_stack_words(self.ty.layout.words.max(1)).and_then(|()| self.stmt(&f.body, 1, &mut body));
        self.mixing = false;
        r?;
        Ok(format!("{}{}", self.bufs, body))
    }

    /// Body of a predicate function (returns 1 or 0) over states `ctx`.
    fn pred(&mut self, p: &PredFn, ctx: RegionCtx, mode: PredMode) -> R<String> {
        self.reset(&p.temps);
        self.rctx = ctx;
        match mode {
            PredMode::Mixed => {
                self.mixing = true;
                let r = self.bool_expr(&p.body);
                self.mixing = false;
                let c = r?;
                Ok(format!("{}  return ({c}) ? 1 : 0;\n", self.bufs))
            }
            PredMode::Whole => {
                self.mixing = false;
                let c = self.bool_expr(&p.body)?;
                Ok(format!("{}  return ({c}) ? 1 : 0;\n", self.bufs))
            }
            PredMode::Prefix(prefix) => {
                self.mixing = false;
                let code = self.pred_prefix_planned(&p.body, prefix)?;
                Ok(format!("{}{code}", self.bufs))
            }
            PredMode::Unsupported => no("predicate planned as unsupported"),
        }
    }

    /// Emit the exact planned native prefix (`let_depth` nested `Let` bindings
    /// followed by `PrefixCutoff::Whole` or `PrefixCutoff::Leading(n)`) without
    /// speculative re-probing, reporting an emission error if C cannot honor it.
    fn pred_prefix_planned(&mut self, e: &Expr, prefix: PredPrefix) -> R<String> {
        let mut out = String::new();
        if prefix.let_depth > 0 {
            let ExprKind::Let { temp: t, value, body } = &*e.kind else {
                return no("planned predicate prefix expected Let");
            };
            let ct = self.c_ty(value.ty)?;
            let v = self.expr(value)?;
            out.push_str(&format!("  {{ {ct} {} = {v};\n", temp(*t)));
            let inner = PredPrefix { let_depth: prefix.let_depth - 1, cutoff: prefix.cutoff };
            out.push_str(&self.pred_prefix_planned(body, inner)?);
            out.push_str("  }\n");
            return Ok(out);
        }
        match prefix.cutoff {
            PrefixCutoff::Whole => {
                let c = self.bool_expr(e)?;
                Ok(format!("  return ({c}) ? 1 : 0;\n"))
            }
            PrefixCutoff::Leading(decided) => {
                let (and, xs) = match &*e.kind {
                    ExprKind::And(xs) => (true, xs),
                    ExprKind::Or(xs) => (false, xs),
                    _ => return no("planned predicate prefix expected And/Or"),
                };
                if decided == 0 || decided > xs.len() {
                    return no("planned predicate prefix cutoff out of range");
                }
                for x in &xs[..decided] {
                    let c = self.bool_expr(x)?;
                    if and {
                        out.push_str(&format!("  if (!({c})) return 0;\n"));
                    } else {
                        out.push_str(&format!("  if ({c}) return 1;\n"));
                    }
                }
                out.push_str("  return TLX_UNSUPPORTED;\n");
                Ok(out)
            }
        }
    }

    fn words(&self, sid: ShapeId) -> usize {
        self.ty.words(sid) as usize
    }

    fn find_sid(&self, s: &Shape) -> R<ShapeId> {
        self.ty.lookup(s).ok_or(Unsupported("unregistered shape".into()))
    }

    /// A fresh number for local names.
    fn fresh(&mut self) -> usize {
        self.ntmp += 1;
        self.ntmp - 1
    }

    /// A fresh function-scope buffer of `n` words, checked against the
    /// function's stack-frame byte ceiling.
    fn buf(&mut self, n: usize) -> R<String> {
        let len = n.max(1);
        self.charge_stack_words(len)?;
        let name = format!("b{}", self.nbuf);
        self.nbuf += 1;
        writeln!(self.bufs, "  uint64_t {name}[{len}];").unwrap();
        Ok(name)
    }

    /// A fresh number for static array names.
    fn fresh_static(&mut self) -> usize {
        self.nstatic += 1;
        self.nstatic - 1
    }

    /// Define (or reuse an identical) static constant array (`empty` initializes an empty one).
    fn static_array(&mut self, prefix: &str, cty: &'static str, items: &[String], empty: &'static str) -> String {
        let key = (cty, items.to_vec(), empty);
        if let Some(existing) = self.static_arr_dedup.get(&key) {
            return existing.clone();
        }
        let name = format!("{prefix}{}", self.fresh_static());
        let init = if items.is_empty() { empty.to_string() } else { items.join(", ") };
        writeln!(self.statics, "static const {cty} {name}[{}] = {{{init}}};", items.len().max(1)).unwrap();
        self.static_arr_dedup.insert(key.clone(), name.clone());
        self.static_arr_keys.push(key);
        name
    }

    /// A static constant word array (deduplicated across the translation unit).
    fn static_words(&mut self, w: &[u64]) -> String {
        let key = w.to_vec();
        if let Some(existing) = self.static_u64_dedup.get(&key) {
            return existing.clone();
        }
        let name = format!("k{}", self.fresh_static());
        let init = if w.is_empty() { "0".to_string() } else { w.iter().map(|x| format!("{x}ULL")).collect::<Vec<_>>().join(", ") };
        writeln!(self.statics, "static const uint64_t {name}[{}] = {{{init}}};", w.len().max(1)).unwrap();
        self.static_u64_dedup.insert(key.clone(), name.clone());
        self.static_u64_keys.push(key);
        name
    }

    fn c_ty(&self, t: Ty) -> R<&'static str> {
        match t {
            Ty::Bool | Ty::Int => Ok("int64_t"),
            Ty::Enc(_) => Ok("const uint64_t *"),
            Ty::Val if self.mixing => Ok("uint64_t"),
            Ty::Val => no("boxed value"),
        }
    }
}

/// Compile-time inlining caps for `static inline` helpers in `tlx_next_all` and
/// `tlx_inv_all` so Clang CSEs shared loads/extractions without blowing up C
/// compile time on very large specs.
const INLINE_MAX_FNS: usize = 32;
const INLINE_MAX_ONE_BYTES: usize = 8 * 1024;
const INLINE_MAX_TOTAL_BYTES: usize = 48 * 1024;

/// `sig { switch (sel) { case i: return call(i); ... } }` over `n` cases.
fn dispatch(src: &mut String, sig: &str, sel: &str, n: usize, call: impl Fn(usize) -> String) {
    writeln!(src, "{sig} {{\n  switch ({sel}) {{").unwrap();
    for i in 0..n {
        writeln!(src, "  case {i}: return {};", call(i)).unwrap();
    }
    src.push_str("  default: return TLX_UNSUPPORTED;\n  }\n}\n");
}

/// Emit `tlx_next`, normalizing internal `TLX_OK_EMITTED` back to `TLX_OK`.
fn emit_next(src: &mut String, n: usize) {
    src.push_str("int tlx_next(const tlx_host *h, tlx_ctx *cx, const uint64_t *s, uint32_t a) {\n");
    if n == 0 {
        src.push_str("  (void)h; (void)cx; (void)s; (void)a;\n  return TLX_UNSUPPORTED;\n}\n");
        return;
    }
    src.push_str("  int r_;\n  switch (a) {\n");
    for i in 0..n {
        writeln!(src, "  case {i}: r_ = act_{i}(h, cx, s); break;").unwrap();
    }
    src.push_str("  default: return TLX_UNSUPPORTED;\n  }\n  return r_ == TLX_OK_EMITTED ? TLX_OK : r_;\n}\n");
}

/// Emit fused `tlx_next_all` calling `act_0 .. act_{n-1}` in declaration order.
fn emit_next_all(src: &mut String, n: usize) {
    src.push_str(
        "int tlx_next_all(const tlx_host *h, tlx_ctx *cx, const uint64_t *s, uint32_t prio_count, uint32_t *failed_action_out) {\n",
    );
    src.push_str("  (void)h; (void)cx; (void)s; (void)prio_count; (void)failed_action_out;\n");
    if n > 0 {
        src.push_str("  int r_;\n");
        for i in 0..n {
            writeln!(
                src,
                "  r_ = act_{i}(h, cx, s);\n  if (r_ < 0) {{ if (failed_action_out) *failed_action_out = {i}u; return r_; }}\n  if (r_ == TLX_STOP) return TLX_STOP;\n  if ({i}u < prio_count && r_ == TLX_OK_EMITTED) return TLX_OK;"
            )
            .unwrap();
        }
    }
    src.push_str("  return TLX_OK;\n}\n");
}

/// Emit fused `tlx_inv_all` with a straight-line fast path for `0..n_user_invs`
/// (enabling Clang CSE across inlined `inv_i` helpers) and a general fallback
/// loop for any `(start, count)` range.
fn emit_inv_all(src: &mut String, n_user_invs: usize) {
    src.push_str("int tlx_inv_all(const tlx_host *h, tlx_ctx *cx, const uint64_t *s, uint32_t start, uint32_t count, int *status_out) {\n");
    src.push_str("  if (count == 0) return -1;\n");
    if n_user_invs > 0 && n_user_invs <= INLINE_MAX_FNS {
        writeln!(src, "  if (start == 0 && count == {n_user_invs}u) {{\n    int r_;").unwrap();
        for i in 0..n_user_invs {
            writeln!(src, "    r_ = inv_{i}(h, cx, s);\n    if (r_ != 1) {{ if (status_out) *status_out = r_; return {i}; }}").unwrap();
        }
        src.push_str("    return -1;\n  }\n");
    }
    src.push_str(
        "  for (uint32_t k_ = 0; k_ < count; k_++) {\n    uint32_t i_;\n    int r_;\n    if (k_ > UINT32_MAX - start) {\n      i_ = UINT32_MAX;\n      r_ = TLX_UNSUPPORTED;\n    } else {\n      i_ = start + k_;\n      r_ = tlx_invariant(h, cx, s, i_);\n    }\n    if (r_ != 1) { if (status_out) *status_out = r_; return (int)i_; }\n  }\n  return -1;\n}\n",
    );
}
