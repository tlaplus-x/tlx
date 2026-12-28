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

#[cfg(test)]
mod cgen_i64_tests;

use std::cell::Cell;
use std::collections::HashMap;
use std::fmt::Write;
use std::sync::Arc;

use tlx_layout::Shape;

use crate::enc::mixed::RegionCtx;
use crate::ir::*;
use crate::native_plan::{NativePlan, PredMode, PredPrefix, RegionCursor, StackBudget};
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
    /// Generating an action template `act_i` (passes dynamic `act_id_` to
    /// `tlx_emit_state` and tracks `emitted_`), as opposed to `init_fn`.
    is_action: bool,
}

/// C name of an IR temporary.
fn temp(t: Temp) -> String {
    format!("t{t}")
}

/// Format a signed 64-bit integer as a C expression with signed 64-bit type.
///
/// In C99/C11 (§6.4.4.1), decimal literal `9223372036854775808LL` exceeds
/// `LLONG_MAX` and promotes to `unsigned long long` (`uint64_t`), giving
/// `-9223372036854775808LL` unsigned type. Emit `INT64_MIN` for `i64::MIN`,
/// `({v}LL)` for other negative values, and `{v}LL` for non-negative values.
#[derive(Clone, Copy, Debug)]
pub(super) struct CI64(pub(super) i64);

impl std::fmt::Display for CI64 {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self.0 {
            i64::MIN => f.write_str("INT64_MIN"),
            v if v < 0 => write!(f, "({v}LL)"),
            v => write!(f, "{v}LL"),
        }
    }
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
            is_action: false,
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
        self.assemble_tu(plan, &funcs, action_names, inv_names)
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
        self.is_action = false;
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
        let uses_dispatch = self.verified.uses_action_dispatch();
        let n_logical = self.verified.logical_action_count();
        let words = self.ty.layout.words;
        let mut s1_act = format!("  uint64_t s1[{}];\n", words.max(1));
        for &(w, _) in self.ty.layout.bit_words() {
            writeln!(s1_act, "  s1[{w}] = 0;").unwrap();
        }
        let mut act_bodies: Vec<(Option<String>, usize)> = Vec::with_capacity(actions.len());
        let mut act_total_bytes = 0usize;
        for (i, a) in actions.iter().enumerate() {
            if !plan.template_native[i] {
                act_bodies.push((None, 0));
                continue;
            }
            let f = a.as_ref().ok_or_else(|| format!("CGen plan marked missing action template {i} as native"))?;
            let r0 = self.region_calls();
            self.is_action = true;
            let body = self
                .action(f, RegionCtx::Action, plan.action_mixing[i])
                .map_err(|Unsupported(why)| format!("CGen disagreed with NativePlan on action {}: {why}", f.name))?;
            let mixed = self.region_calls() > r0;
            if mixed != plan.template_mixed[i] {
                return Err(format!("CGen action {} mixed-mode mismatch: emitted {mixed}, planned {}", f.name, plan.template_mixed[i]));
            }
            act_total_bytes += body.len();
            act_bodies.push((Some(body), self.stack.bytes()));
        }
        self.is_action = false;
        let inline_acts = !uses_dispatch && n_logical <= INLINE_MAX_FNS && act_total_bytes <= INLINE_MAX_TOTAL_BYTES;
        let mut inlined_act_stack = 0usize;
        let act_prologue = format!("{s1_act}  int emitted_ = 0;\n  (void)act_id_; (void)params_;\n");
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
            let sig = format!(
                "{qual} int act_{i}(const tlx_host *h, tlx_ctx *cx, const uint64_t *s0, uint32_t act_id_, const uint64_t *params_)"
            );
            match body {
                Some(b) => writeln!(funcs, "{sig} {{\n{act_prologue}{b}  return emitted_ ? TLX_OK_EMITTED : TLX_OK;\n}}\n").unwrap(),
                None if !uses_dispatch && n_logical <= INLINE_MAX_FNS => writeln!(funcs, "{sig} {{ return {UNSUPPORTED}; }}\n").unwrap(),
                None => {}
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
                None if invariants.len() <= INLINE_MAX_FNS || (n_user_invs <= INLINE_MAX_FNS && i < n_user_invs) => {
                    writeln!(funcs, "{sig} {{ return {UNSUPPORTED}; }}\n").unwrap();
                }
                None => {}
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
                if aprops.len() <= INLINE_MAX_FNS {
                    writeln!(funcs, "{sig} {{ return {UNSUPPORTED}; }}\n").unwrap();
                }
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

    fn assemble_tu(&self, plan: &NativePlan, funcs: &str, action_names: &[String], inv_names: &[String]) -> Result<String, String> {
        let n_logical_actions = self.verified.logical_action_count();
        let invariants = self.verified.predicates();
        let aprops = self.verified.transitions();
        let _ = u32::try_from(n_logical_actions).map_err(|_| "action count exceeds u32::MAX".to_string())?;
        let _ = u32::try_from(invariants.len()).map_err(|_| "invariant count exceeds u32::MAX".to_string())?;
        let _ = u32::try_from(aprops.len()).map_err(|_| "action property count exceeds u32::MAX".to_string())?;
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
        emit_action_dispatchers(&mut src, self.verified, &plan.template_native, &plan.native.actions);
        emit_pred_dispatcher(
            &mut src,
            &PredDispatchSpec {
                sig: "int tlx_invariant(const tlx_host *h, tlx_ctx *cx, const uint64_t *s, uint32_t i)",
                sel: "i",
                typedef_name: "tlx_inv_fn",
                params_sig: "const tlx_host *, tlx_ctx *, const uint64_t *",
                table_name: "tlx_inv_table",
                fn_prefix: "inv",
                call_args: "h, cx, s",
                unused_voids: "(void)h; (void)cx; (void)s; (void)i;",
            },
            &plan.native.invariants,
        );
        emit_inv_all(&mut src, n_user_invs);
        emit_pred_dispatcher(
            &mut src,
            &PredDispatchSpec {
                sig: "int tlx_action_property(const tlx_host *h, tlx_ctx *cx, const uint64_t *s, const uint64_t *t, uint32_t i)",
                sel: "i",
                typedef_name: "tlx_aprop_fn",
                params_sig: "const tlx_host *, tlx_ctx *, const uint64_t *, const uint64_t *",
                table_name: "tlx_aprop_table",
                fn_prefix: "aprop",
                call_args: "h, cx, s, t",
                unused_voids: "(void)h; (void)cx; (void)s; (void)t; (void)i;",
            },
            &plan.native.action_properties,
        );
        Ok(src)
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
        let mut param_init = String::new();
        if !f.params.is_empty() {
            let mut off = 0usize;
            for &p in &f.params {
                let ty = f.temps[p as usize];
                match ty {
                    Ty::Bool => {
                        writeln!(param_init, "  int64_t {} = (params_[{off}] != 0ULL) ? 1LL : 0LL;", temp(p)).unwrap();
                        off += 1;
                    }
                    Ty::Int => {
                        writeln!(param_init, "  int64_t {} = (int64_t)params_[{off}];", temp(p)).unwrap();
                        off += 1;
                    }
                    Ty::Enc(sid) => {
                        writeln!(param_init, "  const uint64_t *{} = params_ + {off};", temp(p)).unwrap();
                        off += self.words(sid);
                    }
                    Ty::Val => {
                        self.mixing = false;
                        return no("boxed action parameter");
                    }
                }
            }
        }
        let mut body = String::new();
        let r = self.charge_stack_words(self.ty.layout.words.max(1)).and_then(|()| self.stmt(&f.body, 1, &mut body));
        self.mixing = false;
        r?;
        Ok(format!("{}{}{}", self.bufs, param_init, body))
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
        use crate::native_plan::PredPrefixTarget;
        let (lets, target) = prefix.unwrap_lets_and_arms(e).map_err(|m| Unsupported(m.into()))?;
        let mut out = String::new();
        for (t, value) in &lets {
            let ct = self.c_ty(value.ty)?;
            let v = self.expr(value)?;
            out.push_str(&format!("  {{ {ct} {} = {v};\n", temp(*t)));
        }
        match target {
            PredPrefixTarget::Whole(body) => {
                let c = self.bool_expr(body)?;
                out.push_str(&format!("  return ({c}) ? 1 : 0;\n"));
            }
            PredPrefixTarget::Leading { and, arms } => {
                for x in arms {
                    let c = self.bool_expr(x)?;
                    if and {
                        out.push_str(&format!("  if (!({c})) return 0;\n"));
                    } else {
                        out.push_str(&format!("  if ({c}) return 1;\n"));
                    }
                }
                out.push_str("  return TLX_UNSUPPORTED;\n");
            }
        }
        for _ in 0..lets.len() {
            out.push_str("  }\n");
        }
        Ok(out)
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

/// Shared inline/unroll cap across both generated C and Cranelift JIT (`ARCH-07`):
/// families up to this count emit direct switches and unrolled loops so C/JIT
/// optimize small models inline; larger families switch to O(1)-block read-only
/// function-pointer tables and loops.
pub(crate) const INLINE_MAX_FNS: usize = 32;
const INLINE_MAX_ONE_BYTES: usize = 8 * 1024;
const INLINE_MAX_TOTAL_BYTES: usize = 48 * 1024;

const _: () = assert!(INLINE_MAX_FNS > 0);

/// Emit a read-only dense function-pointer table of `native.len()` slots with
/// `NULL` in non-native positions.
fn emit_fn_table(src: &mut String, typedef_name: &str, params_sig: &str, table_name: &str, fn_prefix: &str, native: &[bool]) {
    writeln!(src, "typedef int (*{typedef_name})({params_sig});").unwrap();
    writeln!(src, "static const {typedef_name} {table_name}[{}] = {{", native.len()).unwrap();
    for (chunk_idx, chunk) in native.chunks(8).enumerate() {
        src.push_str("  ");
        for (off, &ok) in chunk.iter().enumerate() {
            let i = chunk_idx * 8 + off;
            if off > 0 {
                src.push_str(", ");
            }
            if ok {
                write!(src, "{fn_prefix}_{i}").unwrap();
            } else {
                src.push_str("NULL");
            }
        }
        if (chunk_idx + 1) * 8 < native.len() {
            src.push(',');
        }
        src.push('\n');
    }
    src.push_str("};\n");
}

struct PredDispatchSpec<'a> {
    sig: &'a str,
    sel: &'a str,
    typedef_name: &'a str,
    params_sig: &'a str,
    table_name: &'a str,
    fn_prefix: &'a str,
    call_args: &'a str,
    unused_voids: &'a str,
}

/// Emit `tlx_invariant` or `tlx_action_property`: direct `switch` up to
/// [`INLINE_MAX_FNS`], or a read-only function-pointer table above it.
fn emit_pred_dispatcher(src: &mut String, spec: &PredDispatchSpec<'_>, native: &[bool]) {
    let n = native.len();
    if n <= INLINE_MAX_FNS {
        writeln!(src, "{} {{\n  switch ({}) {{", spec.sig, spec.sel).unwrap();
        for i in 0..n {
            writeln!(src, "  case {i}: return {}_{i}({});", spec.fn_prefix, spec.call_args).unwrap();
        }
        src.push_str("  default: return TLX_UNSUPPORTED;\n  }\n}\n");
        return;
    }
    if !native.iter().any(|&ok| ok) {
        writeln!(src, "{} {{\n  {}\n  return TLX_UNSUPPORTED;\n}}\n", spec.sig, spec.unused_voids).unwrap();
        return;
    }
    emit_fn_table(src, spec.typedef_name, spec.params_sig, spec.table_name, spec.fn_prefix, native);
    writeln!(
        src,
        "{} {{\n  if ({} >= {n}u) return TLX_UNSUPPORTED;\n  {} fn_ = {}[{}];\n  if (!fn_) return TLX_UNSUPPORTED;\n  return fn_({});\n}}\n",
        spec.sig, spec.sel, spec.typedef_name, spec.table_name, spec.sel, spec.call_args
    )
    .unwrap();
}

const ACT_FN_PARAMS_SIG: &str = "const tlx_host *, tlx_ctx *, const uint64_t *, uint32_t, const uint64_t *";

/// Emit `tlx_next` and `tlx_next_all`:
/// - For 1:1 unparameterized actions: direct `switch` / unrolled calls up to
///   [`INLINE_MAX_FNS`], or a shared read-only `tlx_act_table` + O(1) loop above it.
/// - For parameterized action templates: a compact `tlx_act_tpls[K]` function
///   table, `tlx_act_params` word pool, and `tlx_act_map[N]` dispatch table.
fn emit_action_dispatchers(src: &mut String, verified: &crate::verify::Program<'_>, template_native: &[bool], native: &[bool]) {
    let n = native.len();
    if verified.uses_action_dispatch() {
        let dispatch = verified.dispatch().expect("uses_action_dispatch implies dispatch");
        emit_template_action_dispatchers(src, dispatch, template_native, native);
        return;
    }
    if n <= INLINE_MAX_FNS {
        emit_next_inline(src, n);
        emit_next_all_inline(src, n);
        return;
    }
    if !native.iter().any(|&ok| ok) {
        emit_unsupported_action_dispatchers(src);
        return;
    }
    emit_fn_table(src, "tlx_act_fn", ACT_FN_PARAMS_SIG, "tlx_act_table", "act", native);
    writeln!(
        src,
        "int tlx_next(const tlx_host *h, tlx_ctx *cx, const uint64_t *s, uint32_t a) {{\n  if (a >= {n}u) return TLX_UNSUPPORTED;\n  tlx_act_fn fn_ = tlx_act_table[a];\n  if (!fn_) return TLX_UNSUPPORTED;\n  int r_ = fn_(h, cx, s, a, NULL);\n  return r_ == TLX_OK_EMITTED ? TLX_OK : r_;\n}}"
    )
    .unwrap();
    writeln!(
        src,
        "int tlx_next_all(const tlx_host *h, tlx_ctx *cx, const uint64_t *s, uint32_t prio_count, uint32_t *failed_action_out) {{\n  for (uint32_t i_ = 0; i_ < {n}u; i_++) {{\n    tlx_act_fn fn_ = tlx_act_table[i_];\n    if (!fn_) {{ if (failed_action_out) *failed_action_out = i_; return TLX_UNSUPPORTED; }}\n    int r_ = fn_(h, cx, s, i_, NULL);\n    if (r_ < 0) {{ if (failed_action_out) *failed_action_out = i_; return r_; }}\n    if (r_ == TLX_STOP) return TLX_STOP;\n    if (i_ < prio_count && r_ == TLX_OK_EMITTED) return TLX_OK;\n  }}\n  return TLX_OK;\n}}"
    )
    .unwrap();
}

fn emit_unsupported_action_dispatchers(src: &mut String) {
    src.push_str(
        "int tlx_next(const tlx_host *h, tlx_ctx *cx, const uint64_t *s, uint32_t a) {\n  (void)h; (void)cx; (void)s; (void)a;\n  return TLX_UNSUPPORTED;\n}\n",
    );
    src.push_str(
        "int tlx_next_all(const tlx_host *h, tlx_ctx *cx, const uint64_t *s, uint32_t prio_count, uint32_t *failed_action_out) {\n  (void)h; (void)cx; (void)s; (void)prio_count;\n  if (failed_action_out) *failed_action_out = 0u;\n  return TLX_UNSUPPORTED;\n}\n",
    );
}

fn emit_template_action_dispatchers(src: &mut String, dispatch: &ActionDispatch, template_native: &[bool], native: &[bool]) {
    let n = native.len();
    let k = template_native.len();
    if n == 0 {
        emit_next_inline(src, 0);
        emit_next_all_inline(src, 0);
        return;
    }
    if !native.iter().any(|&ok| ok) {
        emit_unsupported_action_dispatchers(src);
        return;
    }
    emit_fn_table(src, "tlx_act_fn", ACT_FN_PARAMS_SIG, "tlx_act_tpls", "act", template_native);
    let pw = &dispatch.param_words;
    if pw.is_empty() {
        src.push_str("static const uint64_t tlx_act_params[1] = {0ULL};\n");
    } else {
        writeln!(src, "static const uint64_t tlx_act_params[{}] = {{", pw.len()).unwrap();
        for (ci, chunk) in pw.chunks(16).enumerate() {
            src.push_str("  ");
            for (off, &w) in chunk.iter().enumerate() {
                if off > 0 {
                    src.push_str(", ");
                }
                write!(src, "{w}ULL").unwrap();
            }
            if (ci + 1) * 16 < pw.len() {
                src.push(',');
            }
            src.push('\n');
        }
        src.push_str("};\n");
    }
    src.push_str("typedef struct { uint32_t tpl; uint32_t off; } tlx_act_slot;\n");
    writeln!(src, "static const tlx_act_slot tlx_act_map[{n}] = {{").unwrap();
    for (ci, chunk) in dispatch.entries.chunks(8).enumerate() {
        src.push_str("  ");
        for (off, entry) in chunk.iter().enumerate() {
            if off > 0 {
                src.push_str(", ");
            }
            match *entry {
                Some((t, po)) if template_native[t as usize] => write!(src, "{{{t}u,{po}u}}").unwrap(),
                _ => write!(src, "{{{NO_TEMPLATE}u,0u}}").unwrap(),
            }
        }
        if (ci + 1) * 8 < n {
            src.push(',');
        }
        src.push('\n');
    }
    src.push_str("};\n");
    writeln!(
        src,
        "int tlx_next(const tlx_host *h, tlx_ctx *cx, const uint64_t *s, uint32_t a) {{\n  if (a >= {n}u) return TLX_UNSUPPORTED;\n  tlx_act_slot sl_ = tlx_act_map[a];\n  if (sl_.tpl >= {k}u) return TLX_UNSUPPORTED;\n  tlx_act_fn fn_ = tlx_act_tpls[sl_.tpl];\n  if (!fn_) return TLX_UNSUPPORTED;\n  int r_ = fn_(h, cx, s, a, tlx_act_params + sl_.off);\n  return r_ == TLX_OK_EMITTED ? TLX_OK : r_;\n}}"
    )
    .unwrap();
    writeln!(
        src,
        "int tlx_next_all(const tlx_host *h, tlx_ctx *cx, const uint64_t *s, uint32_t prio_count, uint32_t *failed_action_out) {{\n  for (uint32_t i_ = 0; i_ < {n}u; i_++) {{\n    tlx_act_slot sl_ = tlx_act_map[i_];\n    if (sl_.tpl >= {k}u) {{ if (failed_action_out) *failed_action_out = i_; return TLX_UNSUPPORTED; }}\n    tlx_act_fn fn_ = tlx_act_tpls[sl_.tpl];\n    if (!fn_) {{ if (failed_action_out) *failed_action_out = i_; return TLX_UNSUPPORTED; }}\n    int r_ = fn_(h, cx, s, i_, tlx_act_params + sl_.off);\n    if (r_ < 0) {{ if (failed_action_out) *failed_action_out = i_; return r_; }}\n    if (r_ == TLX_STOP) return TLX_STOP;\n    if (i_ < prio_count && r_ == TLX_OK_EMITTED) return TLX_OK;\n  }}\n  return TLX_OK;\n}}"
    )
    .unwrap();
}

/// Emit `tlx_next` with an inline `switch`, normalizing `TLX_OK_EMITTED` to `TLX_OK`.
fn emit_next_inline(src: &mut String, n: usize) {
    src.push_str("int tlx_next(const tlx_host *h, tlx_ctx *cx, const uint64_t *s, uint32_t a) {\n");
    if n == 0 {
        src.push_str("  (void)h; (void)cx; (void)s; (void)a;\n  return TLX_UNSUPPORTED;\n}\n");
        return;
    }
    src.push_str("  int r_;\n  switch (a) {\n");
    for i in 0..n {
        writeln!(src, "  case {i}: r_ = act_{i}(h, cx, s, {i}u, NULL); break;").unwrap();
    }
    src.push_str("  default: return TLX_UNSUPPORTED;\n  }\n  return r_ == TLX_OK_EMITTED ? TLX_OK : r_;\n}\n");
}

/// Emit unrolled fused `tlx_next_all` calling `act_0 .. act_{n-1}` in declaration order.
fn emit_next_all_inline(src: &mut String, n: usize) {
    src.push_str(
        "int tlx_next_all(const tlx_host *h, tlx_ctx *cx, const uint64_t *s, uint32_t prio_count, uint32_t *failed_action_out) {\n",
    );
    src.push_str("  (void)h; (void)cx; (void)s; (void)prio_count; (void)failed_action_out;\n");
    if n > 0 {
        src.push_str("  int r_;\n");
        for i in 0..n {
            writeln!(
                src,
                "  r_ = act_{i}(h, cx, s, {i}u, NULL);\n  if (r_ < 0) {{ if (failed_action_out) *failed_action_out = {i}u; return r_; }}\n  if (r_ == TLX_STOP) return TLX_STOP;\n  if ({i}u < prio_count && r_ == TLX_OK_EMITTED) return TLX_OK;"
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

#[cfg(test)]
mod tests {
    use std::fmt::Write as _;
    use std::sync::Arc;

    use tlx_layout::{Layout, Shape};
    use tlx_native::native::{InvAllResult, NativeLib, NextAllResult, ERR, OK, STOP, UNSUPPORTED};
    use tlx_runtime::Model;
    use tlx_testkit::diff::Harness;
    use tlx_testkit::spec::load;
    use tlx_value::Value;

    use super::{CGen, INLINE_MAX_FNS};
    use crate::ir::{ActionFn, PredFn};
    use crate::lower::Lowerer;
    use crate::native_plan::{build_plan, NativeSet};
    use crate::types::Typing;

    const N_LARGE: usize = INLINE_MAX_FNS + 8; // 40 > 32

    fn lower_and_build(
        tla: &str,
        cfg: &str,
        shapes: Vec<Shape>,
        #[cfg(feature = "jit")] jit_cache: Option<&mut crate::jit::JitCache>,
    ) -> (Arc<Layout>, NativeSet, String, NativeLib, Vec<(&'static str, NativeLib)>) {
        let h = Harness::with_shapes(tla, cfg, shapes.clone());
        let c_lib = h.lib.expect("C library built");
        let base = load(tla, cfg);
        let layout = Arc::new(Layout::new(shapes));
        let ip = base.ip.clone();
        let mut lw = Lowerer::with_typing(&ip, Typing::new(layout.clone()));
        let init = lw.lower_init(base.init_expr()).ok();
        let actions: Vec<Option<ActionFn>> = base.actions().iter().map(|a| lw.lower_action(a).ok()).collect();
        let invariants: Vec<PredFn> = base.invariant_exprs().iter().zip(base.invariant_names()).map(|(e, n)| lw.lower_pred(n, e)).collect();
        let aprops: Vec<PredFn> =
            base.action_property_exprs().iter().zip(base.action_property_names()).map(|(e, n)| lw.lower_trans_pred(n, e)).collect();
        let typing = lw.into_typing();
        let verified = crate::verify::Program::new(&typing, init.as_ref(), &actions, &invariants, &aprops).expect("verified IR");
        let plan = build_plan(&verified, None, None);
        let c_src =
            CGen::new(&verified).library(&plan, base.action_names(), base.invariant_names()).expect("C library generation succeeds");
        #[allow(unused_mut)]
        let mut jit_libs: Vec<(&'static str, NativeLib)> = Vec::new();
        #[cfg(feature = "jit")]
        {
            let j = crate::jit::library_with_cache(&verified, Some(&plan), None, base.action_names(), base.invariant_names(), jit_cache)
                .expect("JIT library compilation succeeds");
            assert_eq!(j.native, plan.native, "JIT and C NativeSet must match");
            jit_libs.push(("jit", j.lib));
        }
        (layout, plan.native, c_src, c_lib, jit_libs)
    }

    fn encode(layout: &Layout, x: i64, y: i64, flag: bool) -> Vec<u64> {
        let mut w = vec![0u64; layout.words];
        layout.encode_state(&[Value::Int(x), Value::Int(y), Value::Bool(flag)], &mut w).expect("encode state");
        w
    }

    fn decode_runs(layout: &Layout, slab: &[u64], runs: &[(u32, usize)]) -> Vec<(u32, Vec<Value>)> {
        let mut out = Vec::new();
        let mut pos = 0usize;
        for &(act, end) in runs {
            while pos < end {
                let w = &slab[pos * layout.words..(pos + 1) * layout.words];
                out.push((act, layout.decode_state(w)));
                pos += 1;
            }
        }
        out
    }

    /// Table-driven `tlx_next` and `tlx_next_all` above `INLINE_MAX_FNS` across
    /// both C and Cranelift JIT: normal completion + packed bit-word zeroing,
    /// `prio_count > 32` early stop, budget `STOP`, mid-sequence `ERR` (idx 27)
    /// and `MISS` (idx 37) `failed_out` attribution, OOB `UNSUPPORTED`, and
    /// layout-widening `JitCache` reuse under `TLX_PARANOID=1`.
    #[test]
    fn table_driven_actions_above_inline_cap_c_and_jit() {
        let mut tla =
            String::from("---- MODULE TableAct40 ----\nEXTENDS Integers\nVARIABLES x, y, flag\nInit == x = 0 /\\ y = 0 /\\ flag = FALSE\n");
        for i in 0..N_LARGE {
            let even = if i % 2 == 0 { "TRUE" } else { "FALSE" };
            let s1_body = if i == 27 {
                format!("x' = 1 \\div (x - 1) /\\ y' = {i} /\\ flag' = FALSE")
            } else {
                format!("x' = 2 /\\ y' = {i} /\\ flag' = FALSE")
            };
            let s2_body = if i == 37 {
                "x' = 3 /\\ y' = 999 /\\ flag' = FALSE".to_string()
            } else {
                format!("x' = 3 /\\ y' = {i} /\\ flag' = FALSE")
            };
            let s3_body = if i >= 34 { format!("x' = 4 /\\ y' = {i} /\\ flag' = {even}") } else { "FALSE".to_string() };
            writeln!(
                tla,
                "A{i} == IF x = 0 THEN x' = 1 /\\ y' = {i} /\\ flag' = {even} ELSE IF x = 1 THEN {s1_body} ELSE IF x = 2 THEN {s2_body} ELSE IF x = 3 THEN {s3_body} ELSE FALSE"
            )
            .unwrap();
        }
        let disj = (0..N_LARGE).map(|i| format!("A{i}")).collect::<Vec<_>>().join(" \\/ ");
        writeln!(tla, "Next == {disj}\n====").unwrap();
        let cfg = "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n";
        let shapes = vec![Shape::Int { lo: 0, hi: 5 }, Shape::Int { lo: 0, hi: 50 }, Shape::Bool];

        #[cfg(feature = "jit")]
        let mut jit_cache = crate::jit::JitCache::default();
        let (layout, native, c_src, c_lib, jit_libs) = lower_and_build(
            &tla,
            cfg,
            shapes.clone(),
            #[cfg(feature = "jit")]
            Some(&mut jit_cache),
        );
        assert_eq!(native.actions.len(), N_LARGE);
        assert!(native.actions.iter().all(|&ok| ok), "all 40 actions must be native");
        assert!(c_src.contains("static const tlx_act_fn tlx_act_table[40]"), "C must emit table-driven tlx_act_table");
        assert!(!c_src.contains("case 39:"), "C must not emit 40-arm switch");

        let libs: Vec<(&str, &NativeLib)> = std::iter::once(("c", &c_lib)).chain(jit_libs.iter().map(|(n, l)| (*n, l))).collect();
        let s0 = encode(&layout, 0, 0, false);
        let s1 = encode(&layout, 1, 0, false);
        let s2 = encode(&layout, 2, 0, false);
        let s3 = encode(&layout, 3, 0, false);

        for &(name, lib) in &libs {
            // (a) All 40 actions succeed in order with packed bit-word zeroing on s1.
            let (mut slab, mut runs) = (Vec::new(), Vec::new());
            let r = lib.next_all_flat(&s0, 0, &mut slab, &mut runs);
            assert_eq!(
                r,
                NextAllResult { rc: OK, states: N_LARGE, raw_emitted: N_LARGE, failed_action: None, paused_action: None },
                "{name} all-ok"
            );
            let decoded = decode_runs(&layout, &slab, &runs);
            assert_eq!(decoded.len(), N_LARGE);
            for (i, (act, vals)) in decoded.iter().enumerate() {
                assert_eq!(*act, i as u32, "{name} action order");
                assert_eq!(vals, &[Value::Int(1), Value::Int(i as i64), Value::Bool(i % 2 == 0)], "{name} action {i} state");
            }

            // (b1) Early stop via prio_count = 35 > INLINE_MAX_FNS: actions 0..34 disabled on s3, 34 emits and stops.
            slab.clear();
            runs.clear();
            let r = lib.next_all_flat(&s3, 35, &mut slab, &mut runs);
            assert_eq!(r, NextAllResult { rc: OK, states: 1, raw_emitted: 1, failed_action: None, paused_action: None }, "{name} prio=35");
            assert_eq!(runs, vec![(34, 1)], "{name} prio=35 stops at action 34");

            // (b2) Early stop via live word budget -> STOP with exact paused_action.
            slab.clear();
            runs.clear();
            let r = lib.next_all_flat_bounded(&s0, 0, layout.words * 35, &mut slab, &mut runs);
            assert_eq!(r.rc, STOP, "{name} budget STOP");
            assert_eq!(r.paused_action, Some(35), "{name} paused at 35");
            assert_eq!(r.states, 35, "{name} kept 0..35");

            // (c1) Mid-sequence ERR at index 27: failed_action == Some(27), 0..27 committed.
            slab.clear();
            runs.clear();
            let r = lib.next_all_flat(&s1, 0, &mut slab, &mut runs);
            assert_eq!(r.rc, ERR, "{name} ERR at 27");
            assert_eq!(r.failed_action, Some(27), "{name} failed_out == 27");
            assert_eq!(r.states, 27, "{name} kept 0..27 before ERR");

            // (c2) Mid-sequence layout-miss bailout (TLX_ERR) at index 37: failed_action == Some(37), 0..37 committed.
            slab.clear();
            runs.clear();
            let r = lib.next_all_flat(&s2, 0, &mut slab, &mut runs);
            assert_eq!(r.rc, ERR, "{name} layout-miss bailout at 37");
            assert_eq!(r.failed_action, Some(37), "{name} failed_out == 37");
            assert_eq!(r.states, 37, "{name} kept 0..37 before bailout");

            // (d) Direct tlx_next: OK_EMITTED normalized to OK, and OOB returns UNSUPPORTED.
            for sel in [0u32, 27, 39] {
                let mut out = Vec::new();
                let res = lib.next_flat(&s0, sel, &mut out);
                assert_eq!(res.rc, OK, "{name} next({sel}) rc");
                assert_eq!(res.states, 1, "{name} next({sel}) states");
                assert_eq!(layout.decode_state(&out), vec![Value::Int(1), Value::Int(sel as i64), Value::Bool(sel % 2 == 0)]);
            }
            for oob in [N_LARGE as u32, u32::MAX] {
                let mut out = Vec::new();
                let res = lib.next_flat(&s0, oob, &mut out);
                assert_eq!(res.rc, UNSUPPORTED, "{name} next({oob}) OOB");
                assert_eq!(res.states, 0);
            }
        }

        // (e) Layout-widening JitCache reuse: compile a second widened module into the same
        // JitCache and verify the table-driven dispatchers remap DataId relocations cleanly.
        #[cfg(feature = "jit")]
        {
            let wide_shapes = vec![Shape::Int { lo: 0, hi: 5 }, Shape::Int { lo: 0, hi: 1000 }, Shape::Bool];
            let (wide_layout, _, _, _, wide_jit) = lower_and_build(&tla, cfg, wide_shapes, Some(&mut jit_cache));
            assert!(jit_cache.hits() > 0, "widened recompile should hit JitCache");
            let ws2 = encode(&wide_layout, 2, 0, false);
            let (mut slab, mut runs) = (Vec::new(), Vec::new());
            let r = wide_jit[0].1.next_all_flat(&ws2, 0, &mut slab, &mut runs);
            assert_eq!(r.rc, OK, "widened JIT table dispatch must accept y' = 999");
            assert_eq!(r.states, N_LARGE);
        }
    }

    /// Sparse native/interpreted actions (`N = 40`, slot 19 non-native), table-driven
    /// invariants (`tlx_invariant`/`tlx_inv_all`, `N = 40`), and table-driven action
    /// properties (`tlx_action_property`, `N = 40`).
    #[test]
    fn table_driven_sparse_actions_invs_and_aprops() {
        let mut tla =
            String::from("---- MODULE Sparse40 ----\nEXTENDS Integers, Sequences, TLC\nVARIABLES x, y\nInit == x = 0 /\\ y = 0\n");
        for i in 0..N_LARGE {
            if i == 19 {
                writeln!(tla, "A{i} == x = 0 /\\ x' = 1 /\\ y' = Len(ToString(x)) + {i}").unwrap();
            } else {
                writeln!(tla, "A{i} == x = 0 /\\ x' = 1 /\\ y' = {i}").unwrap();
            }
        }
        let disj = (0..N_LARGE).map(|i| format!("A{i}")).collect::<Vec<_>>().join(" \\/ ");
        writeln!(tla, "Next == {disj}").unwrap();
        for i in 0..N_LARGE {
            if i == 19 {
                writeln!(tla, "Inv{i} == Len(ToString(x)) >= 0").unwrap();
                writeln!(tla, "AP{i} == [][Len(ToString(x')) >= 0]_<<x, y>>").unwrap();
            } else if i == 35 {
                writeln!(tla, "Inv{i} == y # 35").unwrap();
                writeln!(tla, "AP{i} == [][y' >= 0]_<<x, y>>").unwrap();
            } else if i == 36 {
                writeln!(tla, "Inv{i} == y >= 0").unwrap();
                writeln!(tla, "AP{i} == [][y' # 36]_<<x, y>>").unwrap();
            } else {
                writeln!(tla, "Inv{i} == y >= 0").unwrap();
                writeln!(tla, "AP{i} == [][y' >= 0]_<<x, y>>").unwrap();
            }
        }
        tla.push_str("====\n");
        let mut cfg = String::from("INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n");
        for i in 0..N_LARGE {
            writeln!(cfg, "INVARIANT Inv{i}").unwrap();
            writeln!(cfg, "PROPERTY AP{i}").unwrap();
        }

        let shapes = vec![Shape::Int { lo: 0, hi: 5 }, Shape::Int { lo: 0, hi: 50 }];
        let (layout, native, c_src, c_lib, jit_libs) = lower_and_build(
            &tla,
            &cfg,
            shapes.clone(),
            #[cfg(feature = "jit")]
            None,
        );
        assert_eq!(native.actions.len(), N_LARGE);
        assert_eq!(native.invariants.len(), N_LARGE);
        assert_eq!(native.action_properties.len(), N_LARGE);
        assert!(!native.actions[19], "action 19 must be non-native");
        assert!(native.actions.iter().enumerate().all(|(i, &ok)| ok == (i != 19)));
        assert!(!native.invariants[19], "invariant 19 must be non-native");
        assert!(native.invariants.iter().enumerate().all(|(i, &ok)| ok == (i != 19)));
        assert!(!native.action_properties[19], "aprop 19 must be non-native");
        assert!(native.action_properties.iter().enumerate().all(|(i, &ok)| ok == (i != 19)));

        assert!(c_src.contains("tlx_act_table[40]"));
        assert!(c_src.contains("tlx_inv_table[40]"));
        assert!(c_src.contains("tlx_aprop_table[40]"));
        assert!(c_src.contains("NULL"));
        assert!(!c_src.contains("act_19("), "non-native act_19 stub should be omitted above INLINE_MAX_FNS");
        assert!(!c_src.contains("inv_19("), "non-native inv_19 stub should be omitted above INLINE_MAX_FNS");
        assert!(!c_src.contains("aprop_19("), "non-native aprop_19 stub should be omitted above INLINE_MAX_FNS");

        let libs: Vec<(&str, &NativeLib)> = std::iter::once(("c", &c_lib)).chain(jit_libs.iter().map(|(n, l)| (*n, l))).collect();

        let mut s0 = vec![0u64; layout.words];
        layout.encode_state(&[Value::Int(0), Value::Int(35)], &mut s0).unwrap();
        let mut s_next = vec![0u64; layout.words];
        layout.encode_state(&[Value::Int(1), Value::Int(36)], &mut s_next).unwrap();

        for &(name, lib) in &libs {
            // Sparse tlx_next: 18, 20, 39 succeed; 19 and 40 return UNSUPPORTED.
            for (sel, exp_rc, exp_states) in [(18u32, OK, 1), (19, UNSUPPORTED, 0), (20, OK, 1), (39, OK, 1), (40, UNSUPPORTED, 0)] {
                let mut out = Vec::new();
                let r = lib.next_flat(&s0, sel, &mut out);
                assert_eq!((r.rc, r.states), (exp_rc, exp_states), "{name} sparse next({sel})");
            }
            // Sparse tlx_next_all: runs 0..19 then returns UNSUPPORTED with failed_action == Some(19).
            let (mut slab, mut runs) = (Vec::new(), Vec::new());
            let r = lib.next_all_flat(&s0, 0, &mut slab, &mut runs);
            assert_eq!(r.rc, UNSUPPORTED, "{name} sparse next_all rc");
            assert_eq!(r.failed_action, Some(19), "{name} sparse next_all failed_action");
            assert_eq!(r.states, 19, "{name} sparse next_all kept 0..19");
            // Early prio stop before reaching non-native slot 19.
            slab.clear();
            runs.clear();
            let r = lib.next_all_flat(&s0, 5, &mut slab, &mut runs);
            assert_eq!(r.rc, OK, "{name} sparse next_all prio=5");
            assert_eq!(r.states, 1, "{name} sparse next_all prio=5 stopped at 0");

            // Table-driven tlx_invariant and tlx_inv_all.
            assert_eq!(lib.invariant_raw(&s0, 0), 1, "{name} inv 0");
            assert_eq!(lib.invariant_raw(&s0, 19), UNSUPPORTED, "{name} inv 19 NULL");
            assert_eq!(lib.invariant_raw(&s0, 35), 0, "{name} inv 35 violated");
            assert_eq!(lib.invariant_raw(&s0, 39), 1, "{name} inv 39");
            assert_eq!(lib.invariant_raw(&s0, 40), UNSUPPORTED, "{name} inv 40 OOB");
            assert_eq!(lib.invariant_raw(&s0, u32::MAX), UNSUPPORTED, "{name} inv u32::MAX OOB");
            assert_eq!(lib.invariants_all_raw(&s0, 0, 40), InvAllResult::Stopped { idx: 19, status: UNSUPPORTED }, "{name} inv_all 0..40");
            assert_eq!(lib.invariants_all_raw(&s0, 20, 20), InvAllResult::Stopped { idx: 35, status: 0 }, "{name} inv_all 20..40");
            assert_eq!(lib.invariants_all_raw(&s0, 36, 4), InvAllResult::AllHold, "{name} inv_all 36..40");

            // Table-driven tlx_action_property.
            assert_eq!(lib.action_property_raw(&s0, &s_next, 0), 1, "{name} aprop 0");
            assert_eq!(lib.action_property_raw(&s0, &s_next, 19), UNSUPPORTED, "{name} aprop 19 NULL");
            assert_eq!(lib.action_property_raw(&s0, &s_next, 36), 0, "{name} aprop 36 violated");
            assert_eq!(lib.action_property_raw(&s0, &s_next, 39), 1, "{name} aprop 39");
            assert_eq!(lib.action_property_raw(&s0, &s_next, 40), UNSUPPORTED, "{name} aprop 40 OOB");
        }
    }

    /// All-non-native families above `INLINE_MAX_FNS` omit unused C tables and
    /// return `UNSUPPORTED` across both C and Cranelift JIT.
    #[test]
    fn table_driven_all_unsupported_above_inline_cap() {
        let mut all_unsup = String::from("---- MODULE AllUnsup40 ----\nEXTENDS Integers, Sequences, TLC\nVARIABLE x\nInit == x = 0\n");
        for i in 0..N_LARGE {
            writeln!(all_unsup, "A{i} == x' = Len(ToString(x)) + {i}").unwrap();
            writeln!(all_unsup, "Inv{i} == Len(ToString(x)) >= 0").unwrap();
            writeln!(all_unsup, "AP{i} == [][Len(ToString(x')) >= 0]_x").unwrap();
        }
        let disj = (0..N_LARGE).map(|i| format!("A{i}")).collect::<Vec<_>>().join(" \\/ ");
        writeln!(all_unsup, "Next == {disj}\n====").unwrap();
        let mut ucfg = String::from("INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n");
        for i in 0..N_LARGE {
            writeln!(ucfg, "INVARIANT Inv{i}\nPROPERTY AP{i}").unwrap();
        }
        let (ulayout, unative, uc_src, uc_lib, ujit_libs) = lower_and_build(
            &all_unsup,
            &ucfg,
            vec![Shape::Int { lo: 0, hi: 50 }],
            #[cfg(feature = "jit")]
            None,
        );
        assert!(unative.actions.iter().all(|&ok| !ok));
        assert!(!uc_src.contains("tlx_act_table"), "all-non-native C should omit unused table");
        let ulibs: Vec<(&str, &NativeLib)> = std::iter::once(("c", &uc_lib)).chain(ujit_libs.iter().map(|(n, l)| (*n, l))).collect();
        let mut ux = vec![0u64; ulayout.words];
        ulayout.encode_state(&[Value::Int(0)], &mut ux).unwrap();
        for &(name, lib) in &ulibs {
            let (mut slab, mut runs) = (Vec::new(), Vec::new());
            let r = lib.next_all_flat(&ux, 0, &mut slab, &mut runs);
            assert_eq!((r.rc, r.failed_action), (UNSUPPORTED, Some(0)), "{name} all-unsup next_all");
            let mut out = Vec::new();
            assert_eq!(lib.next_flat(&ux, 0, &mut out).rc, UNSUPPORTED, "{name} all-unsup next");
            assert_eq!(lib.invariant_raw(&ux, 0), UNSUPPORTED, "{name} all-unsup inv");
            assert_eq!(lib.action_property_raw(&ux, &ux, 0), UNSUPPORTED, "{name} all-unsup aprop");
        }
    }

    /// Hybrid boundary: `n_user_invs <= INLINE_MAX_FNS < invariants.len()` (e.g.
    /// few user invariants plus many liveness state predicates) keeps `inv_i`
    /// stubs required by `tlx_inv_all`'s inline fast path while emitting
    /// `tlx_inv_table` for `tlx_invariant` cleanly in both C and JIT.
    #[test]
    fn table_driven_small_user_invs_with_many_predicates() {
        let mut tla =
            String::from("---- MODULE HybridInvs ----\nEXTENDS Integers, Sequences, TLC\nVARIABLE x\nInit == x = 0\nNext == x' = x\n");
        for i in 0..N_LARGE {
            if i == 1 || i == 35 {
                writeln!(tla, "Inv{i} == Len(ToString(x)) >= 0").unwrap();
            } else {
                writeln!(tla, "Inv{i} == x # {i}").unwrap();
            }
        }
        tla.push_str("====\n");
        let mut cfg = String::from("INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n");
        for i in 0..N_LARGE {
            writeln!(cfg, "INVARIANT Inv{i}").unwrap();
        }
        let base = load(&tla, &cfg);
        let layout = Arc::new(Layout::new(vec![Shape::Int { lo: 0, hi: 50 }]));
        let ip = base.ip.clone();
        let mut lw = Lowerer::with_typing(&ip, Typing::new(layout.clone()));
        let init = lw.lower_init(base.init_expr()).ok();
        let actions: Vec<Option<ActionFn>> = base.actions().iter().map(|a| lw.lower_action(a).ok()).collect();
        let invariants: Vec<PredFn> = base.invariant_exprs().iter().zip(base.invariant_names()).map(|(e, n)| lw.lower_pred(n, e)).collect();
        let typing = lw.into_typing();
        let verified = crate::verify::Program::new(&typing, init.as_ref(), &actions, &invariants, &[]).expect("verified IR");
        let plan = build_plan(&verified, None, None);
        // Only the first 3 are user invariants (<= INLINE_MAX_FNS); slots 3..40 represent extra predicates.
        let user_invs = &base.invariant_names()[..3];
        let c_src = CGen::new(&verified).library(&plan, base.action_names(), user_invs).expect("C gen succeeds");
        assert!(c_src.contains("tlx_inv_table[40]"));
        assert!(c_src.contains("inv_1("), "non-native user inv_1 stub must be retained for tlx_inv_all fast path");
        assert!(!c_src.contains("inv_35("), "non-native extra predicate inv_35 stub should be omitted");
        let tmp = tlx_testkit::TempDir::new("hybrid-invs-c");
        let opts = tlx_native::build::BuildOptions { cache_dir: tmp.path().to_path_buf(), ..Default::default() };
        tlx_native::build::build(&c_src, &opts).expect("hybrid C TU compiles cleanly");
        #[cfg(feature = "jit")]
        {
            let j = crate::jit::library_with_plan(&verified, &plan, None, base.action_names(), user_invs).expect("JIT builds");
            let mut s = vec![0u64; layout.words];
            layout.encode_state(&[Value::Int(2)], &mut s).unwrap();
            assert_eq!(j.lib.invariants_all_raw(&s, 0, 3), InvAllResult::Stopped { idx: 1, status: UNSUPPORTED });
            assert_eq!(j.lib.invariants_all_raw(&s, 2, 1), InvAllResult::Stopped { idx: 2, status: 0 });
            assert_eq!(j.lib.invariant_raw(&s, 35), UNSUPPORTED);
            assert_eq!(j.lib.invariant_raw(&s, 36), 1);
        }
    }
}
