//! Cranelift backend of the compiled tier (`TLX_JIT`, cargo feature `jit`,
//! on by default; docs/design.md §6.6).
//!
//! A port of `cgen` that emits Cranelift IR instead of C and compiles it
//! in-process. It implements the same ABI entry points as a generated C
//! library (`tlx_init`, `tlx_next`, `tlx_invariant`, `tlx_action_property`),
//! so the result plugs in as a `NativeLib`. It covers
//! the same IR as `cgen`; anything it does not translate becomes a stub
//! returning `UNSUPPORTED`, exactly like a C stub.
//!
//! Mixed mode (docs/mixed-mode.md §4): the JIT does not decide region
//! boundaries itself. It follows the model's immutable [`NativePlan`]:
//! it calls the plan's regions at their planned call sites (`NativePlan::sites`),
//! with the same host callbacks (`eval`, `elems`, `mark`/`release`), so that
//! the JIT and C libraries of a model share one region table and are
//! interchangeable. A region the JIT does not reach makes the whole library
//! fail (the caller then uses C).
//!
//! Representation (as in C): Bool/Int are `i64`; encodings are pointers
//! (`i64`) into the states, static constants (owned by the library) or
//! stack slots of the function; boxed values (mixed mode) are `i64`
//! handles. A runtime error jumps to the function's error block
//! (`return TLX_ERR`).

mod expr;
mod gen;
mod rt;
mod stmt;

use std::collections::hash_map::DefaultHasher;
use std::collections::HashMap;
use std::hash::{Hash, Hasher};
use std::sync::{Arc, Mutex};
use std::time::{Duration, Instant};

use cranelift_codegen::ir::condcodes::IntCC;
use cranelift_codegen::ir::function::FunctionStencil;
use cranelift_codegen::ir::{
    types, AbiParam, Block, InstBuilder, MemFlags, SigRef, Signature, StackSlotData, StackSlotKind, UserFuncName, Value,
};
use cranelift_codegen::settings::{self, Configurable};
use cranelift_codegen::{Context, FinalizedMachReloc};
use cranelift_frontend::{FunctionBuilder, FunctionBuilderContext, Switch};
use cranelift_jit::{JITBuilder, JITModule};
use cranelift_module::{default_libcall_names, DataDescription, DataId, FuncId, Linkage, Module, ModuleReloc};
use tlx_base::diag::{self, Topic};
use tlx_native::native::{EntryPoints, NativeLib, UNSUPPORTED};

use crate::ir::*;
use crate::native_plan::{NativePlan, NativeSet, PredMode, RegionCursor};
use crate::types::Typing;

use gen::{Gen, Kind};

/// Why an IR construct has no translation.
pub(crate) struct Unsupported(pub String);

type R<T> = Result<T, Unsupported>;

fn no<T>(msg: impl Into<String>) -> R<T> {
    Err(Unsupported(msg.into()))
}

/// At most this many threads compile the functions of a library.
const JIT_THREADS: usize = 8;

const I64: types::Type = types::I64;
const I32: types::Type = types::I32;

/// A JIT-compiled model library.
pub struct JitLibrary {
    pub lib: NativeLib,
    pub native: NativeSet,
    /// Time spent translating to Cranelift IR and compiling.
    pub compile_time: Duration,
    /// Machine code bytes.
    pub code_bytes: usize,
}

/// What keeps JIT code and its constants alive.
struct Keep {
    module: Option<JITModule>,
    _statics: SharedStatics,
}

// SAFETY: after `finalize_definitions` the module is never used again
// except to free its memory on drop; the code and constants are immutable.
unsafe impl Send for Keep {}
unsafe impl Sync for Keep {}

impl Drop for Keep {
    fn drop(&mut self) {
        if let Some(m) = self.module.take() {
            // SAFETY: the library holding the function pointers is being
            // dropped with this.
            unsafe { m.free_memory() };
        }
    }
}

/// Constant tables referenced by address from JIT code.
#[derive(Default)]
struct Statics {
    words: Vec<Box<[u64]>>,
    words_map: HashMap<Vec<u64>, i64>,
    i32s: Vec<Box<[i32]>>,
    i32s_map: HashMap<Vec<i32>, i64>,
    i64s: Vec<Box<[i64]>>,
    i64s_map: HashMap<Vec<i64>, i64>,
}

/// Append-only shared constant pool so identical constant tables keep stable
/// addresses across layout-miss restarts and outlive the `JitCache` via `Keep`.
#[derive(Clone, Default)]
pub(crate) struct SharedStatics(Arc<Mutex<Statics>>);

fn intern_slice<T: Copy + Eq + Hash>(store: &mut Vec<Box<[T]>>, map: &mut HashMap<Vec<T>, i64>, w: &[T], empty: &[T]) -> i64 {
    let key = if w.is_empty() { empty } else { w };
    if let Some(&p) = map.get(key) {
        return p;
    }
    let b: Box<[T]> = key.into();
    let p = b.as_ptr() as i64;
    store.push(b);
    map.insert(key.to_vec(), p);
    p
}

impl SharedStatics {
    pub(crate) fn words(&self, w: &[u64]) -> i64 {
        let mut s = self.0.lock().unwrap();
        let Statics { words, words_map, .. } = &mut *s;
        intern_slice(words, words_map, w, &[0])
    }
    pub(crate) fn i32s(&self, w: &[i32]) -> i64 {
        let mut s = self.0.lock().unwrap();
        let Statics { i32s, i32s_map, .. } = &mut *s;
        intern_slice(i32s, i32s_map, w, &[-1])
    }
    pub(crate) fn i64s(&self, w: &[i64]) -> i64 {
        let mut s = self.0.lock().unwrap();
        let Statics { i64s, i64s_map, .. } = &mut *s;
        intern_slice(i64s, i64s_map, w, &[0])
    }
}

/// Cross-attempt cache of compiled Cranelift machine code keyed by exact
/// `(isa_key, user_namespaces, FunctionStencil)` structural equality (no
/// hash-only reuse).
#[derive(Default)]
pub(crate) struct JitCache {
    statics: SharedStatics,
    entries: HashMap<u64, Vec<CachedFn>>,
    #[cfg(test)]
    hits: usize,
}

#[cfg(test)]
impl JitCache {
    pub(crate) fn entry_count(&self) -> usize {
        self.entries.values().map(Vec::len).sum()
    }
    pub(crate) fn hits(&self) -> usize {
        self.hits
    }
}

struct CachedFn {
    isa_key: String,
    namespaces: Vec<u32>,
    stencil: FunctionStencil,
    align: u64,
    bytes: Vec<u8>,
    relocs: Vec<FinalizedMachReloc>,
}

fn stencil_hash(isa_key: &str, namespaces: &[u32], stencil: &FunctionStencil) -> u64 {
    let mut h = DefaultHasher::new();
    isa_key.hash(&mut h);
    namespaces.hash(&mut h);
    stencil.hash(&mut h);
    h.finish()
}

/// Module-wide state of one compilation.
pub(crate) struct Cx<'t> {
    ty: &'t Typing,
    module: JITModule,
    /// Read-only module data containing `(nvars + 1)` byte offsets (`[off_0*8, ..., words*8]`).
    var_offsets: DataId,
    /// Module-local `tlx_emit_state(h, cx, s1, action) -> i32` helper (`FuncId(0)`).
    pub(super) emit_state_id: FuncId,
    statics: SharedStatics,
    /// Compiled functions (`Typing::funcs`): declared ids and nativeness.
    fn_ids: Vec<FuncId>,
    fn_native: Vec<bool>,
    /// Mixed mode: the plan's regions not called yet (None: off).
    pub(super) regions: Option<RegionCursor<'t>>,
    /// The value store operations the code may call (`host->ref_op`).
    pub(super) refops: Option<std::sync::Arc<crate::exec::refops::RefOpTable>>,
    /// Functions translated but not compiled yet (`compile`, `flush`).
    pending: Vec<(FuncId, cranelift_codegen::ir::Function)>,
}

/// Cranelift flags: `TLX_JIT_OPT` = none|speed (default speed),
/// `TLX_JIT_VERIFY` turns the IR verifier on.
fn isa_flags() -> (settings::Flags, String) {
    let mut b = settings::builder();
    b.set("use_colocated_libcalls", "false").unwrap();
    b.set("is_pic", "false").unwrap();
    let env = tlx_base::knobs::Env::process();
    let opt = env.string_or_default("TLX_JIT_OPT");
    let opt_used = if b.set("opt_level", &opt).is_ok() {
        opt
    } else {
        b.set("opt_level", "speed").unwrap();
        "speed".to_string()
    };
    let verify = env.flag("TLX_JIT_VERIFY");
    b.set("enable_verifier", if verify { "true" } else { "false" }).unwrap();
    (settings::Flags::new(b), format!("opt={opt_used};verify={verify}"))
}

/// Compile a library: same functions and entry points as `CGen::library`,
/// consuming `plan` (or building a non-mixed plan on demand when `None`).
/// Err if the host ISA is not supported or the library does not call the
/// planned regions.
#[allow(clippy::too_many_arguments)]
pub fn library(
    verified: &crate::verify::Program<'_>,
    plan: Option<&NativePlan>,
    refops: Option<std::sync::Arc<crate::exec::refops::RefOpTable>>,
    action_names: &[String],
    inv_names: &[String],
) -> Result<JitLibrary, String> {
    library_with_cache(verified, plan, refops, action_names, inv_names, None)
}

/// Compile a library consuming an immutable pre-emission [`NativePlan`].
#[allow(clippy::too_many_arguments)]
pub fn library_with_plan(
    verified: &crate::verify::Program<'_>,
    plan: &NativePlan,
    refops: Option<std::sync::Arc<crate::exec::refops::RefOpTable>>,
    action_names: &[String],
    inv_names: &[String],
) -> Result<JitLibrary, String> {
    library_with_cache(verified, Some(plan), refops, action_names, inv_names, None)
}

#[allow(clippy::too_many_arguments)]
pub(crate) fn library_with_cache(
    verified: &crate::verify::Program<'_>,
    plan: Option<&NativePlan>,
    refops: Option<std::sync::Arc<crate::exec::refops::RefOpTable>>,
    action_names: &[String],
    inv_names: &[String],
    cache: Option<&mut JitCache>,
) -> Result<JitLibrary, String> {
    let owned;
    let plan = match plan {
        Some(p) => p,
        None => {
            owned = crate::native_plan::build_plan(verified, refops.as_deref(), None);
            &owned
        }
    };
    library_inner(verified, plan, refops, action_names, inv_names, cache)
}

fn define_var_offsets(module: &mut JITModule, ty: &Typing) -> Result<DataId, String> {
    // Declare the read-only variable `(byte_offset, byte_len)` table first so
    // it always has DataId(0) across restarts.
    let var_offsets = module.declare_data("var_offsets", Linkage::Local, false, false).map_err(|e| e.to_string())?;
    let mut off_bytes = Vec::with_capacity(ty.layout.vars.len() * 16);
    for i in 0..ty.layout.vars.len() {
        let (word_off, word_len) = match ty.layout.var_loc(i) {
            tlx_layout::pack::FieldLoc::Words(w) => (w, ty.words(ty.var_sid[i]) as usize),
            tlx_layout::pack::FieldLoc::Bits(pos) => (pos.word, 0),
        };
        let byte_off = word_off.checked_mul(8).ok_or_else(|| "state byte offset overflow".to_string())? as u64;
        let byte_len = word_len.checked_mul(8).ok_or_else(|| "state byte length overflow".to_string())? as u64;
        off_bytes.extend_from_slice(&byte_off.to_le_bytes());
        off_bytes.extend_from_slice(&byte_len.to_le_bytes());
    }
    let mut dd = DataDescription::new();
    dd.define(off_bytes.into_boxed_slice());
    dd.set_align(8);
    module.define_data(var_offsets, &dd).map_err(|e| e.to_string())?;
    Ok(var_offsets)
}

#[allow(clippy::too_many_arguments)]
fn library_inner(
    verified: &crate::verify::Program<'_>,
    plan: &NativePlan,
    refops: Option<std::sync::Arc<crate::exec::refops::RefOpTable>>,
    action_names: &[String],
    inv_names: &[String],
    cache: Option<&mut JitCache>,
) -> Result<JitLibrary, String> {
    let ty = verified.typing();
    let init = verified.init();
    let actions = verified.actions();
    let invariants = verified.predicates();
    let aprops = verified.transitions();
    let t0 = Instant::now();
    plan.verify_for(verified)?;
    let regions = plan.cursor();
    let (flags, isa_key) = isa_flags();
    let isa = cranelift_native::builder().map_err(|e| e.to_string())?.finish(flags).map_err(|e| e.to_string())?;
    let mut module = JITModule::new(JITBuilder::with_isa(isa, default_libcall_names()));
    let var_offsets = define_var_offsets(&mut module, ty)?;
    let emit_state_id = gen::declare_emit_state(&mut module)?;
    let statics = cache.as_ref().map_or_else(SharedStatics::default, |c| c.statics.clone());
    let (n_regions, regions_hash) = regions.as_ref().map_or((0, 0), |r| (r.table.len() as u32, r.table.hash()));
    let mut cx = Cx {
        ty,
        module,
        var_offsets,
        emit_state_id,
        statics,
        fn_ids: Vec::new(),
        fn_native: Vec::new(),
        regions,
        refops: refops.clone(),
        pending: Vec::new(),
    };
    let mut fbc = FunctionBuilderContext::new();
    let mut ctx = cx.module.make_context();
    let mut code_bytes = 0;

    gen::define_emit_state(&mut cx, &mut ctx, &mut fbc, ty.layout.words, &mut code_bytes)?;
    cx.functions(&mut ctx, &mut fbc, &mut code_bytes)?;

    let mut native = NativeSet::default();
    let init_r = init.ok_or(Unsupported("not lowered".into()));
    let (init_id, ok, mixed) = cx.define(
        &mut ctx,
        &mut fbc,
        "init_fn",
        Kind::Init,
        Some((plan.init_mixing, Box::new(|g: &mut Gen| g.action(init_r?)))),
        || "Init".into(),
        &mut code_bytes,
    )?;
    native.init = ok;
    native.mixed_init = mixed;
    let mut act_ids = Vec::new();
    for (i, a) in actions.iter().enumerate() {
        let what = || format!("action {}", action_names.get(i).map_or("?", |s| s.as_str()));
        let r = a.as_ref().ok_or(Unsupported("not lowered".into()));
        let (id, ok, mixed) = cx.define(
            &mut ctx,
            &mut fbc,
            &format!("act_{i}"),
            Kind::Action,
            Some((plan.action_mixing[i], Box::new(|g: &mut Gen| g.action(r?)))),
            what,
            &mut code_bytes,
        )?;
        native.actions.push(ok);
        native.mixed_actions.push(mixed);
        act_ids.push(id);
    }
    let mut inv_ids = Vec::new();
    for (i, p) in invariants.iter().enumerate() {
        let what = || format!("invariant {}", inv_names.get(i).map_or("?", |s| s.as_str()));
        let (id, ok, mixed) =
            cx.define_pred(&mut ctx, &mut fbc, &format!("inv_{i}"), Kind::Invariant, p, plan.inv_modes[i], what, &mut code_bytes)?;
        native.invariants.push(ok);
        native.mixed_invariants.push(mixed);
        inv_ids.push(id);
    }
    let mut ap_ids = Vec::new();
    for (i, p) in aprops.iter().enumerate() {
        let (id, ok, mixed) = cx.define_pred(
            &mut ctx,
            &mut fbc,
            &format!("aprop_{i}"),
            Kind::ActionProperty,
            p,
            plan.aprop_modes[i],
            || format!("action property {}", p.name),
            &mut code_bytes,
        )?;
        native.action_properties.push(ok);
        native.mixed_action_properties.push(mixed);
        ap_ids.push(id);
    }
    native.mixed = [native.mixed_init]
        .iter()
        .chain(&native.mixed_actions)
        .chain(&native.mixed_invariants)
        .chain(&native.mixed_action_properties)
        .filter(|m| **m)
        .count();
    if let Some(r) = &cx.regions {
        r.finish("JIT")?;
    }

    let words = ty.layout.words;
    let entry_ids = cx.define_abi_entries(
        &mut ctx,
        &mut fbc,
        init_id,
        &act_ids,
        &inv_ids,
        &ap_ids,
        &native,
        inv_names.len().min(inv_ids.len()),
        words,
        &mut code_bytes,
    )?;
    cx.flush(&mut code_bytes, &isa_key, cache)?;
    cx.module.finalize_definitions().map_err(|e| e.to_string())?;
    let entry = finalize_entry_points(&cx.module, entry_ids, n_regions, regions_hash, refops);
    let Cx { module, statics, .. } = cx;
    let keep = Keep { module: Some(module), _statics: statics };
    // SAFETY: the entry points implement the ABI for these sizes and live
    // as long as `keep`.
    let lib = unsafe { NativeLib::from_entry_points(Box::new(keep), words, action_names.to_vec(), inv_names.to_vec(), entry) };
    Ok(JitLibrary { lib, native, compile_time: t0.elapsed(), code_bytes })
}

struct AbiEntryIds {
    init: FuncId,
    next: FuncId,
    next_all: FuncId,
    inv: FuncId,
    inv_all: FuncId,
    aprop: FuncId,
}

fn finalize_entry_points(
    module: &JITModule,
    ids: AbiEntryIds,
    n_regions: u32,
    regions_hash: u64,
    refops: Option<std::sync::Arc<crate::exec::refops::RefOpTable>>,
) -> EntryPoints {
    let f = |id: FuncId| module.get_finalized_function(id);
    // SAFETY: the functions were defined with the signatures of the ABI
    // entry points.
    unsafe {
        EntryPoints {
            init: std::mem::transmute::<*const u8, tlx_native::native::InitFn>(f(ids.init)),
            next: std::mem::transmute::<*const u8, tlx_native::native::NextFn>(f(ids.next)),
            inv: std::mem::transmute::<*const u8, tlx_native::native::InvFn>(f(ids.inv)),
            aprop: Some(std::mem::transmute::<*const u8, tlx_native::native::APropFn>(f(ids.aprop))),
            next_all: Some(std::mem::transmute::<*const u8, tlx_native::native::NextAllFn>(f(ids.next_all))),
            inv_all: Some(std::mem::transmute::<*const u8, tlx_native::native::InvAllFn>(f(ids.inv_all))),
            n_regions,
            regions_hash,
            refops: refops.map(|t| t as std::sync::Arc<dyn tlx_native::mixed::RefOps>),
        }
    }
}

/// Only the fingerprint function of `words`-word states (for tests); the
/// first element keeps the code alive.
#[cfg(test)]
pub fn fingerprint_fn(words: usize) -> Result<(Box<dyn std::any::Any>, unsafe extern "C" fn(*const u64) -> u64), String> {
    let (flags, _) = isa_flags();
    let isa = cranelift_native::builder().map_err(|e| e.to_string())?.finish(flags).map_err(|e| e.to_string())?;
    let mut module = JITModule::new(JITBuilder::with_isa(isa, default_libcall_names()));
    let mut fbc = FunctionBuilderContext::new();
    let mut ctx = module.make_context();
    let id = define_fingerprint(&mut module, &mut ctx, &mut fbc, words, &mut 0)?;
    module.finalize_definitions().map_err(|e| e.to_string())?;
    // SAFETY: defined with this signature.
    let f = unsafe { std::mem::transmute::<*const u8, unsafe extern "C" fn(*const u64) -> u64>(module.get_finalized_function(id)) };
    Ok((Box::new(Keep { module: Some(module), _statics: SharedStatics::default() }), f))
}

impl<'t> Cx<'t> {
    /// Emit the ABI entry points (`tlx_init`, `tlx_next`, `tlx_next_all`,
    /// `tlx_invariant`, `tlx_inv_all`, `tlx_action_property`).
    #[allow(clippy::too_many_arguments)]
    fn define_abi_entries(
        &mut self,
        ctx: &mut Context,
        fbc: &mut FunctionBuilderContext,
        init_id: FuncId,
        act_ids: &[FuncId],
        inv_ids: &[FuncId],
        ap_ids: &[FuncId],
        native: &NativeSet,
        n_user_invs: usize,
        words: usize,
        code_bytes: &mut usize,
    ) -> Result<AbiEntryIds, String> {
        let ptr = I64;
        let sig = |cx: &Cx, params: &[types::Type], ret: types::Type| {
            let mut s = cx.module.make_signature();
            s.params.extend(params.iter().map(|t| AbiParam::new(*t)));
            s.returns.push(AbiParam::new(ret));
            s
        };
        let init = self.trampoline(ctx, fbc, "tlx_init", sig(self, &[ptr, ptr], I32), init_id, code_bytes)?;
        let act_layout = self.action_stack_layout(words, &native.actions);
        let act_table = if act_layout.is_some() && act_ids.len() > crate::cgen::INLINE_MAX_FNS {
            Some(declare_fn_table(&mut self.module, "tlx_act_table", act_ids, &native.actions)?)
        } else {
            None
        };
        let act_sig = Kind::Action.signature(self);
        let next = self.dispatch_actions(
            ctx,
            fbc,
            "tlx_next",
            sig(self, &[ptr, ptr, ptr, I32], I32),
            act_sig.clone(),
            act_ids,
            &native.actions,
            act_layout.as_ref(),
            act_table,
            code_bytes,
        )?;
        let next_all = self.dispatch_next_all(
            ctx,
            fbc,
            "tlx_next_all",
            sig(self, &[ptr, ptr, ptr, I32, ptr], I32),
            act_sig,
            act_ids,
            &native.actions,
            act_layout.as_ref(),
            act_table,
            code_bytes,
        )?;
        let inv = self.dispatch(
            ctx,
            fbc,
            "tlx_invariant",
            "tlx_inv_table",
            sig(self, &[ptr, ptr, ptr, I32], I32),
            Kind::Invariant.signature(self),
            inv_ids,
            &native.invariants,
            &[0, 1, 2],
            code_bytes,
        )?;
        let inv_all = self.dispatch_inv_all(
            ctx,
            fbc,
            "tlx_inv_all",
            sig(self, &[ptr, ptr, ptr, I32, I32, ptr], I32),
            inv,
            &inv_ids[..n_user_invs],
            &native.invariants[..n_user_invs],
            code_bytes,
        )?;
        let aprop = self.dispatch(
            ctx,
            fbc,
            "tlx_action_property",
            "tlx_aprop_table",
            sig(self, &[ptr, ptr, ptr, ptr, I32], I32),
            Kind::ActionProperty.signature(self),
            ap_ids,
            &native.action_properties,
            &[0, 1, 2, 3],
            code_bytes,
        )?;
        Ok(AbiEntryIds { init, next, next_all, inv, inv_all, aprop })
    }

    /// Compile the function translated into `ctx` as `id`: later, with the
    /// others, in parallel (`flush`); at once when its machine code is
    /// printed (`TLX_JIT_DISASM`).
    fn compile(&mut self, ctx: &mut Context, id: FuncId, code_bytes: &mut usize) -> Result<(), String> {
        // `TLX_JIT_DISASM`: print the machine code of every function.
        let disasm = diag::enabled(Topic::Jit);
        if !disasm {
            let func = std::mem::replace(&mut ctx.func, cranelift_codegen::ir::Function::new());
            self.pending.push((id, func));
            self.module.clear_context(ctx);
            return Ok(());
        }
        ctx.set_disasm(disasm);
        self.module.define_function(id, ctx).map_err(|e| format!("{e:?}"))?;
        *code_bytes += ctx.compiled_code().map_or(0, |c| c.code_info().total_size as usize);
        if disasm {
            if let Some(v) = ctx.compiled_code().and_then(|c| c.vcode.as_ref()) {
                diag::emit(Topic::Jit, format_args!("function {id} ({}):\n{v}", ctx.func.name));
            }
        }
        self.module.clear_context(ctx);
        Ok(())
    }

    /// Compile the pending functions on several threads (Cranelift compiles
    /// a function independently of the others: calls and statics are
    /// relocations) and define them in the module, as `define_function`
    /// does: the same code, alignment and relocations. Functions whose exact
    /// `(isa_key, user_namespaces, FunctionStencil)` already exists in `cache`
    /// reuse their compiled machine bytes with relocations remapped to this
    /// module's ids.
    fn flush(&mut self, code_bytes: &mut usize, isa_key: &str, mut cache: Option<&mut JitCache>) -> Result<(), String> {
        type Compiled = Result<(u64, Vec<u8>, Vec<FinalizedMachReloc>), String>;
        let pending = std::mem::take(&mut self.pending);
        if pending.is_empty() {
            return Ok(());
        }
        let mut misses: Vec<(FuncId, cranelift_codegen::ir::Function, u64, Vec<u32>)> = Vec::new();
        let mut reused = 0u64;
        for (id, func) in pending {
            let namespaces: Vec<u32> = func.params.user_named_funcs().values().map(|n| n.namespace).collect();
            let hash = stencil_hash(isa_key, &namespaces, &func.stencil);
            let hit = cache.as_ref().and_then(|c| {
                c.entries.get(&hash)?.iter().find(|e| e.isa_key == isa_key && e.namespaces == namespaces && e.stencil == func.stencil)
            });
            if let Some(entry) = hit {
                let relocs: Vec<ModuleReloc> = entry.relocs.iter().map(|r| ModuleReloc::from_mach_reloc(r, &func, id)).collect();
                *code_bytes += entry.bytes.len();
                self.module.define_function_bytes(id, entry.align, &entry.bytes, &relocs).map_err(|e| format!("{e:?}"))?;
                reused += 1;
            } else {
                misses.push((id, func, hash, namespaces));
            }
        }
        if reused > 0 {
            #[cfg(test)]
            if let Some(c) = cache.as_deref_mut() {
                c.hits += reused as usize;
            }
            tlx_runtime::stats::add_count("JIT functions reused from cache", reused);
        }
        if misses.is_empty() {
            return Ok(());
        }
        let isa = self.module.isa();
        let next = std::sync::atomic::AtomicUsize::new(0);
        let threads = std::thread::available_parallelism().map_or(1, |n| n.get()).min(JIT_THREADS).min(misses.len());
        let compile_one = |(_, func, _, _): &(FuncId, cranelift_codegen::ir::Function, u64, Vec<u32>)| -> Compiled {
            let mut ctx = Context::for_function(func.clone());
            let align = ctx.compile(isa, &mut Default::default()).map_err(|e| format!("{e:?}"))?.buffer.alignment as u64;
            let code = ctx.compiled_code().expect("compiled");
            Ok((align, code.code_buffer().to_vec(), code.buffer.relocs().to_vec()))
        };
        let mut out: Vec<Option<Compiled>> = (0..misses.len()).map(|_| None).collect();
        let results = std::sync::Mutex::new(&mut out);
        std::thread::scope(|s| {
            for _ in 0..threads {
                s.spawn(|| loop {
                    let i = next.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
                    let Some(f) = misses.get(i) else { break };
                    let r = compile_one(f);
                    results.lock().unwrap()[i] = Some(r);
                });
            }
        });
        for ((id, func, hash, namespaces), r) in misses.into_iter().zip(out) {
            let (align, bytes, mach_relocs) = r.expect("every pending function was compiled")?;
            let relocs: Vec<ModuleReloc> = mach_relocs.iter().map(|r| ModuleReloc::from_mach_reloc(r, &func, id)).collect();
            *code_bytes += bytes.len();
            self.module.define_function_bytes(id, align, &bytes, &relocs).map_err(|e| format!("{e:?}"))?;
            if let Some(c) = cache.as_deref_mut() {
                c.entries.entry(hash).or_default().push(CachedFn {
                    isa_key: isa_key.to_string(),
                    namespaces,
                    stencil: func.stencil,
                    align,
                    bytes,
                    relocs: mach_relocs,
                });
            }
        }
        Ok(())
    }

    /// Declare and define `name` of `kind` with `body` (if planned native),
    /// or as a stub returning UNSUPPORTED. Returns its id, whether it is
    /// native, and whether it calls regions.
    #[allow(clippy::type_complexity, clippy::too_many_arguments)]
    fn define<'b>(
        &mut self,
        ctx: &mut Context,
        fbc: &mut FunctionBuilderContext,
        name: &str,
        kind: Kind,
        body: Option<(bool, Box<dyn FnOnce(&mut Gen) -> R<()> + 'b>)>,
        what: impl Fn() -> String,
        code_bytes: &mut usize,
    ) -> Result<(FuncId, bool, bool), String> {
        let sig = kind.signature(self);
        let id = self.module.declare_function(name, Linkage::Local, &sig).map_err(|e| e.to_string())?;
        let mut done = None;
        if let Some((mixing, body)) = body {
            ctx.func.signature = sig.clone();
            ctx.func.name = UserFuncName::user(0, id.as_u32());
            let calls = self.region_calls();
            let r = {
                let mut g = Gen::new(self, &mut ctx.func, fbc, kind);
                g.mixing = mixing;
                match g.check_stack().and_then(|()| body(&mut g)).and_then(|()| g.check_stack()) {
                    Ok(()) => {
                        g.finish();
                        Ok(())
                    }
                    Err(e) => Err(e),
                }
            };
            match r {
                Ok(()) => done = Some(self.region_calls() > calls),
                Err(Unsupported(why)) => {
                    if diag::enabled(Topic::Cgen) {
                        diag::emit(Topic::Cgen, format_args!("jit: {} not native: {why}", what()));
                    }
                    // The abandoned builder left its context mid-function.
                    *fbc = FunctionBuilderContext::new();
                    ctx.clear();
                }
            }
        }
        if done.is_none() {
            ctx.func.signature = sig;
            ctx.func.name = UserFuncName::user(0, id.as_u32());
            stub(&mut ctx.func, fbc);
        }
        self.compile(ctx, id, code_bytes)?;
        Ok((id, done.is_some(), done == Some(true)))
    }

    /// Emit a predicate following its immutable `NativePlan` [`PredMode`]
    /// without speculative probing; returns `Err` if JIT cannot honor it.
    #[allow(clippy::too_many_arguments)]
    fn define_pred(
        &mut self,
        ctx: &mut Context,
        fbc: &mut FunctionBuilderContext,
        name: &str,
        kind: Kind,
        p: &PredFn,
        mode: PredMode,
        what: impl Fn() -> String,
        code_bytes: &mut usize,
    ) -> Result<(FuncId, bool, bool), String> {
        let body: Option<(bool, Box<dyn FnOnce(&mut Gen) -> R<()>>)> = match mode {
            PredMode::Mixed => Some((true, Box::new(|g: &mut Gen| g.pred_whole(p)))),
            PredMode::Whole => Some((false, Box::new(|g: &mut Gen| g.pred_whole(p)))),
            PredMode::Prefix(prefix) => Some((false, Box::new(move |g: &mut Gen| g.pred_prefix_planned(p, prefix)))),
            PredMode::Unsupported => None,
        };
        let (id, ok, mixed) = self.define(ctx, fbc, name, kind, body, &what, code_bytes)?;
        if mode != PredMode::Unsupported && !ok {
            return Err(format!("JIT could not honor planned {}: {mode:?}", what()));
        }
        Ok((id, ok, mixed))
    }

    fn region_calls(&self) -> usize {
        self.regions.as_ref().map_or(0, RegionCursor::calls)
    }

    /// Whether a region (still) has its call site at `site`.
    pub(super) fn has_region(&self, site: usize) -> bool {
        self.regions.as_ref().is_some_and(|r| r.has(site))
    }

    /// Whether a region (still) is called at `e` (either site of it).
    pub(super) fn has_region_at(&self, e: &Expr) -> bool {
        self.regions.as_ref().is_some_and(|r| r.has_at(e))
    }

    /// The next region called at `site` (`has_region`).
    pub(super) fn take_region(&mut self, site: usize) -> u32 {
        self.regions.as_mut().expect("mixed mode").take(site)
    }

    /// Whether `f` translates (into a scratch function of `kind`).
    fn probe(&mut self, kind: Kind, temps: &[Ty], f: impl FnOnce(&mut Gen) -> R<()>) -> R<()> {
        let mut func = cranelift_codegen::ir::Function::with_name_signature(UserFuncName::user(1, 0), kind.signature(self));
        let mut fbc = FunctionBuilderContext::new();
        let mut g = Gen::new(self, &mut func, &mut fbc, kind);
        g.check_stack()?;
        g.set_temps(temps);
        f(&mut g)?;
        g.check_stack()
    }

    /// The compiled functions (`Typing::funcs`) that can be native: as
    /// `CGen::functions`, a function calling a non-native one is not native
    /// (fixpoint), then all native ones are defined.
    fn functions(&mut self, ctx: &mut Context, fbc: &mut FunctionBuilderContext, code_bytes: &mut usize) -> Result<(), String> {
        let n = self.ty.funcs.len();
        self.fn_native = vec![true; n];
        for i in 0..n {
            let sig = match Kind::Func(i as u32).try_signature(self) {
                Ok(s) => s,
                Err(_) => {
                    self.fn_native[i] = false;
                    self.module.make_signature()
                }
            };
            let id = self.module.declare_function(&format!("fn_{i}"), Linkage::Local, &sig).map_err(|e| e.to_string())?;
            self.fn_ids.push(id);
        }
        // A function calling a non-native one is not native; re-probe the
        // survivors until no further function is rejected (the shared
        // rejection fixpoint, `fast::rejection_fixpoint`). This backend owns
        // the probe, the signature pre-pass/ids above and the definition
        // pass below.
        crate::exec::fast::rejection_fixpoint(|| {
            let mut changed = false;
            for i in 0..n {
                if !self.fn_native[i] {
                    continue;
                }
                let f = self.ty.funcs[i].clone();
                if let Err(Unsupported(why)) = self.probe(Kind::Func(i as u32), &f.temps, |g| g.function_body(&f)) {
                    diag::emit(Topic::Cgen, format_args!("jit: function {} not native: {why}", f.name));
                    self.fn_native[i] = false;
                    changed = true;
                }
            }
            changed
        });
        for i in 0..n {
            if !self.fn_native[i] {
                continue;
            }
            let f = self.ty.funcs[i].clone();
            let kind = Kind::Func(i as u32);
            let id = self.fn_ids[i];
            ctx.func.signature = kind.signature(self);
            ctx.func.name = UserFuncName::user(0, id.as_u32());
            {
                let mut g = Gen::new(self, &mut ctx.func, fbc, kind);
                g.set_temps(&f.temps);
                g.function_body(&f).and_then(|()| g.check_stack()).map_err(|e| format!("function {}: {}", f.name, e.0))?;
                g.finish();
            }
            self.compile(ctx, id, code_bytes)?;
        }
        Ok(())
    }

    /// Declare and emit a small wrapper/dispatcher function with shared entry/finalization boilerplate.
    fn define_raw(
        &mut self,
        ctx: &mut Context,
        fbc: &mut FunctionBuilderContext,
        name: &str,
        sig: Signature,
        code_bytes: &mut usize,
        body: impl FnOnce(&mut JITModule, &mut FunctionBuilder, &[Value]),
    ) -> Result<FuncId, String> {
        let id = self.module.declare_function(name, Linkage::Local, &sig).map_err(|e| e.to_string())?;
        ctx.func.signature = sig;
        ctx.func.name = UserFuncName::user(0, id.as_u32());
        {
            let mut b = FunctionBuilder::new(&mut ctx.func, fbc);
            let entry = b.create_block();
            b.append_block_params_for_function_params(entry);
            b.switch_to_block(entry);
            let params = b.block_params(entry).to_vec();
            body(&mut self.module, &mut b, &params);
            b.seal_all_blocks();
            b.finalize();
        }
        self.compile(ctx, id, code_bytes)?;
        Ok(id)
    }

    /// Shared stack-frame sizing and packed bit-word offsets for `tlx_next` / `tlx_next_all`.
    fn action_stack_layout(&self, words: usize, native: &[bool]) -> Option<(u32, Vec<i32>)> {
        if !native.iter().any(|&ok| ok) {
            return None;
        }
        let bytes = words.max(1).checked_mul(8).filter(|&b| b <= crate::MAX_NATIVE_STACK_BYTES).and_then(|b| u32::try_from(b).ok())?;
        let bw_offs: Option<Vec<i32>> =
            self.ty.layout.bit_words().iter().map(|&(w, _)| w.checked_mul(8).and_then(|b| i32::try_from(b).ok())).collect();
        Some((bytes, bw_offs?))
    }

    /// `name(args) { return target(args); }`
    fn trampoline(
        &mut self,
        ctx: &mut Context,
        fbc: &mut FunctionBuilderContext,
        name: &str,
        sig: Signature,
        target: FuncId,
        code_bytes: &mut usize,
    ) -> Result<FuncId, String> {
        self.define_raw(ctx, fbc, name, sig, code_bytes, |module, b, params| {
            let callee = module.declare_func_in_func(target, b.func);
            let call = b.ins().call(callee, params);
            let r = b.inst_results(call)[0];
            b.ins().return_(&[r]);
        })
    }

    /// `tlx_next(h, cx, s0, sel)`: allocates the next-state buffer `s1` once
    /// here and passes `(h, cx, s0, s1, sel)` to `act_sel`, keeping `act_i`
    /// independent of the total state width `words` so unchanged actions hit
    /// `JitCache` across layout-miss restarts.
    #[allow(clippy::too_many_arguments)]
    fn dispatch_actions(
        &mut self,
        ctx: &mut Context,
        fbc: &mut FunctionBuilderContext,
        name: &str,
        sig: Signature,
        callee_sig: Signature,
        targets: &[FuncId],
        native: &[bool],
        layout: Option<&(u32, Vec<i32>)>,
        act_table: Option<(DataId, u32)>,
        code_bytes: &mut usize,
    ) -> Result<FuncId, String> {
        self.define_raw(ctx, fbc, name, sig, code_bytes, |module, b, params| match layout {
            Some((bytes, bw_offs)) => {
                let sel = params[3];
                let ss = b.create_sized_stack_slot(StackSlotData::new(StackSlotKind::ExplicitSlot, *bytes, 3));
                let s1 = b.ins().stack_addr(I64, ss, 0);
                let args = [params[0], params[1], params[2], s1, sel];
                if let Some((table_id, n)) = act_table {
                    emit_native_table_dispatch(module, b, sel, table_id, n, callee_sig, |b, sig_ref, fn_ptr| {
                        zero_bit_words(b, s1, bw_offs);
                        let call = b.ins().call_indirect(sig_ref, fn_ptr, &args);
                        normalize_action_rc(b, b.inst_results(call)[0])
                    });
                } else {
                    zero_bit_words(b, s1, bw_offs);
                    emit_native_switch(module, b, sel, targets, native, |module, b, t| {
                        let callee = module.declare_func_in_func(t, b.func);
                        let call = b.ins().call(callee, &args);
                        normalize_action_rc(b, b.inst_results(call)[0])
                    });
                }
            }
            None => {
                let u = b.ins().iconst(I32, UNSUPPORTED as i64);
                b.ins().return_(&[u]);
            }
        })
    }

    /// `tlx_next_all(h, cx, s0, prio_count, failed_action_out)`: runs all
    /// actions `0..targets.len()` in order using a single shared stack `s1`,
    /// stopping early if action `i < prio_count` emitted a state or if any
    /// action fails / returns `STOP` / is not native.
    #[allow(clippy::too_many_arguments)]
    fn dispatch_next_all(
        &mut self,
        ctx: &mut Context,
        fbc: &mut FunctionBuilderContext,
        name: &str,
        sig: Signature,
        callee_sig: Signature,
        targets: &[FuncId],
        native: &[bool],
        layout: Option<&(u32, Vec<i32>)>,
        act_table: Option<(DataId, u32)>,
        code_bytes: &mut usize,
    ) -> Result<FuncId, String> {
        self.define_raw(ctx, fbc, name, sig, code_bytes, |module, b, params| {
            if targets.is_empty() {
                let ok = b.ins().iconst(I32, gen::OK);
                b.ins().return_(&[ok]);
                return;
            }
            let Some((bytes, bw_offs)) = layout else {
                let zero = b.ins().iconst(I32, 0);
                let unsup = b.ins().iconst(I32, UNSUPPORTED as i64);
                emit_store_if_nonnull_and_ret(b, params[4], zero, unsup);
                return;
            };
            let (h, hcx, s0, prio, failed_out) = (params[0], params[1], params[2], params[3], params[4]);
            let ss = b.create_sized_stack_slot(StackSlotData::new(StackSlotKind::ExplicitSlot, *bytes, 3));
            let s1 = b.ins().stack_addr(I64, ss, 0);
            let blocks = NextAllBlocks { ok: b.create_block(), stop: b.create_block(), failed: b.create_block() };
            b.append_block_param(blocks.failed, I32);
            b.append_block_param(blocks.failed, I32);

            let env = NextAllEnv { state_args: [h, hcx, s0, s1], prio, bw_offs, blocks };
            if let Some((table_id, n)) = act_table {
                emit_next_all_table_loop(module, b, table_id, n, callee_sig, env);
            } else {
                emit_next_all_inline(module, b, targets, native, env);
            }

            b.switch_to_block(blocks.ok);
            let ok = b.ins().iconst(I32, gen::OK);
            b.ins().return_(&[ok]);

            b.switch_to_block(blocks.stop);
            let stop = b.ins().iconst(I32, gen::STOP);
            b.ins().return_(&[stop]);

            b.switch_to_block(blocks.failed);
            let idx_p = b.block_params(blocks.failed)[0];
            let rc_p = b.block_params(blocks.failed)[1];
            emit_store_if_nonnull_and_ret(b, failed_out, idx_p, rc_p);
        })
    }

    /// `tlx_inv_all(h, cx, s0, start, count, status_out)`: checks invariants
    /// `start .. start + count` in declaration order, with an unrolled direct
    /// fast path for `0..user_targets.len()` and a general loop via `tlx_inv`.
    #[allow(clippy::too_many_arguments)]
    fn dispatch_inv_all(
        &mut self,
        ctx: &mut Context,
        fbc: &mut FunctionBuilderContext,
        name: &str,
        sig: Signature,
        tlx_inv: FuncId,
        user_targets: &[FuncId],
        user_native: &[bool],
        code_bytes: &mut usize,
    ) -> Result<FuncId, String> {
        self.define_raw(ctx, fbc, name, sig, code_bytes, |module, b, params| {
            let (h, hcx, s0, start, count, status_out) = (params[0], params[1], params[2], params[3], params[4], params[5]);

            let all_hold_blk = b.create_block();
            let stopped_blk = b.create_block();
            b.append_block_param(stopped_blk, I32);
            b.append_block_param(stopped_blk, I32);

            let is_zero = b.ins().icmp_imm(IntCC::Equal, count, 0);
            let body_blk = b.create_block();
            b.ins().brif(is_zero, all_hold_blk, &[], body_blk, &[]);
            b.switch_to_block(body_blk);

            let loop_init = b.create_block();
            if !user_targets.is_empty() && user_targets.len() <= crate::cgen::INLINE_MAX_FNS {
                let start_zero = b.ins().icmp_imm(IntCC::Equal, start, 0);
                let count_eq = b.ins().icmp_imm(IntCC::Equal, count, user_targets.len() as i64);
                let fast = b.ins().band(start_zero, count_eq);
                let fast_blk = b.create_block();
                b.ins().brif(fast, fast_blk, &[], loop_init, &[]);
                b.switch_to_block(fast_blk);
                let mut terminated = false;
                for (i, &t) in user_targets.iter().enumerate() {
                    let idx_v = b.ins().iconst(I32, i as i64);
                    if !user_native[i] {
                        let unsup = b.ins().iconst(I32, UNSUPPORTED as i64);
                        b.ins().jump(stopped_blk, &[idx_v.into(), unsup.into()]);
                        terminated = true;
                        break;
                    }
                    let callee = module.declare_func_in_func(t, b.func);
                    let call = b.ins().call(callee, &[h, hcx, s0]);
                    let r = b.inst_results(call)[0];
                    let not_hold = b.ins().icmp_imm(IntCC::NotEqual, r, 1);
                    let next_blk = b.create_block();
                    b.ins().brif(not_hold, stopped_blk, &[idx_v.into(), r.into()], next_blk, &[]);
                    b.switch_to_block(next_blk);
                }
                if !terminated {
                    b.ins().jump(all_hold_blk, &[]);
                }
            } else {
                b.ins().jump(loop_init, &[]);
            }

            // General loop over k in 0..count calling tlx_invariant(h, cx, s0, start + k).
            b.switch_to_block(loop_init);
            let loop_hdr = b.create_block();
            b.append_block_param(loop_hdr, I32);
            let zero_k = b.ins().iconst(I32, 0);
            b.ins().jump(loop_hdr, &[zero_k.into()]);

            b.switch_to_block(loop_hdr);
            let k = b.block_params(loop_hdr)[0];
            let done = b.ins().icmp(IntCC::UnsignedGreaterThanOrEqual, k, count);
            let ovf_chk = b.create_block();
            b.ins().brif(done, all_hold_blk, &[], ovf_chk, &[]);

            b.switch_to_block(ovf_chk);
            let umax = b.ins().iconst(I32, u32::MAX as i64);
            let max_k = b.ins().isub(umax, start);
            let ovf = b.ins().icmp(IntCC::UnsignedGreaterThan, k, max_k);
            let call_blk = b.create_block();
            let unsup = b.ins().iconst(I32, UNSUPPORTED as i64);
            b.ins().brif(ovf, stopped_blk, &[umax.into(), unsup.into()], call_blk, &[]);

            b.switch_to_block(call_blk);
            let idx_v = b.ins().iadd(start, k);
            let inv_fn = module.declare_func_in_func(tlx_inv, b.func);
            let call = b.ins().call(inv_fn, &[h, hcx, s0, idx_v]);
            let r = b.inst_results(call)[0];
            let not_hold = b.ins().icmp_imm(IntCC::NotEqual, r, 1);
            let step_blk = b.create_block();
            b.ins().brif(not_hold, stopped_blk, &[idx_v.into(), r.into()], step_blk, &[]);

            b.switch_to_block(step_blk);
            let k_next = b.ins().iadd_imm(k, 1);
            b.ins().jump(loop_hdr, &[k_next.into()]);

            b.switch_to_block(all_hold_blk);
            let neg1 = b.ins().iconst(I32, -1);
            b.ins().return_(&[neg1]);

            b.switch_to_block(stopped_blk);
            let idx_p = b.block_params(stopped_blk)[0];
            let st_p = b.block_params(stopped_blk)[1];
            emit_store_if_nonnull_and_ret(b, status_out, st_p, idx_p);
        })
    }

    /// Dispatch `sel` (the last parameter) to `targets[sel](args...)`, or
    /// return `UNSUPPORTED` when out of bounds or non-native: direct `Switch`
    /// up to `INLINE_MAX_FNS`, or read-only function-pointer table above it.
    #[allow(clippy::too_many_arguments)]
    fn dispatch(
        &mut self,
        ctx: &mut Context,
        fbc: &mut FunctionBuilderContext,
        name: &str,
        table_name: &str,
        sig: Signature,
        callee_sig: Signature,
        targets: &[FuncId],
        native: &[bool],
        pass: &[usize],
        code_bytes: &mut usize,
    ) -> Result<FuncId, String> {
        let use_table = targets.len() > crate::cgen::INLINE_MAX_FNS;
        let table = if use_table && native.iter().any(|&ok| ok) {
            Some(declare_fn_table(&mut self.module, table_name, targets, native)?)
        } else {
            None
        };
        self.define_raw(ctx, fbc, name, sig, code_bytes, |module, b, params| {
            if use_table {
                let Some((table_id, n)) = table else {
                    let u = b.ins().iconst(I32, UNSUPPORTED as i64);
                    b.ins().return_(&[u]);
                    return;
                };
                let sel = *params.last().unwrap();
                let args: Vec<_> = pass.iter().map(|i| params[*i]).collect();
                emit_native_table_dispatch(module, b, sel, table_id, n, callee_sig, |b, sig_ref, fn_ptr| {
                    let call = b.ins().call_indirect(sig_ref, fn_ptr, &args);
                    b.inst_results(call)[0]
                });
                return;
            }
            let sel = *params.last().unwrap();
            let args: Vec<_> = pass.iter().map(|i| params[*i]).collect();
            emit_native_switch(module, b, sel, targets, native, |module, b, t| {
                let callee = module.declare_func_in_func(t, b.func);
                let call = b.ins().call(callee, &args);
                b.inst_results(call)[0]
            });
        })
    }
}

/// Declare and define a read-only dense function-pointer table of `targets.len()`
/// pointer-sized slots (`0` / `NULL` for non-native entries).
fn declare_fn_table(module: &mut JITModule, name: &str, targets: &[FuncId], native: &[bool]) -> Result<(DataId, u32), String> {
    assert_eq!(targets.len(), native.len(), "dispatch target/native mask length mismatch");
    let ptr_bytes = usize::from(module.isa().pointer_bytes());
    assert_eq!(ptr_bytes, 8, "JIT backend assumes 64-bit pointers");
    let n = u32::try_from(targets.len()).map_err(|_| format!("dispatch table {name} length exceeds u32::MAX"))?;
    let total_bytes = targets
        .len()
        .checked_mul(ptr_bytes)
        .filter(|&b| u32::try_from(b).is_ok())
        .ok_or_else(|| format!("dispatch table {name} byte size overflow"))?;
    let id = module.declare_data(name, Linkage::Local, false, false).map_err(|e| e.to_string())?;
    let mut dd = DataDescription::new();
    dd.define_zeroinit(total_bytes);
    dd.set_align(ptr_bytes as u64);
    for (i, (&func_id, &ok)) in targets.iter().zip(native).enumerate() {
        if !ok {
            continue;
        }
        let off = (i * ptr_bytes) as u32;
        let fref = module.declare_func_in_data(func_id, &mut dd);
        dd.write_function_addr(off, fref);
    }
    module.define_data(id, &dd).map_err(|e| e.to_string())?;
    Ok((id, n))
}

fn normalize_action_rc(b: &mut FunctionBuilder, r: Value) -> Value {
    let is_emitted = b.ins().icmp_imm(IntCC::Equal, r, gen::OK_EMITTED);
    let zero = b.ins().iconst(I32, gen::OK);
    b.ins().select(is_emitted, zero, r)
}

#[derive(Clone, Copy)]
struct NextAllBlocks {
    ok: Block,
    stop: Block,
    failed: Block,
}

#[derive(Clone, Copy)]
struct NextAllEnv<'a> {
    state_args: [Value; 4],
    prio: Value,
    bw_offs: &'a [i32],
    blocks: NextAllBlocks,
}

fn load_fn_ptr_slot(b: &mut FunctionBuilder, table_base: Value, idx: Value, ptr_bytes: i64) -> Value {
    let idx_u64 = b.ins().uextend(I64, idx);
    let byte_off = b.ins().imul_imm(idx_u64, ptr_bytes);
    let slot_addr = b.ins().iadd(table_base, byte_off);
    b.ins().load(I64, MemFlags::trusted().with_readonly(), slot_addr, 0)
}

/// Shared return-code dispatch for one action inside `tlx_next_all`:
/// `r < 0` -> `failed(idx, r)`, `r == STOP` -> `stop`,
/// `idx < prio && r == OK_EMITTED` -> `ok`, else continue at `cont_blk`.
fn emit_next_all_check(b: &mut FunctionBuilder, idx: Value, r: Value, prio: Value, blocks: NextAllBlocks, cont_blk: Block) {
    let is_neg = b.ins().icmp_imm(IntCC::SignedLessThan, r, 0);
    let chk_stop = b.create_block();
    b.ins().brif(is_neg, blocks.failed, &[idx.into(), r.into()], chk_stop, &[]);

    b.switch_to_block(chk_stop);
    let is_stop = b.ins().icmp_imm(IntCC::Equal, r, gen::STOP);
    let chk_prio = b.create_block();
    b.ins().brif(is_stop, blocks.stop, &[], chk_prio, &[]);

    b.switch_to_block(chk_prio);
    let in_prio = b.ins().icmp(IntCC::UnsignedLessThan, idx, prio);
    let emitted = b.ins().icmp_imm(IntCC::Equal, r, gen::OK_EMITTED);
    let done_prio = b.ins().band(in_prio, emitted);
    b.ins().brif(done_prio, blocks.ok, &[], cont_blk, &[]);
}

/// O(1)-block table lookup + `call_indirect` over `table_id[0..n]`.
fn emit_native_table_dispatch(
    module: &mut JITModule,
    b: &mut FunctionBuilder,
    sel: Value,
    table_id: DataId,
    n: u32,
    callee_sig: Signature,
    call_indirect_target: impl FnOnce(&mut FunctionBuilder, SigRef, Value) -> Value,
) {
    let ptr_bytes = i64::from(module.isa().pointer_bytes());
    let n_v = b.ins().iconst(I32, i64::from(n));
    let oob = b.ins().icmp(IntCC::UnsignedGreaterThanOrEqual, sel, n_v);
    let unsup_blk = b.create_block();
    let load_blk = b.create_block();
    b.ins().brif(oob, unsup_blk, &[], load_blk, &[]);

    b.switch_to_block(load_blk);
    let gv = module.declare_data_in_func(table_id, b.func);
    let table_base = b.ins().symbol_value(I64, gv);
    let fn_ptr = load_fn_ptr_slot(b, table_base, sel, ptr_bytes);
    let is_null = b.ins().icmp_imm(IntCC::Equal, fn_ptr, 0);
    let call_blk = b.create_block();
    b.ins().brif(is_null, unsup_blk, &[], call_blk, &[]);

    b.switch_to_block(call_blk);
    let sig_ref = b.import_signature(callee_sig);
    let out = call_indirect_target(b, sig_ref, fn_ptr);
    b.ins().return_(&[out]);

    b.switch_to_block(unsup_blk);
    let u = b.ins().iconst(I32, UNSUPPORTED as i64);
    b.ins().return_(&[u]);
}

/// Unrolled `tlx_next_all` loop body for `targets.len() <= INLINE_MAX_FNS`.
fn emit_next_all_inline(module: &mut JITModule, b: &mut FunctionBuilder, targets: &[FuncId], native: &[bool], env: NextAllEnv<'_>) {
    let [h, hcx, s0, s1] = env.state_args;
    let mut terminated = false;
    for (i, &t) in targets.iter().enumerate() {
        let idx_v = b.ins().iconst(I32, i as i64);
        if !native[i] {
            let unsup = b.ins().iconst(I32, UNSUPPORTED as i64);
            b.ins().jump(env.blocks.failed, &[idx_v.into(), unsup.into()]);
            terminated = true;
            break;
        }
        zero_bit_words(b, s1, env.bw_offs);
        let callee = module.declare_func_in_func(t, b.func);
        let call = b.ins().call(callee, &[h, hcx, s0, s1, idx_v]);
        let r = b.inst_results(call)[0];
        let next_blk = b.create_block();
        emit_next_all_check(b, idx_v, r, env.prio, env.blocks, next_blk);
        b.switch_to_block(next_blk);
    }
    if !terminated {
        b.ins().jump(env.blocks.ok, &[]);
    }
}

/// O(1)-block table-driven `tlx_next_all` loop body for `targets.len() > INLINE_MAX_FNS`.
fn emit_next_all_table_loop(
    module: &mut JITModule,
    b: &mut FunctionBuilder,
    table_id: DataId,
    n: u32,
    callee_sig: Signature,
    env: NextAllEnv<'_>,
) {
    let [h, hcx, s0, s1] = env.state_args;
    let ptr_bytes = i64::from(module.isa().pointer_bytes());
    let gv = module.declare_data_in_func(table_id, b.func);
    let table_base = b.ins().symbol_value(I64, gv);
    let sig_ref = b.import_signature(callee_sig);
    let n_v = b.ins().iconst(I32, i64::from(n));

    let loop_hdr = b.create_block();
    b.append_block_param(loop_hdr, I32);
    let zero_i = b.ins().iconst(I32, 0);
    b.ins().jump(loop_hdr, &[zero_i.into()]);

    b.switch_to_block(loop_hdr);
    let idx = b.block_params(loop_hdr)[0];
    let done = b.ins().icmp(IntCC::UnsignedGreaterThanOrEqual, idx, n_v);
    let load_blk = b.create_block();
    b.ins().brif(done, env.blocks.ok, &[], load_blk, &[]);

    b.switch_to_block(load_blk);
    let fn_ptr = load_fn_ptr_slot(b, table_base, idx, ptr_bytes);
    let is_null = b.ins().icmp_imm(IntCC::Equal, fn_ptr, 0);
    let unsup = b.ins().iconst(I32, UNSUPPORTED as i64);
    let call_blk = b.create_block();
    b.ins().brif(is_null, env.blocks.failed, &[idx.into(), unsup.into()], call_blk, &[]);

    b.switch_to_block(call_blk);
    zero_bit_words(b, s1, env.bw_offs);
    let call = b.ins().call_indirect(sig_ref, fn_ptr, &[h, hcx, s0, s1, idx]);
    let r = b.inst_results(call)[0];
    let step_blk = b.create_block();
    emit_next_all_check(b, idx, r, env.prio, env.blocks, step_blk);

    b.switch_to_block(step_blk);
    let next_idx = b.ins().iadd_imm(idx, 1);
    b.ins().jump(loop_hdr, &[next_idx.into()]);
}

fn emit_native_switch(
    module: &mut JITModule,
    b: &mut FunctionBuilder,
    sel: Value,
    targets: &[FuncId],
    native: &[bool],
    mut call_target: impl FnMut(&mut JITModule, &mut FunctionBuilder, FuncId) -> Value,
) {
    let default = b.create_block();
    let mut sw = Switch::new();
    let mut cases = Vec::new();
    for (i, &t) in targets.iter().enumerate() {
        if native[i] {
            let blk = b.create_block();
            sw.set_entry(i as u128, blk);
            cases.push((blk, t));
        }
    }
    sw.emit(b, sel, default);
    for (blk, t) in cases {
        b.switch_to_block(blk);
        let out = call_target(module, b, t);
        b.ins().return_(&[out]);
    }
    b.switch_to_block(default);
    let u = b.ins().iconst(I32, UNSUPPORTED as i64);
    b.ins().return_(&[u]);
}

fn zero_bit_words(b: &mut FunctionBuilder, s1: Value, bw_offs: &[i32]) {
    if !bw_offs.is_empty() {
        let z = b.ins().iconst(I64, 0);
        for &off in bw_offs {
            b.ins().store(MemFlags::trusted(), z, s1, off);
        }
    }
}

fn emit_store_if_nonnull_and_ret(b: &mut FunctionBuilder, out_ptr: Value, val: Value, ret: Value) {
    let has_out = b.ins().icmp_imm(IntCC::NotEqual, out_ptr, 0);
    let store_blk = b.create_block();
    let ret_blk = b.create_block();
    b.ins().brif(has_out, store_blk, &[], ret_blk, &[]);
    b.switch_to_block(store_blk);
    b.ins().store(MemFlags::trusted(), val, out_ptr, 0);
    b.ins().jump(ret_blk, &[]);
    b.switch_to_block(ret_blk);
    b.ins().return_(&[ret]);
}

/// Define a fingerprint function: `tlx_fp_words(s, n)` (tlx_abi.h) unrolled.
#[cfg(test)]
fn define_fingerprint(
    module: &mut JITModule,
    ctx: &mut Context,
    fbc: &mut FunctionBuilderContext,
    n: usize,
    code_bytes: &mut usize,
) -> Result<FuncId, String> {
    let mut sig = module.make_signature();
    sig.params.push(AbiParam::new(I64));
    sig.returns.push(AbiParam::new(I64));
    let id = module.declare_function("fp_words_test", Linkage::Local, &sig).map_err(|e| e.to_string())?;
    ctx.func.signature = sig;
    ctx.func.name = UserFuncName::user(0, id.as_u32());
    {
        let mut b = FunctionBuilder::new(&mut ctx.func, fbc);
        let entry = b.create_block();
        b.append_block_params_for_function_params(entry);
        b.switch_to_block(entry);
        let s = b.block_params(entry)[0];
        let h = gen::fp_words_ir(&mut b, s, n);
        b.ins().return_(&[h]);
        b.seal_all_blocks();
        b.finalize();
    }
    module.define_function(id, ctx).map_err(|e| format!("{e:?}"))?;
    *code_bytes += ctx.compiled_code().map_or(0, |c| c.code_info().total_size as usize);
    module.clear_context(ctx);
    Ok(id)
}

/// A function returning UNSUPPORTED.
fn stub(func: &mut cranelift_codegen::ir::Function, fbc: &mut FunctionBuilderContext) {
    let mut b = FunctionBuilder::new(func, fbc);
    let entry = b.create_block();
    b.append_block_params_for_function_params(entry);
    b.switch_to_block(entry);
    let u = b.ins().iconst(I32, UNSUPPORTED as i64);
    b.ins().return_(&[u]);
    b.seal_all_blocks();
    b.finalize();
}

#[cfg(test)]
mod tests {
    /// The JIT fingerprint is `tlx_fp_words` (tlx_abi.h): the reference
    /// values computed with cc, and the host's `fp_words` on longer states.
    #[test]
    fn fingerprint_matches_c() {
        let s: Vec<u64> = (0..23u64).map(|i| i * 0x1234567 + 7).collect();
        for line in include_str!("../../../tlx-native/tests/fp_c.txt").lines() {
            let (n, fp) = line.split_once(' ').unwrap();
            let n: usize = n.parse().unwrap();
            let (_keep, f) = super::fingerprint_fn(n).unwrap();
            // SAFETY: `s` has at least `n` words.
            assert_eq!(unsafe { f(s.as_ptr()) }.to_string(), fp, "{n} words");
        }
        let long: Vec<u64> = (0..300u64).map(|i| i.wrapping_mul(0x9e3779b97f4a7c15) ^ (i << 7)).collect();
        for n in [24, 31, 64, 65, 199, 300] {
            let (_keep, f) = super::fingerprint_fn(n).unwrap();
            // SAFETY: `long` has at least `n` words.
            assert_eq!(unsafe { f(long.as_ptr()) }, tlx_native::fp_words(&long[..n]), "{n} words");
        }
    }
}
