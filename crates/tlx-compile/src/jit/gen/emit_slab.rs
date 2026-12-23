//! Cranelift IR lowering for zero-callback direct-slab emission and inline
//! `FpSet` duplicate pre-filtering (`tlx_emit_state`).
//!
//! Compiled once per `JitLibrary` (at `FuncId(0)` before action/function ids so
//! per-action `FunctionStencil`s stay independent of total state width `words`
//! and continue hitting `JitCache` across layout-miss restarts). Mirrors
//! `tlx_emit_state` in `cgen/runtime.h` bit-for-bit across `Raw64`,
//! `Compact48`, non-dedup flat slabs (`Init`/`Next`/`NextAll`), fused
//! `budget_cap` pauses, and cold `HostFn::Emit` fallback.

use std::mem::offset_of;

use cranelift_codegen::ir::condcodes::IntCC;
use cranelift_codegen::ir::{types, AbiParam, Block, InstBuilder, MemFlags, UserFuncName, Value};
use cranelift_codegen::Context;
use cranelift_frontend::{FunctionBuilder, FunctionBuilderContext};
use cranelift_module::{FuncId, Linkage, Module};
use tlx_native::probe::{
    ProbeCtx, COMPACT_LINE_LO_OFFSET, COMPACT_LINE_SIZE, COMPACT_PUBLISHED_BASE, COMPACT_SLOTS_PER_LINE, PROBE_CAP, PROBE_NONE, PROBE_RAW64,
};

use super::{host_signature, HostFn, INLINE_WORDS, OK, STOP, VECTOR_COPY_WORDS};
use crate::jit::{rt, Cx, I32, I64};

// Pin all ProbeCtx / Compact48 schema facts against tlx-native (ARCH-07).
const _: () = {
    assert!(COMPACT_LINE_SIZE == 64);
    assert!(COMPACT_SLOTS_PER_LINE == 10);
    assert!(COMPACT_PUBLISHED_BASE == 4096);
};

const OFF_TABLE_PTR: i32 = offset_of!(ProbeCtx, table_ptr) as i32;
const OFF_N: i32 = offset_of!(ProbeCtx, n) as i32;
const OFF_LEN: i32 = offset_of!(ProbeCtx, len) as i32;
const OFF_LOW_MASK: i32 = offset_of!(ProbeCtx, low_mask) as i32;
const OFF_SAVED_PENDING: i32 = offset_of!(ProbeCtx, saved_pending_filtered) as i32;
const OFF_SAVED_EMITTED: i32 = offset_of!(ProbeCtx, saved_emitted_len) as i32;
const OFF_EMITTED_COUNT: i32 = offset_of!(ProbeCtx, emitted_count) as i32;
const OFF_PENDING_FILTERED: i32 = offset_of!(ProbeCtx, pending_filtered) as i32;
const OFF_CANDIDATE_FP: i32 = offset_of!(ProbeCtx, candidate_fp) as i32;
const OFF_OUT_WORDS: i32 = offset_of!(ProbeCtx, out_words) as i32;
const OFF_OUT_FPS: i32 = offset_of!(ProbeCtx, out_fps) as i32;
const OFF_OUT_FILTERED: i32 = offset_of!(ProbeCtx, out_filtered_before) as i32;
const OFF_OUT_ACTIONS: i32 = offset_of!(ProbeCtx, out_actions) as i32;
const OFF_SLAB_BASE: i32 = offset_of!(ProbeCtx, slab_base) as i32;
const OFF_SLAB_CAP: i32 = offset_of!(ProbeCtx, slab_cap) as i32;
const OFF_BUDGET_CAP: i32 = offset_of!(ProbeCtx, budget_cap) as i32;
const OFF_FP_FN: i32 = offset_of!(ProbeCtx, fp_fn) as i32;
const OFF_FP_CTX: i32 = offset_of!(ProbeCtx, fp_ctx) as i32;
const OFF_Q_HI_BITS: i32 = offset_of!(ProbeCtx, q_hi_bits) as i32;
const OFF_LAST_ACTION: i32 = offset_of!(ProbeCtx, last_action) as i32;
const OFF_PAUSED_ACTION: i32 = offset_of!(ProbeCtx, paused_action) as i32;
const OFF_Q_HI_MASK: i32 = offset_of!(ProbeCtx, q_hi_mask) as i32;
const OFF_MODE: i32 = offset_of!(ProbeCtx, mode) as i32;
const OFF_HAS_CANDIDATE_FP: i32 = offset_of!(ProbeCtx, has_candidate_fp) as i32;
const OFF_HAS_PAUSED: i32 = offset_of!(ProbeCtx, has_paused) as i32;

/// Maximum state width hashed via inline unrolled `fp_words_ir` before calling
/// out-of-line `rt::fp_words` to keep Cranelift compile times flat.
const INLINE_FP_MAX_WORDS: usize = 8;

/// Declare the module-local `tlx_emit_state(h, hcx, s1, action) -> i32`
/// function before any model function so it always occupies `FuncId(0)` across
/// layout-miss restarts (preserving `JitCache` hits for unaffected actions).
pub(in crate::jit) fn declare_emit_state(module: &mut cranelift_jit::JITModule) -> Result<FuncId, String> {
    let mut sig = module.make_signature();
    sig.params.extend([AbiParam::new(I64), AbiParam::new(I64), AbiParam::new(I64), AbiParam::new(I32)]);
    sig.returns.push(AbiParam::new(I32));
    module.declare_function("tlx_emit_state", Linkage::Local, &sig).map_err(|e| e.to_string())
}

/// Compile the module-local `tlx_emit_state(h, hcx, s1, action) -> i32` helper
/// specialized to `words`-word states.
pub(in crate::jit) fn define_emit_state(
    cx: &mut Cx,
    ctx: &mut Context,
    fbc: &mut FunctionBuilderContext,
    words: usize,
    code_bytes: &mut usize,
) -> Result<(), String> {
    let _ = words.checked_mul(8).and_then(|b| i64::try_from(b).ok()).ok_or_else(|| "state byte width overflow".to_string())?;
    let id = cx.emit_state_id;
    let mut sig = cx.module.make_signature();
    sig.params.extend([AbiParam::new(I64), AbiParam::new(I64), AbiParam::new(I64), AbiParam::new(I32)]);
    sig.returns.push(AbiParam::new(I32));
    let host_emit_sig = host_signature(cx, HostFn::Emit.owner().abi());
    let mut rt_fp_sig = cx.module.make_signature();
    rt_fp_sig.params.extend([AbiParam::new(I64), AbiParam::new(I64)]);
    rt_fp_sig.returns.push(AbiParam::new(I64));
    let mut fp_fn_sig = cx.module.make_signature();
    fp_fn_sig.params.extend([AbiParam::new(I64), AbiParam::new(I64), AbiParam::new(I32)]);
    fp_fn_sig.returns.push(AbiParam::new(I64));
    let mut rt_memmove_sig = cx.module.make_signature();
    rt_memmove_sig.params.extend([AbiParam::new(I64), AbiParam::new(I64), AbiParam::new(I64)]);
    rt_memmove_sig.returns.push(AbiParam::new(I64));

    ctx.func.signature = sig;
    ctx.func.name = UserFuncName::user(0, id.as_u32());
    {
        let mut b = FunctionBuilder::new(&mut ctx.func, fbc);
        let flags = MemFlags::trusted();
        let entry = b.create_block();
        b.append_block_params_for_function_params(entry);
        b.switch_to_block(entry);
        let p = b.block_params(entry).to_vec();
        let (h, hcx, s1, action) = (p[0], p[1], p[2], p[3]);

        let check_cap = b.create_block();
        let check_mode = b.create_block();
        let dedup_hash = b.create_block();
        let dup_hit = b.create_block();
        let after_probe = b.create_block();
        b.append_block_param(after_probe, I64);
        let cold_emit = b.create_block();
        b.set_cold_block(cold_emit);

        // SAFETY (JIT ABI): `hcx` is the live `CallCtx` pointer whose field at
        // offset 0 is `probe: *mut ProbeCtx` (`offset_of!(CallCtx, probe) == 0`).
        let probe = b.ins().load(I64, flags, hcx, 0);
        let is_null = b.ins().icmp_imm(IntCC::Equal, probe, 0);
        b.ins().brif(is_null, cold_emit, &[], check_cap, &[]);

        b.switch_to_block(check_cap);
        let slab_cap = b.ins().load(I64, flags, probe, OFF_SLAB_CAP);
        let has_slab = b.ins().icmp_imm(IntCC::NotEqual, slab_cap, 0);
        b.ins().brif(has_slab, check_mode, &[], cold_emit, &[]);

        b.switch_to_block(check_mode);
        let mode = b.ins().uload8(I32, flags, probe, OFF_MODE);
        let is_dedup = b.ins().icmp_imm(IntCC::NotEqual, mode, PROBE_NONE as i64);
        let zero_fp = b.ins().iconst(I64, 0);
        b.ins().brif(is_dedup, dedup_hash, &[], after_probe, &[zero_fp.into()]);

        // Inline hash (or direct `fp_fn` symmetry hook) + Raw64 / Compact48 read-only FpSet probe.
        emit_probe_loops(&mut b, flags, probe, s1, mode, words, &rt_fp_sig, &fp_fn_sig, dedup_hash, dup_hit, after_probe);

        // Duplicate hit: record action boundary + pending_filtered += 1; return OK.
        b.switch_to_block(dup_hit);
        let dup_inc = b.create_block();
        emit_note_action(&mut b, flags, probe, action, dup_inc);
        b.switch_to_block(dup_inc);
        let pf = b.ins().load(I64, flags, probe, OFF_PENDING_FILTERED);
        let pf1 = b.ins().iadd_imm(pf, 1);
        b.ins().store(flags, pf1, probe, OFF_PENDING_FILTERED);
        let ok = b.ins().iconst(I32, OK);
        b.ins().return_(&[ok]);

        // Unseen (or non-dedup) candidate: note_action, budget check, direct slab write.
        emit_slab_write(&mut b, flags, probe, s1, action, slab_cap, is_dedup, words, &rt_memmove_sig, after_probe, cold_emit);

        // Cold fallback: indirect call to `h->emit(cx, s1, action)`.
        b.switch_to_block(cold_emit);
        let emit_sig = b.import_signature(host_emit_sig);
        let emit_fn = b.ins().load(I64, flags, h, HostFn::Emit.offset());
        let call = b.ins().call_indirect(emit_sig, emit_fn, &[hcx, s1, action]);
        let r = b.inst_results(call)[0];
        b.ins().return_(&[r]);

        b.seal_all_blocks();
        b.finalize();
    }
    cx.compile(ctx, id, code_bytes)?;
    Ok(())
}

/// Emit `if (action != probe->last_action) { ... }` and jump to `cont`.
fn emit_note_action(b: &mut FunctionBuilder, flags: MemFlags, probe: Value, action: Value, cont: Block) {
    let last_act = b.ins().load(I32, flags, probe, OFF_LAST_ACTION);
    let changed = b.ins().icmp(IntCC::NotEqual, action, last_act);
    let note_blk = b.create_block();
    b.ins().brif(changed, note_blk, &[], cont, &[]);

    b.switch_to_block(note_blk);
    b.ins().store(flags, action, probe, OFF_LAST_ACTION);
    let pf = b.ins().load(I64, flags, probe, OFF_PENDING_FILTERED);
    b.ins().store(flags, pf, probe, OFF_SAVED_PENDING);
    let ec = b.ins().load(I64, flags, probe, OFF_EMITTED_COUNT);
    b.ins().store(flags, ec, probe, OFF_SAVED_EMITTED);
    b.ins().jump(cont, &[]);
}

/// Emit state hashing (`probe->fp_fn` when set, else `fp_words_ir` for
/// `words <= 8` or `rt::fp_words` for wider states) and read-only linear
/// probing for both `Raw64` and `Compact48`.
#[allow(clippy::too_many_arguments)]
fn emit_probe_loops(
    b: &mut FunctionBuilder,
    flags: MemFlags,
    probe: Value,
    s1: Value,
    mode: Value,
    words: usize,
    rt_fp_sig: &cranelift_codegen::ir::Signature,
    fp_fn_sig: &cranelift_codegen::ir::Signature,
    dedup_hash: Block,
    dup_hit: Block,
    after_probe: Block,
) {
    b.switch_to_block(dedup_hash);
    let fp_fn = b.ins().load(I64, flags, probe, OFF_FP_FN);
    let has_fp_fn = b.ins().icmp_imm(IntCC::NotEqual, fp_fn, 0);
    let fp_cb_blk = b.create_block();
    let fp_default_blk = b.create_block();
    let probe_start = b.create_block();
    b.append_block_param(probe_start, I64);
    b.ins().brif(has_fp_fn, fp_cb_blk, &[], fp_default_blk, &[]);

    b.switch_to_block(fp_cb_blk);
    let fp_ctx = b.ins().load(I64, flags, probe, OFF_FP_CTX);
    let w32 = b.ins().iconst(I32, u32::try_from(words).expect("layout words fit in u32") as i64);
    let cb_sig = b.import_signature(fp_fn_sig.clone());
    let cb_call = b.ins().call_indirect(cb_sig, fp_fn, &[fp_ctx, s1, w32]);
    let cb_fp = b.inst_results(cb_call)[0];
    b.ins().jump(probe_start, &[cb_fp.into()]);

    b.switch_to_block(fp_default_blk);
    let def_fp = if words <= INLINE_FP_MAX_WORDS {
        fp_words_ir(b, s1, words)
    } else {
        let sig = b.import_signature(rt_fp_sig.clone());
        let fn_addr = b.ins().iconst(I64, rt::fp_words as *const u8 as usize as i64);
        let n_val = b.ins().iconst(I64, words as i64);
        let call = b.ins().call_indirect(sig, fn_addr, &[s1, n_val]);
        b.inst_results(call)[0]
    };
    b.ins().jump(probe_start, &[def_fp.into()]);

    b.switch_to_block(probe_start);
    let fp = b.block_params(probe_start)[0];
    let is_zero = b.ins().icmp_imm(IntCC::Equal, fp, 0);
    let one64 = b.ins().iconst(I64, 1);
    let nfp = b.ins().select(is_zero, one64, fp);
    let n = b.ins().load(I64, flags, probe, OFF_N);
    let len = b.ins().load(I64, flags, probe, OFF_LEN);
    let home = b.ins().umulhi(nfp, n);
    let rem = b.ins().isub(len, home);
    let cap = b.ins().iconst(I64, PROBE_CAP as i64);
    let rem_lt = b.ins().icmp(IntCC::UnsignedLessThan, rem, cap);
    let steps = b.ins().select(rem_lt, rem, cap);
    let table_ptr = b.ins().load(I64, flags, probe, OFF_TABLE_PTR);

    let raw64_init = b.create_block();
    let compact_init = b.create_block();
    let is_raw64 = b.ins().icmp_imm(IntCC::Equal, mode, PROBE_RAW64 as i64);
    b.ins().brif(is_raw64, raw64_init, &[], compact_init, &[]);

    emit_raw64_probe(b, flags, table_ptr, home, steps, fp, nfp, raw64_init, dup_hit, after_probe);
    emit_compact48_probe(b, flags, probe, table_ptr, home, steps, fp, nfp, compact_init, dup_hit, after_probe);
}

#[allow(clippy::too_many_arguments)]
fn emit_raw64_probe(
    b: &mut FunctionBuilder,
    flags: MemFlags,
    table_ptr: Value,
    home: Value,
    steps: Value,
    fp: Value,
    nfp: Value,
    raw64_init: Block,
    dup_hit: Block,
    after_probe: Block,
) {
    b.switch_to_block(raw64_init);
    let raw64_hdr = b.create_block();
    b.append_block_param(raw64_hdr, I64);
    let d0 = b.ins().iconst(I64, 0);
    b.ins().jump(raw64_hdr, &[d0.into()]);

    b.switch_to_block(raw64_hdr);
    let d = b.block_params(raw64_hdr)[0];
    let raw_done = b.ins().icmp(IntCC::UnsignedGreaterThanOrEqual, d, steps);
    let raw64_body = b.create_block();
    b.ins().brif(raw_done, after_probe, &[fp.into()], raw64_body, &[]);

    b.switch_to_block(raw64_body);
    let idx = b.ins().iadd(home, d);
    let off = b.ins().ishl_imm(idx, 3);
    let slot_ptr = b.ins().iadd(table_ptr, off);
    // SAFETY (JIT ABI): `home < n`, `d < min(len - home, PROBE_CAP)` keeps
    // `home + d < len`, inside the live read-only `Raw64` `AtomicU64` table.
    let cur = b.ins().load(I64, flags, slot_ptr, 0);
    let raw_hit = b.ins().icmp(IntCC::Equal, cur, nfp);
    let raw64_chk_empty = b.create_block();
    b.ins().brif(raw_hit, dup_hit, &[], raw64_chk_empty, &[]);

    b.switch_to_block(raw64_chk_empty);
    let raw_empty = b.ins().icmp_imm(IntCC::Equal, cur, 0);
    let d_next = b.ins().iadd_imm(d, 1);
    b.ins().brif(raw_empty, after_probe, &[fp.into()], raw64_hdr, &[d_next.into()]);
}

#[allow(clippy::too_many_arguments)]
fn emit_compact48_probe(
    b: &mut FunctionBuilder,
    flags: MemFlags,
    probe: Value,
    table_ptr: Value,
    home: Value,
    steps: Value,
    fp: Value,
    nfp: Value,
    compact_init: Block,
    dup_hit: Block,
    after_probe: Block,
) {
    b.switch_to_block(compact_init);
    let low_mask = b.ins().load(I64, flags, probe, OFF_LOW_MASK);
    let low = b.ins().band(nfp, low_mask);
    let q_lo = b.ins().ireduce(I32, low);
    let low_hi64 = b.ins().ushr_imm(low, 32);
    let low_hi32 = b.ins().ireduce(I32, low_hi64);
    let q_hi_mask = b.ins().uload16(I32, flags, probe, OFF_Q_HI_MASK);
    let q_hi = b.ins().band(low_hi32, q_hi_mask);
    let q_hi_bits = b.ins().load(I32, flags, probe, OFF_Q_HI_BITS);
    let one32 = b.ins().iconst(I32, 1);
    let step = b.ins().ishl(one32, q_hi_bits);
    let want0 = b.ins().bor_imm(q_hi, COMPACT_PUBLISHED_BASE as i64);
    let g0 = b.ins().udiv_imm(home, COMPACT_SLOTS_PER_LINE as i64);
    let k0 = b.ins().urem_imm(home, COMPACT_SLOTS_PER_LINE as i64);
    let cd0 = b.ins().iconst(I64, 0);

    let compact_hdr = b.create_block();
    b.append_block_param(compact_hdr, I64);
    b.append_block_param(compact_hdr, I64);
    b.append_block_param(compact_hdr, I64);
    b.append_block_param(compact_hdr, I32);
    b.ins().jump(compact_hdr, &[cd0.into(), g0.into(), k0.into(), want0.into()]);

    b.switch_to_block(compact_hdr);
    let cparams = b.block_params(compact_hdr).to_vec();
    let (cd, cg, ck, want) = (cparams[0], cparams[1], cparams[2], cparams[3]);
    let c_done = b.ins().icmp(IntCC::UnsignedGreaterThanOrEqual, cd, steps);
    let compact_body = b.create_block();
    b.ins().brif(c_done, after_probe, &[fp.into()], compact_body, &[]);

    b.switch_to_block(compact_body);
    let line_off = b.ins().ishl_imm(cg, 6);
    let line_ptr = b.ins().iadd(table_ptr, line_off);
    let hi_off = b.ins().ishl_imm(ck, 1);
    let hi_ptr = b.ins().iadd(line_ptr, hi_off);
    // SAFETY (JIT ABI): `g * 10 + k == home + d < len`, inside the live
    // read-only `Compact48` table. When `cur == want` (>= `PUBLISHED_BASE`),
    // `fence()` below synchronizes-with the writer's `Release` store on `hi[k]`
    // before reading `lo[k]`.
    let cur_hi = b.ins().uload16(I32, flags, hi_ptr, 0);
    let hi_eq = b.ins().icmp(IntCC::Equal, cur_hi, want);
    let compact_match = b.create_block();
    let compact_chk_empty = b.create_block();
    let compact_step = b.create_block();
    b.ins().brif(hi_eq, compact_match, &[], compact_chk_empty, &[]);

    b.switch_to_block(compact_match);
    b.ins().fence();
    let lo_off = b.ins().ishl_imm(ck, 2);
    let lo_ptr = b.ins().iadd(line_ptr, lo_off);
    let cur_lo = b.ins().load(I32, flags, lo_ptr, COMPACT_LINE_LO_OFFSET as i32);
    let lo_eq = b.ins().icmp(IntCC::Equal, cur_lo, q_lo);
    b.ins().brif(lo_eq, dup_hit, &[], compact_step, &[]);

    b.switch_to_block(compact_chk_empty);
    let unpub = b.ins().icmp_imm(IntCC::UnsignedLessThan, cur_hi, COMPACT_PUBLISHED_BASE as i64);
    b.ins().brif(unpub, after_probe, &[fp.into()], compact_step, &[]);

    b.switch_to_block(compact_step);
    let want_sum = b.ins().iadd(want, step);
    let want_next = b.ins().band_imm(want_sum, 0xffff);
    let k_inc = b.ins().iadd_imm(ck, 1);
    let wrap = b.ins().icmp_imm(IntCC::Equal, k_inc, COMPACT_SLOTS_PER_LINE as i64);
    let zero64 = b.ins().iconst(I64, 0);
    let k_next = b.ins().select(wrap, zero64, k_inc);
    let g_inc = b.ins().iadd_imm(cg, 1);
    let g_next = b.ins().select(wrap, g_inc, cg);
    let cd_next = b.ins().iadd_imm(cd, 1);
    b.ins().jump(compact_hdr, &[cd_next.into(), g_next.into(), k_next.into(), want_next.into()]);
}

/// Emit `after_probe(fp)`: `note_action`, fused `budget_cap` pause check,
/// direct slab write when `slot < slab_cap`, and cold overflow hand-off.
#[allow(clippy::too_many_arguments)]
fn emit_slab_write(
    b: &mut FunctionBuilder,
    flags: MemFlags,
    probe: Value,
    s1: Value,
    action: Value,
    slab_cap: Value,
    is_dedup: Value,
    words: usize,
    rt_memmove_sig: &cranelift_codegen::ir::Signature,
    after_probe: Block,
    cold_emit: Block,
) {
    b.switch_to_block(after_probe);
    let fp = b.block_params(after_probe)[0];
    let check_budget = b.create_block();
    emit_note_action(b, flags, probe, action, check_budget);

    b.switch_to_block(check_budget);
    let ec = b.ins().load(I64, flags, probe, OFF_EMITTED_COUNT);
    let bcap = b.ins().load(I64, flags, probe, OFF_BUDGET_CAP);
    let over = b.ins().icmp(IntCC::UnsignedGreaterThanOrEqual, ec, bcap);
    let check_saved = b.create_block();
    let do_pause = b.create_block();
    let check_slot = b.create_block();
    b.set_cold_block(check_saved);
    b.set_cold_block(do_pause);
    b.ins().brif(over, check_saved, &[], check_slot, &[]);

    b.switch_to_block(check_saved);
    let saved = b.ins().load(I64, flags, probe, OFF_SAVED_EMITTED);
    let has_prior = b.ins().icmp_imm(IntCC::NotEqual, saved, 0);
    b.ins().brif(has_prior, do_pause, &[], check_slot, &[]);

    b.switch_to_block(do_pause);
    b.ins().store(flags, action, probe, OFF_PAUSED_ACTION);
    let one32 = b.ins().iconst(I32, 1);
    b.ins().istore8(flags, one32, probe, OFF_HAS_PAUSED);
    let stop = b.ins().iconst(I32, STOP);
    b.ins().return_(&[stop]);

    b.switch_to_block(check_slot);
    let slab_base = b.ins().load(I64, flags, probe, OFF_SLAB_BASE);
    let slot = b.ins().isub(ec, slab_base);
    let in_bounds = b.ins().icmp(IntCC::UnsignedLessThan, slot, slab_cap);
    let write_slab = b.create_block();
    let overflow_cold = b.create_block();
    let save_cand_fp = b.create_block();
    b.set_cold_block(overflow_cold);
    b.set_cold_block(save_cand_fp);
    b.ins().brif(in_bounds, write_slab, &[], overflow_cold, &[]);

    b.switch_to_block(write_slab);
    if words > 0 {
        let out_words = b.ins().load(I64, flags, probe, OFF_OUT_WORDS);
        let byte_off = b.ins().imul_imm(slot, (words * 8) as i64);
        let dst = b.ins().iadd(out_words, byte_off);
        // SAFETY (JIT ABI): `slot < slab_cap` and `arm_slab` reserved at least
        // `slab_cap * words` writable `u64`s at `out_words`, disjoint from `s1`.
        emit_slab_copy(b, flags, dst, s1, words, rt_memmove_sig);
    }
    let out_fps = b.ins().load(I64, flags, probe, OFF_OUT_FPS);
    let has_fps = b.ins().icmp_imm(IntCC::NotEqual, out_fps, 0);
    let write_fps = b.create_block();
    let check_actions = b.create_block();
    b.ins().brif(has_fps, write_fps, &[], check_actions, &[]);

    b.switch_to_block(write_fps);
    let slot_bytes8 = b.ins().ishl_imm(slot, 3);
    let fp_ptr = b.ins().iadd(out_fps, slot_bytes8);
    b.ins().store(flags, fp, fp_ptr, 0);
    let out_fb = b.ins().load(I64, flags, probe, OFF_OUT_FILTERED);
    let fb_ptr = b.ins().iadd(out_fb, slot_bytes8);
    let pf = b.ins().load(I64, flags, probe, OFF_PENDING_FILTERED);
    b.ins().store(flags, pf, fb_ptr, 0);
    let zero64 = b.ins().iconst(I64, 0);
    b.ins().store(flags, zero64, probe, OFF_PENDING_FILTERED);
    b.ins().jump(check_actions, &[]);

    b.switch_to_block(check_actions);
    let out_act = b.ins().load(I64, flags, probe, OFF_OUT_ACTIONS);
    let has_act = b.ins().icmp_imm(IntCC::NotEqual, out_act, 0);
    let write_action = b.create_block();
    let finish_ok = b.create_block();
    b.ins().brif(has_act, write_action, &[], finish_ok, &[]);

    b.switch_to_block(write_action);
    let slot_bytes4 = b.ins().ishl_imm(slot, 2);
    let act_ptr = b.ins().iadd(out_act, slot_bytes4);
    b.ins().store(flags, action, act_ptr, 0);
    b.ins().jump(finish_ok, &[]);

    b.switch_to_block(finish_ok);
    let ec1 = b.ins().iadd_imm(ec, 1);
    b.ins().store(flags, ec1, probe, OFF_EMITTED_COUNT);
    let ok = b.ins().iconst(I32, OK);
    b.ins().return_(&[ok]);

    b.switch_to_block(overflow_cold);
    b.ins().brif(is_dedup, save_cand_fp, &[], cold_emit, &[]);

    b.switch_to_block(save_cand_fp);
    b.ins().store(flags, fp, probe, OFF_CANDIDATE_FP);
    let one_cand = b.ins().iconst(I32, 1);
    b.ins().istore8(flags, one_cand, probe, OFF_HAS_CANDIDATE_FP);
    b.ins().jump(cold_emit, &[]);
}

/// Copy `words` (`> 0`) `u64` words from `s1` into disjoint slab slot `dst`.
fn emit_slab_copy(
    b: &mut FunctionBuilder,
    flags: MemFlags,
    dst: Value,
    s1: Value,
    words: usize,
    rt_memmove_sig: &cranelift_codegen::ir::Signature,
) {
    if words <= INLINE_WORDS {
        for i in 0..words {
            let off = (i * 8) as i32;
            let w = b.ins().load(I64, flags, s1, off);
            b.ins().store(flags, w, dst, off);
        }
    } else if words <= VECTOR_COPY_WORDS {
        let vf = MemFlags::new().with_notrap();
        for i in 0..words / 2 {
            let off = (i * 16) as i32;
            let v = b.ins().load(types::I64X2, vf, s1, off);
            b.ins().store(vf, v, dst, off);
        }
        if words % 2 == 1 {
            let off = ((words - 1) * 8) as i32;
            let w = b.ins().load(I64, flags, s1, off);
            b.ins().store(flags, w, dst, off);
        }
    } else {
        let sig = b.import_signature(rt_memmove_sig.clone());
        let fn_addr = b.ins().iconst(I64, rt::memmove as *const u8 as usize as i64);
        let bytes = b.ins().iconst(I64, (words * 8) as i64);
        let _ = b.ins().call_indirect(sig, fn_addr, &[dst, s1, bytes]);
    }
}

/// `tlx_fp_words(s, n)` (tlx_abi.h), unrolled for a fixed `n`.
pub(in crate::jit) fn fp_words_ir(b: &mut FunctionBuilder, s: Value, n: usize) -> Value {
    const K: i64 = 0x9e3779b97f4a7c15u64 as i64;
    fn mix(b: &mut FunctionBuilder, x: Value) -> Value {
        let t = b.ins().ushr_imm(x, 30);
        let x = b.ins().bxor(x, t);
        let x = b.ins().imul_imm(x, 0xbf58476d1ce4e5b9u64 as i64);
        let t = b.ins().ushr_imm(x, 27);
        let x = b.ins().bxor(x, t);
        let x = b.ins().imul_imm(x, 0x94d049bb133111ebu64 as i64);
        let t = b.ins().ushr_imm(x, 31);
        b.ins().bxor(x, t)
    }
    // h' = mix(h ^ w) + K * (i + 1)
    fn step(b: &mut FunctionBuilder, h: Value, w: Value, i: usize) -> Value {
        let x = b.ins().bxor(h, w);
        let m = mix(b, x);
        b.ins().iadd_imm(m, K.wrapping_mul(i as i64 + 1))
    }
    let load = |b: &mut FunctionBuilder, i: usize| b.ins().load(I64, MemFlags::trusted(), s, (i * 8) as i32);
    let mut h = b.ins().iconst(I64, K ^ n as i64);
    if n <= 8 {
        for i in 0..n {
            let w = load(b, i);
            h = step(b, h, w, i);
        }
        return mix(b, h);
    }
    let mut l: Vec<Value> = (0..8).map(|j| b.ins().iadd_imm(h, j as i64)).collect();
    for i in 0..n {
        let w = load(b, i);
        l[i & 7] = step(b, l[i & 7], w, i);
    }
    for (j, x) in l.into_iter().enumerate() {
        h = step(b, h, x, j);
    }
    mix(b, h)
}
