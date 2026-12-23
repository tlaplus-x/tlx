//! ABI entry-point dispatchers for Cranelift JIT libraries (`tlx_init`,
//! `tlx_next`, `tlx_next_all`, `tlx_invariant`, `tlx_inv_all`,
//! `tlx_action_property`).
//!
//! Mirrors `cgen`'s dispatch strategy (`ARCH-07`, `ARCH-08`):
//! - 1:1 unparameterized families up to `INLINE_MAX_FNS`: direct `Switch` and
//!   unrolled direct calls;
//! - 1:1 unparameterized families above `INLINE_MAX_FNS`: read-only dense
//!   function-pointer tables (`tlx_act_table`, `tlx_inv_table`,
//!   `tlx_aprop_table`) and O(1)-block loops;
//! - Parameterized action templates: compact `tlx_act_tpls[K]` function table,
//!   `tlx_act_map[N]` `(tpl, param_offset)` table, and `tlx_act_params` word
//!   pool so `N = 40,000` constant-`\E` actions compile `K = 1` template.

use cranelift_codegen::ir::condcodes::IntCC;
use cranelift_codegen::ir::{
    types, AbiParam, Block, InstBuilder, MemFlags, SigRef, Signature, StackSlotData, StackSlotKind, UserFuncName, Value,
};
use cranelift_codegen::Context;
use cranelift_frontend::{FunctionBuilder, FunctionBuilderContext, Switch};
use cranelift_jit::JITModule;
use cranelift_module::{DataDescription, DataId, FuncId, Linkage, Module};
use tlx_native::native::UNSUPPORTED;

use super::gen::{self, Kind};
use super::{AbiEntryIds, Cx, I32, I64};
use crate::ir::{ActionDispatch, NO_TEMPLATE};
use crate::native_plan::NativeSet;

/// Action dispatch mode selected for `tlx_next` / `tlx_next_all`.
#[derive(Clone, Copy)]
enum ActionDispatchTables {
    /// 1:1 unparameterized inline switch / unrolled calls (`N <= INLINE_MAX_FNS`).
    Inline,
    /// 1:1 unparameterized dense function-pointer table (`N > INLINE_MAX_FNS`).
    FlatTable { table_id: DataId, n: u32 },
    /// Parameterized template dispatch (`K` templates, `N` logical actions).
    Templates { tpls_id: DataId, map_id: DataId, params_id: DataId, n_logical: u32, n_tpls: u32 },
}

impl<'t> Cx<'t> {
    /// Emit the ABI entry points (`tlx_init`, `tlx_next`, `tlx_next_all`,
    /// `tlx_invariant`, `tlx_inv_all`, `tlx_action_property`).
    #[allow(clippy::too_many_arguments)]
    pub(super) fn define_abi_entries(
        &mut self,
        ctx: &mut Context,
        fbc: &mut FunctionBuilderContext,
        verified: &crate::verify::Program<'_>,
        init_id: FuncId,
        tpl_ids: &[FuncId],
        tpl_native: &[bool],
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
        let act_tables = if act_layout.is_some() {
            if verified.uses_action_dispatch() {
                let d = verified.dispatch().expect("uses_action_dispatch implies dispatch");
                declare_template_tables(&mut self.module, d, tpl_ids, tpl_native)?
            } else if tpl_ids.len() > crate::cgen::INLINE_MAX_FNS {
                let (table_id, n) = declare_fn_table(&mut self.module, "tlx_act_table", tpl_ids, &native.actions)?;
                ActionDispatchTables::FlatTable { table_id, n }
            } else {
                ActionDispatchTables::Inline
            }
        } else {
            ActionDispatchTables::Inline
        };
        let act_sig = Kind::Action.signature(self);
        let next = self.dispatch_actions(
            ctx,
            fbc,
            "tlx_next",
            sig(self, &[ptr, ptr, ptr, I32], I32),
            act_sig.clone(),
            tpl_ids,
            &native.actions,
            act_layout.as_ref(),
            act_tables,
            code_bytes,
        )?;
        let next_all = self.dispatch_next_all(
            ctx,
            fbc,
            "tlx_next_all",
            sig(self, &[ptr, ptr, ptr, I32, ptr], I32),
            act_sig,
            tpl_ids,
            &native.actions,
            act_layout.as_ref(),
            act_tables,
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
    /// here and passes `(h, cx, s0, s1, sel, params_ptr)` to the target action
    /// template, keeping `act_k` independent of total state width `words` so
    /// unchanged templates hit `JitCache` across layout-miss restarts.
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
        tables: ActionDispatchTables,
        code_bytes: &mut usize,
    ) -> Result<FuncId, String> {
        self.define_raw(ctx, fbc, name, sig, code_bytes, |module, b, params| match layout {
            Some((bytes, bw_offs)) => {
                let sel = params[3];
                let ss = b.create_sized_stack_slot(StackSlotData::new(StackSlotKind::ExplicitSlot, *bytes, 3));
                let s1 = b.ins().stack_addr(I64, ss, 0);
                let null_params = b.ins().iconst(I64, 0);
                let args = [params[0], params[1], params[2], s1, sel, null_params];
                match tables {
                    ActionDispatchTables::Templates { tpls_id, map_id, params_id, n_logical, n_tpls } => {
                        emit_template_next_dispatch(
                            module,
                            b,
                            [params[0], params[1], params[2], s1],
                            sel,
                            bw_offs,
                            callee_sig,
                            tpls_id,
                            map_id,
                            params_id,
                            n_logical,
                            n_tpls,
                        );
                    }
                    ActionDispatchTables::FlatTable { table_id, n } => {
                        emit_native_table_dispatch(module, b, sel, table_id, n, callee_sig, |b, sig_ref, fn_ptr| {
                            zero_bit_words(b, s1, bw_offs);
                            let call = b.ins().call_indirect(sig_ref, fn_ptr, &args);
                            normalize_action_rc(b, b.inst_results(call)[0])
                        });
                    }
                    ActionDispatchTables::Inline => {
                        zero_bit_words(b, s1, bw_offs);
                        emit_native_switch(module, b, sel, targets, native, |module, b, t| {
                            let callee = module.declare_func_in_func(t, b.func);
                            let call = b.ins().call(callee, &args);
                            normalize_action_rc(b, b.inst_results(call)[0])
                        });
                    }
                }
            }
            None => {
                let u = b.ins().iconst(I32, UNSUPPORTED as i64);
                b.ins().return_(&[u]);
            }
        })
    }

    /// `tlx_next_all(h, cx, s0, prio_count, failed_action_out)`: runs all
    /// logical actions `0..native.len()` in order using a single shared stack
    /// `s1`, stopping early if action `i < prio_count` emitted a state or if
    /// any action fails / returns `STOP` / is not native.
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
        tables: ActionDispatchTables,
        code_bytes: &mut usize,
    ) -> Result<FuncId, String> {
        self.define_raw(ctx, fbc, name, sig, code_bytes, |module, b, params| {
            if native.is_empty() {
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
            match tables {
                ActionDispatchTables::Templates { tpls_id, map_id, params_id, n_logical, n_tpls } => {
                    emit_template_next_all_loop(module, b, tpls_id, map_id, params_id, n_logical, n_tpls, callee_sig, env);
                }
                ActionDispatchTables::FlatTable { table_id, n } => {
                    emit_next_all_table_loop(module, b, table_id, n, callee_sig, env);
                }
                ActionDispatchTables::Inline => {
                    emit_next_all_inline(module, b, targets, native, env);
                }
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

/// Declare and define the three read-only data objects backing parameterized
/// template dispatch: `tlx_act_tpls[K]`, `tlx_act_map[N]`, and `tlx_act_params`.
fn declare_template_tables(
    module: &mut JITModule,
    dispatch: &ActionDispatch,
    tpl_ids: &[FuncId],
    tpl_native: &[bool],
) -> Result<ActionDispatchTables, String> {
    let (tpls_id, n_tpls) = declare_fn_table(module, "tlx_act_tpls", tpl_ids, tpl_native)?;
    let n_logical = u32::try_from(dispatch.entries.len()).map_err(|_| "logical action count exceeds u32::MAX".to_string())?;
    let map_bytes_len = dispatch.entries.len().checked_mul(8).ok_or_else(|| "action dispatch map byte size overflow".to_string())?;
    let mut map_bytes = Vec::with_capacity(map_bytes_len.max(8));
    for entry in &dispatch.entries {
        let (tpl, off) = match *entry {
            Some((t, po)) if tpl_native[t as usize] => (t, po),
            _ => (NO_TEMPLATE, 0),
        };
        map_bytes.extend_from_slice(&tpl.to_ne_bytes());
        map_bytes.extend_from_slice(&off.to_ne_bytes());
    }
    if map_bytes.is_empty() {
        map_bytes.resize(8, 0);
    }
    let map_id = module.declare_data("tlx_act_map", Linkage::Local, false, false).map_err(|e| e.to_string())?;
    let mut dd_map = DataDescription::new();
    dd_map.define(map_bytes.into_boxed_slice());
    dd_map.set_align(8);
    module.define_data(map_id, &dd_map).map_err(|e| e.to_string())?;

    let param_words = &dispatch.param_words;
    let params_bytes_len =
        param_words.len().max(1).checked_mul(8).ok_or_else(|| "action parameter buffer byte size overflow".to_string())?;
    let mut params_bytes = Vec::with_capacity(params_bytes_len);
    if param_words.is_empty() {
        params_bytes.extend_from_slice(&0u64.to_ne_bytes());
    } else {
        for &w in param_words {
            params_bytes.extend_from_slice(&w.to_ne_bytes());
        }
    }
    let params_id = module.declare_data("tlx_act_params", Linkage::Local, false, false).map_err(|e| e.to_string())?;
    let mut dd_params = DataDescription::new();
    dd_params.define(params_bytes.into_boxed_slice());
    dd_params.set_align(8);
    module.define_data(params_id, &dd_params).map_err(|e| e.to_string())?;

    Ok(ActionDispatchTables::Templates { tpls_id, map_id, params_id, n_logical, n_tpls })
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
    dd.define_zeroinit(total_bytes.max(ptr_bytes));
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

fn load_map_slot(b: &mut FunctionBuilder, map_base: Value, idx: Value) -> (Value, Value) {
    let idx_u64 = b.ins().uextend(I64, idx);
    let byte_off = b.ins().imul_imm(idx_u64, 8);
    let slot_addr = b.ins().iadd(map_base, byte_off);
    let flags = MemFlags::trusted().with_readonly();
    let tpl = b.ins().load(I32, flags, slot_addr, 0);
    let off = b.ins().load(I32, flags, slot_addr, 4);
    (tpl, off)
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

/// O(1)-block parameterized template lookup for `tlx_next`.
#[allow(clippy::too_many_arguments)]
fn emit_template_next_dispatch(
    module: &mut JITModule,
    b: &mut FunctionBuilder,
    state_args: [Value; 4],
    sel: Value,
    bw_offs: &[i32],
    callee_sig: Signature,
    tpls_id: DataId,
    map_id: DataId,
    params_id: DataId,
    n_logical: u32,
    n_tpls: u32,
) {
    let [h, hcx, s0, s1] = state_args;
    let ptr_bytes = i64::from(module.isa().pointer_bytes());
    let n_v = b.ins().iconst(I32, i64::from(n_logical));
    let oob = b.ins().icmp(IntCC::UnsignedGreaterThanOrEqual, sel, n_v);
    let unsup_blk = b.create_block();
    let map_blk = b.create_block();
    b.ins().brif(oob, unsup_blk, &[], map_blk, &[]);

    b.switch_to_block(map_blk);
    let map_gv = module.declare_data_in_func(map_id, b.func);
    let map_base = b.ins().symbol_value(I64, map_gv);
    let (tpl, param_off) = load_map_slot(b, map_base, sel);
    let k_v = b.ins().iconst(I32, i64::from(n_tpls));
    let bad_tpl = b.ins().icmp(IntCC::UnsignedGreaterThanOrEqual, tpl, k_v);
    let fn_blk = b.create_block();
    b.ins().brif(bad_tpl, unsup_blk, &[], fn_blk, &[]);

    b.switch_to_block(fn_blk);
    let tpls_gv = module.declare_data_in_func(tpls_id, b.func);
    let tpls_base = b.ins().symbol_value(I64, tpls_gv);
    let fn_ptr = load_fn_ptr_slot(b, tpls_base, tpl, ptr_bytes);
    let is_null = b.ins().icmp_imm(IntCC::Equal, fn_ptr, 0);
    let call_blk = b.create_block();
    b.ins().brif(is_null, unsup_blk, &[], call_blk, &[]);

    b.switch_to_block(call_blk);
    let params_gv = module.declare_data_in_func(params_id, b.func);
    let params_base = b.ins().symbol_value(I64, params_gv);
    let off_u64 = b.ins().uextend(I64, param_off);
    let off_bytes = b.ins().imul_imm(off_u64, 8);
    let param_ptr = b.ins().iadd(params_base, off_bytes);
    zero_bit_words(b, s1, bw_offs);
    let sig_ref = b.import_signature(callee_sig);
    let call = b.ins().call_indirect(sig_ref, fn_ptr, &[h, hcx, s0, s1, sel, param_ptr]);
    let out = normalize_action_rc(b, b.inst_results(call)[0]);
    b.ins().return_(&[out]);

    b.switch_to_block(unsup_blk);
    let u = b.ins().iconst(I32, UNSUPPORTED as i64);
    b.ins().return_(&[u]);
}

/// Unrolled `tlx_next_all` loop body for `targets.len() <= INLINE_MAX_FNS`.
fn emit_next_all_inline(module: &mut JITModule, b: &mut FunctionBuilder, targets: &[FuncId], native: &[bool], env: NextAllEnv<'_>) {
    let [h, hcx, s0, s1] = env.state_args;
    let null_params = b.ins().iconst(I64, 0);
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
        let call = b.ins().call(callee, &[h, hcx, s0, s1, idx_v, null_params]);
        let r = b.inst_results(call)[0];
        let next_blk = b.create_block();
        emit_next_all_check(b, idx_v, r, env.prio, env.blocks, next_blk);
        b.switch_to_block(next_blk);
    }
    if !terminated {
        b.ins().jump(env.blocks.ok, &[]);
    }
}

/// O(1)-block table-driven `tlx_next_all` loop body for unparameterized
/// families above `INLINE_MAX_FNS`.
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
    let null_params = b.ins().iconst(I64, 0);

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
    let call = b.ins().call_indirect(sig_ref, fn_ptr, &[h, hcx, s0, s1, idx, null_params]);
    let r = b.inst_results(call)[0];
    let step_blk = b.create_block();
    emit_next_all_check(b, idx, r, env.prio, env.blocks, step_blk);

    b.switch_to_block(step_blk);
    let next_idx = b.ins().iadd_imm(idx, 1);
    b.ins().jump(loop_hdr, &[next_idx.into()]);
}

/// O(1)-block parameterized template `tlx_next_all` loop body.
#[allow(clippy::too_many_arguments)]
fn emit_template_next_all_loop(
    module: &mut JITModule,
    b: &mut FunctionBuilder,
    tpls_id: DataId,
    map_id: DataId,
    params_id: DataId,
    n_logical: u32,
    n_tpls: u32,
    callee_sig: Signature,
    env: NextAllEnv<'_>,
) {
    let [h, hcx, s0, s1] = env.state_args;
    let ptr_bytes = i64::from(module.isa().pointer_bytes());
    let tpls_gv = module.declare_data_in_func(tpls_id, b.func);
    let tpls_base = b.ins().symbol_value(I64, tpls_gv);
    let map_gv = module.declare_data_in_func(map_id, b.func);
    let map_base = b.ins().symbol_value(I64, map_gv);
    let params_gv = module.declare_data_in_func(params_id, b.func);
    let params_base = b.ins().symbol_value(I64, params_gv);
    let sig_ref = b.import_signature(callee_sig);
    let n_v = b.ins().iconst(I32, i64::from(n_logical));
    let k_v = b.ins().iconst(I32, i64::from(n_tpls));

    let loop_hdr = b.create_block();
    b.append_block_param(loop_hdr, I32);
    let zero_i = b.ins().iconst(I32, 0);
    b.ins().jump(loop_hdr, &[zero_i.into()]);

    b.switch_to_block(loop_hdr);
    let idx = b.block_params(loop_hdr)[0];
    let done = b.ins().icmp(IntCC::UnsignedGreaterThanOrEqual, idx, n_v);
    let map_blk = b.create_block();
    b.ins().brif(done, env.blocks.ok, &[], map_blk, &[]);

    b.switch_to_block(map_blk);
    let (tpl, param_off) = load_map_slot(b, map_base, idx);
    let bad_tpl = b.ins().icmp(IntCC::UnsignedGreaterThanOrEqual, tpl, k_v);
    let unsup = b.ins().iconst(I32, UNSUPPORTED as i64);
    let fn_blk = b.create_block();
    b.ins().brif(bad_tpl, env.blocks.failed, &[idx.into(), unsup.into()], fn_blk, &[]);

    b.switch_to_block(fn_blk);
    let fn_ptr = load_fn_ptr_slot(b, tpls_base, tpl, ptr_bytes);
    let is_null = b.ins().icmp_imm(IntCC::Equal, fn_ptr, 0);
    let call_blk = b.create_block();
    b.ins().brif(is_null, env.blocks.failed, &[idx.into(), unsup.into()], call_blk, &[]);

    b.switch_to_block(call_blk);
    let off_u64 = b.ins().uextend(I64, param_off);
    let off_bytes = b.ins().imul_imm(off_u64, 8);
    let param_ptr = b.ins().iadd(params_base, off_bytes);
    zero_bit_words(b, s1, env.bw_offs);
    let call = b.ins().call_indirect(sig_ref, fn_ptr, &[h, hcx, s0, s1, idx, param_ptr]);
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
