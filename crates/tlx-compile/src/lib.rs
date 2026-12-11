//! tlx-compile: lowering HIR to the typed IR, the IR interpreter, C code
//! generation and the compiled `Model`s (design.md §6).

pub(crate) mod binding;
pub mod cgen;
pub mod coverage;
pub mod enc;
pub(crate) mod encoded_order;
pub mod exec;
pub mod inplace;
pub mod ir;
pub mod ir_fmt;
#[cfg(feature = "jit")]
pub mod jit;
pub mod lower;
pub mod native_plan;
pub(crate) mod paranoid;
pub(crate) mod rankmask;
pub mod settings;
pub mod types;
pub mod verify;

/// Hard stack-frame byte ceiling for one native C or Cranelift JIT entry
/// function (`init_fn`, `act_i`, `inv_i`, `aprop_i`, and JIT action dispatchers).
/// Sized well below macOS 512 KiB and Linux 2 MiB worker stacks (`ARCH-07`).
pub const MAX_NATIVE_STACK_BYTES: usize = 64 * 1024;

/// Tighter per-frame byte ceiling for potentially recursive compiled helper
/// functions (`fn_i`) in both C and Cranelift JIT backends.
pub const MAX_NATIVE_FN_STACK_BYTES: usize = 4 * 1024;

/// Maximum cumulative stack-frame bytes summed across `static inline` action or
/// invariant helpers in generated C, preventing `cc -O2` from summing large
/// frames inside `tlx_next_all` / `tlx_inv_all`.
pub const MAX_INLINE_STACK_BYTES: usize = 16 * 1024;

const _: () = assert!(MAX_NATIVE_FN_STACK_BYTES <= MAX_NATIVE_STACK_BYTES);
const _: () = assert!(MAX_INLINE_STACK_BYTES <= MAX_NATIVE_STACK_BYTES);
