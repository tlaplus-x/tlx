//! Cranelift IR twin of `tlx_fp_words` (`tlx_abi.h`), used by `emit_slab`
//! for inline state hashing (`words <= 8`) and cross-checked against C in tests.

use cranelift_codegen::ir::{InstBuilder, MemFlags, Value};
use cranelift_frontend::FunctionBuilder;

use super::super::I64;

/// `tlx_fp_words(s, n)` (tlx_abi.h), unrolled for a fixed `n`.
pub(in crate::jit) fn fp_words_ir(b: &mut FunctionBuilder, s: Value, n: usize) -> Value {
    const K0: i64 = 0x2d358dccaa6c78a5u64 as i64;
    const K1: i64 = 0x8bb84b93962eacc9u64 as i64;
    const K2: i64 = 0x4b33a62ed433d4a3u64 as i64;
    const K3: i64 = 0x4d5a2da51de1aa47u64 as i64;
    const K4: i64 = 0xa0761d6478bd642fu64 as i64;
    const K5: i64 = 0xe7037ed1a0b428dbu64 as i64;

    fn wymix(b: &mut FunctionBuilder, x: Value, y: Value) -> Value {
        let lo = b.ins().imul(x, y);
        let hi = b.ins().umulhi(x, y);
        b.ins().bxor(lo, hi)
    }

    fn xor_k(b: &mut FunctionBuilder, x: Value, k: i64) -> Value {
        let c = b.ins().iconst(I64, k);
        b.ins().bxor(x, c)
    }

    fn wymix_k(b: &mut FunctionBuilder, x: Value, k: i64) -> Value {
        let y = b.ins().iconst(I64, k);
        wymix(b, x, y)
    }

    let load = |b: &mut FunctionBuilder, i: usize| b.ins().load(I64, MemFlags::trusted(), s, (i * 8) as i32);
    let mix_word = |b: &mut FunctionBuilder, i: usize, salt: i64, mul: i64| {
        let w = load(b, i);
        let x = xor_k(b, w, salt);
        wymix_k(b, x, mul)
    };
    let n64 = n as i64;
    let mut h0 = b.ins().iconst(I64, K4 ^ n64);
    if n <= 4 {
        let m = match n {
            0 => b.ins().iconst(I64, K0),
            1 => mix_word(b, 0, K0, K1),
            2 => {
                let m0 = mix_word(b, 0, K0, K1);
                let m1 = mix_word(b, 1, K2, K3);
                b.ins().bxor(m0, m1)
            }
            3 => {
                let m0 = mix_word(b, 0, K0, K1);
                let m1 = mix_word(b, 1, K2, K3);
                let m2 = mix_word(b, 2, K4, K5);
                let t = b.ins().bxor(m0, m1);
                b.ins().bxor(t, m2)
            }
            4 => {
                let m0 = mix_word(b, 0, K0, K1);
                let m1 = mix_word(b, 1, K2, K3);
                let m2 = mix_word(b, 2, K4, K5);
                let m3 = mix_word(b, 3, K1, K2);
                let t0 = b.ins().bxor(m0, m1);
                let t1 = b.ins().bxor(m2, m3);
                b.ins().bxor(t0, t1)
            }
            _ => unreachable!(),
        };
        let x = b.ins().bxor(m, h0);
        return wymix_k(b, x, K5 ^ n64);
    }

    let mut h1 = b.ins().iconst(I64, K5 ^ n64);
    let mut h2 = b.ins().iconst(I64, K0 ^ n64);
    let mut h3 = b.ins().iconst(I64, K1 ^ n64);
    let mut i = 0;
    while i + 4 <= n {
        let w0 = load(b, i);
        let x0 = b.ins().bxor(w0, h0);
        h0 = wymix_k(b, x0, K0);
        let w1 = load(b, i + 1);
        let x1 = b.ins().bxor(w1, h1);
        h1 = wymix_k(b, x1, K1);
        let w2 = load(b, i + 2);
        let x2 = b.ins().bxor(w2, h2);
        h2 = wymix_k(b, x2, K2);
        let w3 = load(b, i + 3);
        let x3 = b.ins().bxor(w3, h3);
        h3 = wymix_k(b, x3, K3);
        i += 4;
    }
    if i < n {
        let w0 = load(b, i);
        let x0 = b.ins().bxor(w0, h0);
        h0 = wymix_k(b, x0, K0);
        i += 1;
    }
    if i < n {
        let w1 = load(b, i);
        let x1 = b.ins().bxor(w1, h1);
        h1 = wymix_k(b, x1, K1);
        i += 1;
    }
    if i < n {
        let w2 = load(b, i);
        let x2 = b.ins().bxor(w2, h2);
        h2 = wymix_k(b, x2, K2);
    }
    let t0 = xor_k(b, h0, K4);
    let a0 = wymix_k(b, t0, K5);
    let t1 = xor_k(b, h1, K5);
    let a1 = wymix_k(b, t1, K0);
    let a = b.ins().bxor(a0, a1);
    let t2 = xor_k(b, h2, K0);
    let b0 = wymix_k(b, t2, K1);
    let t3 = xor_k(b, h3, K1);
    let b1 = wymix_k(b, t3, K2);
    let bv = b.ins().bxor(b0, b1);
    let ab = b.ins().bxor(a, bv);
    let x = xor_k(b, ab, n64);
    wymix_k(b, x, K3)
}
