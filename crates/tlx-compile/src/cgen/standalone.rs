//! Whole-program standalone C executable generation.
//!
//! Emits a single self-contained C11 translation unit combining the spec's
//! pure-C Init, actions, constraints, invariants, action properties, optional
//! compiled symmetry canonicalization, and the complete multi-threaded BFS
//! engine (`standalone_core.h` + `standalone_main.h`). Compiled without
//! `-fPIC` or `-shared` into a native executable so the C compiler optimizes
//! and inlines across the entire search loop with zero FFI boundary.

use std::fmt::Write;

use tlx_layout::layout::{bitset_universe, words as shape_words};
use tlx_layout::pack::FieldLoc;
use tlx_layout::{Layout, Shape};

use super::{CGen, INLINE_MAX_FNS, INLINE_MAX_ONE_BYTES, INLINE_MAX_TOTAL_BYTES, RUNTIME, UNSUPPORTED};
use crate::enc::mixed::RegionCtx;

const STANDALONE_CORE: &str = include_str!("standalone_core.h");
const STANDALONE_MAIN: &str = include_str!("standalone_main.h");

/// Spec-level metadata needed to specialize the standalone C BFS engine.
pub struct StandaloneSpec {
    pub n_user_invs: usize,
    pub constraint_at: usize,
    pub n_constraints: usize,
    pub n_user_aprops: usize,
    pub action_constraint_at: usize,
    pub n_aconstraints: usize,
    pub prio_count: usize,
    pub pure_invariants: bool,
    /// Optional C definition of `tlx_state_fp(const uint64_t *s)` (when
    /// `fp_fallible` is `false`) or `tlx_state_fp_checked(const uint64_t *s,
    /// uint64_t *fp_out)` (when `fp_fallible` is `true`). When `None`, uses
    /// `tlx_fp_words(s, TLX_WORDS)`.
    pub symmetry_fp_c: Option<String>,
    pub fp_fallible: bool,
    /// True when parallel multi-worker BFS must select the BFS-first
    /// representative per fingerprint class (uncertified `VIEW` / `SYMMETRY`).
    pub rep_order: bool,
}

/// Generate standalone C definitions for a pure-C `CompiledView` (`tlx_view_eval`).
pub(crate) fn generate_compiled_view_c(
    typing: &crate::types::Typing,
    action: &crate::ir::ActionFn,
    base_words: usize,
    view_words: usize,
) -> Option<String> {
    let act = Some(action.clone());
    let verified = crate::verify::enforce(crate::verify::Program::view(typing, std::slice::from_ref(&act))).ok()?;
    let mut g = CGen::new(&verified);
    g.sym_prefix = "v_";
    g.action_id = None;
    g.emit_fn = Some("tlx_view_emit");
    let helper_funcs = g.functions();
    let body = g.action(action, RegionCtx::Action).ok()?;
    if g.regions.len() > 0 || body.contains("return TLX_UNSUPPORTED;") {
        return None;
    }
    let ext_storage = typing.layout.words.max(1);
    let mut out = String::with_capacity(g.statics.len() + helper_funcs.len() + body.len() + 512);
    out.push_str(&g.statics);
    out.push_str(&helper_funcs);
    writeln!(out, "typedef struct {{ uint64_t *out; int emitted; }} tlx_view_ctx;").unwrap();
    writeln!(
        out,
        "static inline int tlx_view_emit(tlx_view_ctx *w_, const uint64_t *s1) {{\n  if ({view_words}u > 0u) memcpy(w_->out, s1 + {base_words}u, {view_words}u * 8u);\n  w_->emitted = 1;\n  return 0;\n}}"
    )
    .unwrap();
    writeln!(
        out,
        "static int tlx_view_eval(const uint64_t *s0, uint64_t *view_out) {{\n  uint64_t s1[{ext_storage}];\n  memset(s1, 0, sizeof s1);\n  tlx_view_ctx vc_ = {{ view_out, 0 }};\n  tlx_view_ctx *w_ = &vc_;\n  (void)w_;\n{body}  return vc_.emitted == 1 ? TLX_OK : TLX_ERR;\n}}\n"
    )
    .unwrap();
    Some(out)
}

/// If every state fits strictly inside `1..=28` bits of a single `uint64_t`
/// word, return that exact bit width for direct-bitset visited tracking; else 0.
fn direct_bitset_bits(layout: &Layout) -> u32 {
    if layout.words != 1 {
        return 0;
    }
    let mut max_bit = 0u32;
    for (i, shape) in layout.vars.iter().enumerate() {
        if shape_words(shape) == 0 {
            continue;
        }
        match layout.var_loc(i) {
            FieldLoc::Bits(pos) => {
                if pos.word != 0 {
                    return 0;
                }
                max_bit = max_bit.max(pos.shift as u32 + pos.bits as u32);
            }
            FieldLoc::Words(w) => {
                if w != 0 {
                    return 0;
                }
                let bits = match shape {
                    Shape::Bool => 1u32,
                    Shape::Int { lo, hi } => {
                        let span = (*hi as i128 - *lo as i128) as u128;
                        if span == 0 {
                            1
                        } else {
                            128 - span.leading_zeros()
                        }
                    }
                    Shape::Atom(u) => {
                        let span = u.len().saturating_sub(1) as u64;
                        if span == 0 {
                            1
                        } else {
                            64 - span.leading_zeros()
                        }
                    }
                    Shape::Set { elem, .. } => match bitset_universe(elem) {
                        Some(u) if u <= 28 => u as u32,
                        _ => return 0,
                    },
                    _ => return 0,
                };
                max_bit = max_bit.max(bits);
            }
        }
    }
    if (1..=28).contains(&max_bit) {
        max_bit
    } else {
        0
    }
}

/// Generate a complete standalone C11 executable source for `verified`, or
/// return `None` if any required action or predicate is not pure C.
pub fn generate(verified: &crate::verify::Program<'_>, spec: &StandaloneSpec) -> Option<String> {
    let mut g = CGen::new(verified);
    let init = verified.init()?;
    let actions = verified.actions();
    let invariants = verified.predicates();
    let aprops = verified.transitions();
    if actions.is_empty() {
        return None;
    }

    let words = g.ty.layout.words;
    let helper_funcs = g.functions();

    // Generate all required state predicates (user invariants + constraints).
    let mut inv_defs = String::new();
    let mut inv_bodies: Vec<(usize, String)> = Vec::new();
    let mut inv_total_bytes = 0usize;
    let needed_invs = (0..spec.n_user_invs).chain(spec.constraint_at..spec.constraint_at + spec.n_constraints);
    for i in needed_invs {
        let p = invariants.get(i)?;
        let body = g.pred(p, RegionCtx::StatePred).ok()?;
        if body.contains("return TLX_UNSUPPORTED;") {
            return None;
        }
        inv_total_bytes += body.len();
        inv_bodies.push((i, body));
    }
    let inline_invs = inv_bodies.len() <= INLINE_MAX_FNS && inv_total_bytes <= INLINE_MAX_TOTAL_BYTES;
    for (i, body) in &inv_bodies {
        let qual = if inline_invs && body.len() <= INLINE_MAX_ONE_BYTES { "static inline" } else { "static" };
        writeln!(inv_defs, "{qual} int inv_{i}(const uint64_t *s0) {{\n  const uint64_t *s1 = 0; (void)s1;\n{body}}}\n").unwrap();
    }

    // Generate all required transition predicates (action properties + action constraints).
    let mut aprop_defs = String::new();
    let mut aprop_bodies: Vec<(usize, String)> = Vec::new();
    let mut aprop_total_bytes = 0usize;
    let needed_aprops = (0..spec.n_user_aprops).chain(spec.action_constraint_at..spec.action_constraint_at + spec.n_aconstraints);
    for i in needed_aprops {
        let p = aprops.get(i)?;
        let body = g.pred(p, RegionCtx::TransPred).ok()?;
        if body.contains("return TLX_UNSUPPORTED;") {
            return None;
        }
        aprop_total_bytes += body.len();
        aprop_bodies.push((i, body));
    }
    let inline_aprops = aprop_bodies.len() <= INLINE_MAX_FNS && aprop_total_bytes <= INLINE_MAX_TOTAL_BYTES;
    for (i, body) in &aprop_bodies {
        let qual = if inline_aprops && body.len() <= INLINE_MAX_ONE_BYTES { "static inline" } else { "static" };
        writeln!(aprop_defs, "{qual} int aprop_{i}(const uint64_t *s0, const uint64_t *s1) {{\n{body}}}\n").unwrap();
    }

    // Generate Init.
    g.action_id = None;
    g.emit_fn = Some("tlx_init_emit");
    let init_body = g.action(init, RegionCtx::Init).ok()?;

    // Generate all actions. Every action emits directly into the prefetch ring
    // with zero staging copy; any violation detected mid-action is deferred
    // until the action finishes so TLX_ERR/TLX_MISS still takes precedence.
    let mut act_bodies: Vec<String> = Vec::with_capacity(actions.len());
    let mut act_total_bytes = 0usize;
    g.emit_fn = Some("tlx_emit_direct");
    for (i, a) in actions.iter().enumerate() {
        g.action_id = Some(i as u32);
        let f = a.as_ref()?;
        let body = g.action(f, RegionCtx::Action).ok()?;
        act_total_bytes += body.len();
        act_bodies.push(body);
    }
    g.action_id = None;
    g.emit_fn = None;

    // Double-check no host callbacks leaked into pure standalone C.
    if g.regions.len() > 0 {
        return None;
    }

    let has_sym = spec.symmetry_fp_c.is_some();
    let bitset_bits = if has_sym || spec.rep_order { 0 } else { direct_bitset_bits(&g.ty.layout) };

    let mut src = String::with_capacity(64 * 1024 + act_total_bytes + inv_total_bytes);
    src.push_str("#define _GNU_SOURCE\n");
    src.push_str("#include <inttypes.h>\n#include <pthread.h>\n#include <stdbool.h>\n#include <stddef.h>\n");
    src.push_str("#include <stdint.h>\n#include <stdio.h>\n#include <stdlib.h>\n#include <string.h>\n");
    src.push_str("#include <sys/mman.h>\n#include <time.h>\n#include <unistd.h>\n");
    src.push_str("#if defined(__x86_64__) || defined(_M_X64) || defined(__i386__)\n#include <immintrin.h>\n#endif\n\n");
    writeln!(src, "#define TLX_OK 0").unwrap();
    writeln!(src, "#define TLX_STOP 1").unwrap();
    writeln!(src, "#define TLX_ERR (-1)").unwrap();
    writeln!(src, "#define TLX_MISS (-2)").unwrap();
    writeln!(src, "#define TLX_UNSUPPORTED ({UNSUPPORTED})").unwrap();
    writeln!(src, "#define ACT_OK_EMITTED 2").unwrap();
    writeln!(src, "#define TLX_WORDS {words}").unwrap();
    writeln!(src, "#define TLX_WORD_STORAGE {}", words.max(1)).unwrap();
    writeln!(src, "#define TLX_N_ACTIONS {}", actions.len()).unwrap();
    writeln!(src, "#define TLX_N_INVS {}", spec.n_user_invs).unwrap();
    writeln!(src, "#define TLX_N_CONSTRAINTS {}", spec.n_constraints).unwrap();
    writeln!(src, "#define TLX_N_ACONSTRAINTS {}", spec.n_aconstraints).unwrap();
    writeln!(src, "#define TLX_N_APROPS {}", spec.n_user_aprops).unwrap();
    writeln!(src, "#define TLX_PRIO_COUNT {}u", spec.prio_count).unwrap();
    writeln!(src, "#define TLX_DIRECT_BITSET_BITS {bitset_bits}").unwrap();
    writeln!(src, "#define TLX_PURE_INVS {}", spec.pure_invariants as u32).unwrap();
    writeln!(src, "#define TLX_HAS_SYMMETRY {}", has_sym as u32).unwrap();
    writeln!(src, "#define TLX_FP_FALLIBLE {}", spec.fp_fallible as u32).unwrap();
    writeln!(src, "#define TLX_REP_ORDER {}\n", spec.rep_order as u32).unwrap();

    // Runtime helpers & fingerprint function (identical to tlx_abi.h).
    src.push_str(RUNTIME);
    src.push_str(FP_WORDS_C);
    src.push_str(&g.statics);
    src.push_str(&helper_funcs);
    src.push_str(&inv_defs);
    src.push_str(&aprop_defs);

    // State fingerprint function (either direct tlx_fp_words or compiled C symmetry).
    if let Some(sym_c) = &spec.symmetry_fp_c {
        src.push_str(sym_c);
    } else {
        src.push_str("static inline uint64_t tlx_state_fp(const uint64_t *s) { return tlx_fp_words(s, TLX_WORDS); }\n");
    }

    // Inlined predicate wrappers.
    src.push_str("static inline int tlx_check_invs(const uint64_t *s, uint32_t *viol_out) {\n  (void)s; (void)viol_out;\n");
    for i in 0..spec.n_user_invs {
        writeln!(src, "  {{ int r_ = inv_{i}(s); if (__builtin_expect(r_ != 1, 0)) {{ *viol_out = {i}u; return r_; }} }}").unwrap();
    }
    src.push_str("  return 1;\n}\n");

    src.push_str("static inline int tlx_check_constraints(const uint64_t *s) {\n  (void)s;\n");
    for k in 0..spec.n_constraints {
        let i = spec.constraint_at + k;
        writeln!(src, "  {{ int r_ = inv_{i}(s); if (r_ != 1) return r_; }}").unwrap();
    }
    src.push_str("  return 1;\n}\n");

    src.push_str("static inline int tlx_check_aconstraints(const uint64_t *s0, const uint64_t *s1) {\n  (void)s0; (void)s1;\n");
    for k in 0..spec.n_aconstraints {
        let i = spec.action_constraint_at + k;
        writeln!(src, "  {{ int r_ = aprop_{i}(s0, s1); if (r_ != 1) return r_; }}").unwrap();
    }
    src.push_str("  return 1;\n}\n");

    src.push_str("static inline int tlx_check_aprops(const uint64_t *s0, const uint64_t *s1, uint32_t *viol_out) {\n  (void)s0; (void)s1; (void)viol_out;\n");
    for i in 0..spec.n_user_aprops {
        writeln!(src, "  {{ int r_ = aprop_{i}(s0, s1); if (__builtin_expect(r_ != 1, 0)) {{ *viol_out = {i}u; return r_; }} }}").unwrap();
    }
    src.push_str("  return 1;\n}\n\n");

    // Engine core (FpSet, slabs, TraceLog, prefetch ring, emit helpers).
    src.push_str(STANDALONE_CORE);
    src.push('\n');

    // Init function.
    let s1_decl = format!("  uint64_t s1[{}];\n", words.max(1));
    writeln!(src, "static int init_fn(tlx_worker *w_) {{\n{s1_decl}  memset(s1, 0, sizeof s1);\n  const uint64_t *s0 = 0; (void)s0;\n{init_body}  return TLX_OK;\n}}\n").unwrap();

    // Action functions.
    let mut s1_act = s1_decl;
    for &(w, _) in g.ty.layout.bit_words() {
        writeln!(s1_act, "  s1[{w}] = 0;").unwrap();
    }
    let inline_acts = actions.len() <= INLINE_MAX_FNS * 2 && act_total_bytes <= INLINE_MAX_TOTAL_BYTES * 2;
    for (i, body) in act_bodies.iter().enumerate() {
        let qual = if inline_acts && body.len() <= INLINE_MAX_ONE_BYTES { "static inline" } else { "static" };
        writeln!(src, "{qual} int act_{i}(tlx_worker *w_, const uint64_t *s0) {{\n{s1_act}  int emitted_ = 0;\n{body}  return emitted_ ? ACT_OK_EMITTED : TLX_OK;\n}}\n").unwrap();
    }

    // Whole-state fused action expander.
    src.push_str("static inline int tlx_expand_one(tlx_worker *w_, const uint64_t *s0) {\n  int r_;\n  w_->in_action = 1;\n");
    for i in 0..act_bodies.len() {
        writeln!(
            src,
            "  r_ = act_{i}(w_, s0);\n  if (__builtin_expect(r_ < 0, 0)) {{ w_->in_action = 0; w_->pending_viol_status = 0; return r_; }}\n  if (__builtin_expect(w_->pending_viol_status != 0, 0)) {{ w_->in_action = 0; tlx_flush_pending_viol(w_); return TLX_STOP; }}\n  if (__builtin_expect(r_ == TLX_STOP, 0)) {{ w_->in_action = 0; return TLX_STOP; }}\n  if ({i}u < TLX_PRIO_COUNT && r_ == ACT_OK_EMITTED) {{ w_->in_action = 0; return TLX_OK; }}"
        )
        .unwrap();
    }
    src.push_str("  w_->in_action = 0;\n  return TLX_OK;\n}\n\n");

    // Engine main driver.
    src.push_str(STANDALONE_MAIN);
    Some(src)
}

/// Embedded copy of `tlx_mix64` and `tlx_fp_words` matching `tlx_abi.h` bit-for-bit.
const FP_WORDS_C: &str = r#"
static inline uint64_t tlx_mix64(uint64_t x) {
  x ^= x >> 30; x *= 0xbf58476d1ce4e5b9ULL;
  x ^= x >> 27; x *= 0x94d049bb133111ebULL;
  x ^= x >> 31; return x;
}
static inline uint64_t tlx_fp_words(const uint64_t *s, uint32_t n) {
  const uint64_t k = 0x9e3779b97f4a7c15ULL;
  uint64_t h = k ^ (uint64_t)n;
  if (n <= 8) {
    for (uint32_t i = 0; i < n; i++) h = tlx_mix64(h ^ s[i]) + k * (i + 1);
    return tlx_mix64(h);
  }
  uint64_t l[8];
  for (uint32_t j = 0; j < 8; j++) l[j] = h + j;
  for (uint32_t i = 0; i < n; i++) l[i & 7] = tlx_mix64(l[i & 7] ^ s[i]) + k * (i + 1);
  for (uint32_t j = 0; j < 8; j++) h = tlx_mix64(h ^ l[j]) + k * (j + 1);
  return tlx_mix64(h);
}
"#;
