/* tlx C ABI (design.md §6.7, mixed mode: mixed-mode.md §2). Generated model
 * code implements the functions declared at the end; the Rust host provides
 * the callbacks in tlx_host. States are arrays of `words` uint64_t (layout
 * chosen by the compiler). */
#ifndef TLX_ABI_H
#define TLX_ABI_H
#include <stddef.h>
#include <stdint.h>

#define TLX_ABI_VERSION 5u

/* Return codes of generated functions. */
#define TLX_OK 0
#define TLX_STOP 1   /* emit asked to stop */
#define TLX_ERR (-1) /* runtime error reported through host->error */
#define TLX_MISS (-2) /* layout miss reported through host->miss */

typedef struct tlx_ctx tlx_ctx; /* host-owned, per call */

/* Read-only FpSet pre-filter, optional small-orbit C canonicalizer / direct
 * fingerprint callback, and direct output slab header pointed to at offset 0
 * of host `CallCtx` via `tlx_ctx_hdr` (checked by `_Static_assert` here and
 * against Rust `ProbeCtx` / `OrbitCtx` in `tests/native.rs`). When
 * `probe != NULL` and `slab_cap > 0`, generated C/JIT writes emitted states
 * directly into `out_*` (optionally canonicalizing/hashing and probing `FpSet`
 * first when `mode != TLXC_PROBE_NONE`) and calls `h->emit` only on cold slab
 * overflow (`slot == slab_cap`) or when `probe == NULL` / `slab_cap == 0`. */
#define TLXC_PROBE_NONE 0u
#define TLXC_PROBE_RAW64 1u
#define TLXC_PROBE_COMPACT48 2u
#define TLXC_PROBE_CAP 8u
#define TLXC_COMPACT_SLOTS_PER_LINE 10u
#define TLXC_COMPACT_PUBLISHED_BASE 4096u
#define TLXC_ORBIT_MAX_WORDS 8u

typedef struct {
  uint64_t src_mask;
  int8_t shift;
  uint8_t _pad[7];
} tlx_shift_op;

typedef struct {
  uint32_t lut_idx;
  uint8_t src_shift;
  uint8_t mask;
  uint8_t dst_shift;
  uint8_t _pad;
} tlx_byte_lut_op;

typedef struct {
  uint64_t mask;
  uint32_t data_offset;
  uint32_t data_len;
  uint8_t src_shift;
  uint8_t dst_shift;
  uint8_t _pad[6];
} tlx_wide_atom_op;

typedef struct {
  uint64_t fixed_mask;
  uint32_t shifts_off;
  uint32_t lut8s_off;
  uint32_t wide_off;
  uint8_t shifts_len;
  uint8_t lut8s_len;
  uint8_t wide_len;
  uint8_t _pad;
} tlx_word_perm;

typedef struct {
  const uint32_t *word_offsets;
  const tlx_word_perm *word_perms;
  const tlx_shift_op *shifts;
  const tlx_byte_lut_op *lut8s;
  const uint8_t (*lut8_data)[256];
  const tlx_wide_atom_op *wide_ops;
  const uint64_t *wide_data;
  uint32_t num_perms;
  uint32_t num_word_groups;
} tlx_orbit_ctx;

typedef uint64_t (*tlx_fp_fn)(const void *fp_ctx, const uint64_t *state, uint32_t words);

typedef struct {
  const uint8_t *table_ptr;
  uint64_t n;
  uint64_t len;
  uint64_t low_mask;
  uint64_t saved_pending_filtered;
  uint64_t saved_emitted_len;
  uint64_t emitted_count;
  uint64_t pending_filtered;
  uint64_t candidate_fp;
  uint64_t *out_words;
  uint64_t *out_fps;
  uint64_t *out_filtered_before;
  uint32_t *out_actions;
  uint64_t slab_base;
  uint64_t slab_cap;
  uint64_t budget_cap;
  const tlx_orbit_ctx *orbit;
  tlx_fp_fn fp_fn;
  const void *fp_ctx;
  uint32_t q_hi_bits;
  uint32_t last_action;
  uint32_t paused_action;
  uint16_t q_hi_mask;
  uint8_t mode;
  uint8_t has_candidate_fp;
  uint8_t has_paused;
  uint8_t _pad[7];
} tlx_probe_ctx;

typedef struct {
  tlx_probe_ctx *probe; /* offset 0 of host CallCtx; NULL when disabled */
} tlx_ctx_hdr;

typedef struct {
  uint16_t hi[TLXC_COMPACT_SLOTS_PER_LINE];
  uint8_t _pad[4];
  uint32_t lo[TLXC_COMPACT_SLOTS_PER_LINE];
} tlx_compact_line;

_Static_assert(sizeof(tlx_shift_op) == 16 && _Alignof(tlx_shift_op) == 8, "tlx_shift_op layout");
_Static_assert(offsetof(tlx_shift_op, src_mask) == 0, "tlx_shift_op.src_mask offset");
_Static_assert(offsetof(tlx_shift_op, shift) == 8, "tlx_shift_op.shift offset");
_Static_assert(sizeof(tlx_byte_lut_op) == 8 && _Alignof(tlx_byte_lut_op) == 4, "tlx_byte_lut_op layout");
_Static_assert(offsetof(tlx_byte_lut_op, lut_idx) == 0, "tlx_byte_lut_op.lut_idx offset");
_Static_assert(offsetof(tlx_byte_lut_op, src_shift) == 4, "tlx_byte_lut_op.src_shift offset");
_Static_assert(offsetof(tlx_byte_lut_op, mask) == 5, "tlx_byte_lut_op.mask offset");
_Static_assert(offsetof(tlx_byte_lut_op, dst_shift) == 6, "tlx_byte_lut_op.dst_shift offset");
_Static_assert(sizeof(tlx_wide_atom_op) == 24 && _Alignof(tlx_wide_atom_op) == 8, "tlx_wide_atom_op layout");
_Static_assert(offsetof(tlx_wide_atom_op, mask) == 0, "tlx_wide_atom_op.mask offset");
_Static_assert(offsetof(tlx_wide_atom_op, data_offset) == 8, "tlx_wide_atom_op.data_offset offset");
_Static_assert(offsetof(tlx_wide_atom_op, data_len) == 12, "tlx_wide_atom_op.data_len offset");
_Static_assert(offsetof(tlx_wide_atom_op, src_shift) == 16, "tlx_wide_atom_op.src_shift offset");
_Static_assert(offsetof(tlx_wide_atom_op, dst_shift) == 17, "tlx_wide_atom_op.dst_shift offset");
_Static_assert(sizeof(tlx_word_perm) == 24 && _Alignof(tlx_word_perm) == 8, "tlx_word_perm layout");
_Static_assert(offsetof(tlx_word_perm, fixed_mask) == 0, "tlx_word_perm.fixed_mask offset");
_Static_assert(offsetof(tlx_word_perm, shifts_off) == 8, "tlx_word_perm.shifts_off offset");
_Static_assert(offsetof(tlx_word_perm, lut8s_off) == 12, "tlx_word_perm.lut8s_off offset");
_Static_assert(offsetof(tlx_word_perm, wide_off) == 16, "tlx_word_perm.wide_off offset");
_Static_assert(offsetof(tlx_word_perm, shifts_len) == 20, "tlx_word_perm.shifts_len offset");
_Static_assert(offsetof(tlx_word_perm, lut8s_len) == 21, "tlx_word_perm.lut8s_len offset");
_Static_assert(offsetof(tlx_word_perm, wide_len) == 22, "tlx_word_perm.wide_len offset");
_Static_assert(sizeof(tlx_orbit_ctx) == 64 && _Alignof(tlx_orbit_ctx) == 8, "tlx_orbit_ctx layout");
_Static_assert(offsetof(tlx_orbit_ctx, word_offsets) == 0, "tlx_orbit_ctx.word_offsets offset");
_Static_assert(offsetof(tlx_orbit_ctx, word_perms) == 8, "tlx_orbit_ctx.word_perms offset");
_Static_assert(offsetof(tlx_orbit_ctx, shifts) == 16, "tlx_orbit_ctx.shifts offset");
_Static_assert(offsetof(tlx_orbit_ctx, lut8s) == 24, "tlx_orbit_ctx.lut8s offset");
_Static_assert(offsetof(tlx_orbit_ctx, lut8_data) == 32, "tlx_orbit_ctx.lut8_data offset");
_Static_assert(offsetof(tlx_orbit_ctx, wide_ops) == 40, "tlx_orbit_ctx.wide_ops offset");
_Static_assert(offsetof(tlx_orbit_ctx, wide_data) == 48, "tlx_orbit_ctx.wide_data offset");
_Static_assert(offsetof(tlx_orbit_ctx, num_perms) == 56, "tlx_orbit_ctx.num_perms offset");
_Static_assert(offsetof(tlx_orbit_ctx, num_word_groups) == 60, "tlx_orbit_ctx.num_word_groups offset");

_Static_assert(sizeof(tlx_probe_ctx) == 176, "tlx_probe_ctx size");
_Static_assert(_Alignof(tlx_probe_ctx) == 8, "tlx_probe_ctx alignment");
_Static_assert(offsetof(tlx_ctx_hdr, probe) == 0, "tlx_ctx_hdr.probe offset");
_Static_assert(offsetof(tlx_probe_ctx, table_ptr) == 0, "table_ptr offset");
_Static_assert(offsetof(tlx_probe_ctx, n) == 8, "n offset");
_Static_assert(offsetof(tlx_probe_ctx, len) == 16, "len offset");
_Static_assert(offsetof(tlx_probe_ctx, low_mask) == 24, "low_mask offset");
_Static_assert(offsetof(tlx_probe_ctx, saved_pending_filtered) == 32, "saved_pending_filtered offset");
_Static_assert(offsetof(tlx_probe_ctx, saved_emitted_len) == 40, "saved_emitted_len offset");
_Static_assert(offsetof(tlx_probe_ctx, emitted_count) == 48, "emitted_count offset");
_Static_assert(offsetof(tlx_probe_ctx, pending_filtered) == 56, "pending_filtered offset");
_Static_assert(offsetof(tlx_probe_ctx, candidate_fp) == 64, "candidate_fp offset");
_Static_assert(offsetof(tlx_probe_ctx, out_words) == 72, "out_words offset");
_Static_assert(offsetof(tlx_probe_ctx, out_fps) == 80, "out_fps offset");
_Static_assert(offsetof(tlx_probe_ctx, out_filtered_before) == 88, "out_filtered_before offset");
_Static_assert(offsetof(tlx_probe_ctx, out_actions) == 96, "out_actions offset");
_Static_assert(offsetof(tlx_probe_ctx, slab_base) == 104, "slab_base offset");
_Static_assert(offsetof(tlx_probe_ctx, slab_cap) == 112, "slab_cap offset");
_Static_assert(offsetof(tlx_probe_ctx, budget_cap) == 120, "budget_cap offset");
_Static_assert(offsetof(tlx_probe_ctx, orbit) == 128, "orbit offset");
_Static_assert(offsetof(tlx_probe_ctx, fp_fn) == 136, "fp_fn offset");
_Static_assert(offsetof(tlx_probe_ctx, fp_ctx) == 144, "fp_ctx offset");
_Static_assert(offsetof(tlx_probe_ctx, q_hi_bits) == 152, "q_hi_bits offset");
_Static_assert(offsetof(tlx_probe_ctx, last_action) == 156, "last_action offset");
_Static_assert(offsetof(tlx_probe_ctx, paused_action) == 160, "paused_action offset");
_Static_assert(offsetof(tlx_probe_ctx, q_hi_mask) == 164, "q_hi_mask offset");
_Static_assert(offsetof(tlx_probe_ctx, mode) == 166, "mode offset");
_Static_assert(offsetof(tlx_probe_ctx, has_candidate_fp) == 167, "has_candidate_fp offset");
_Static_assert(offsetof(tlx_probe_ctx, has_paused) == 168, "has_paused offset");
_Static_assert(sizeof(tlx_compact_line) == 64, "tlx_compact_line is one 64B cache line");
_Static_assert(offsetof(tlx_compact_line, hi) == 0, "tlx_compact_line.hi offset");
_Static_assert(offsetof(tlx_compact_line, lo) == 24, "tlx_compact_line.lo offset");

/* A value passed to a host region: a scalar (Bool/Int), an encoding (pointer
   to the words of the input's shape) or a value handle. The meaning of each
   slot is fixed per region by the host's region table. */
typedef union { int64_t i; const uint64_t *w; uint64_t h; } tlx_arg;

typedef struct {
  /* A generated state (copied by the host). Nonzero return = stop. */
  int (*emit)(tlx_ctx *cx, const uint64_t *state, uint32_t action);
  /* Runtime error; err_id indexes tlx_spec_info.error_msgs. */
  void (*error)(tlx_ctx *cx, uint32_t err_id);
  /* A value did not fit the layout of variable `var` (speculation failed). */
  void (*miss)(tlx_ctx *cx, uint32_t var);
  /* --- v3: mixed mode (boxed regions evaluated by the host) --- */
  /* Evaluate region `rid`. s0: the current state (NULL in Init); s1: the
     next-state buffer in scope (NULL in state predicates). The result goes
     to `out` by the region's result type: Bool/Int -> out[0] (int64);
     encoding -> its words; boxed value -> out[0] = handle. Returns TLX_OK or
     TLX_ERR (the host re-runs the whole call in the interpreter, which
     reports the error). */
  int (*eval)(tlx_ctx *cx, uint32_t rid, const uint64_t *s0, const uint64_t *s1,
              const tlx_arg *args, uint64_t *out);
  /* The elements of the set handle `set` (TLC enumeration order, or
     normalized order if `sorted`) as `*n` consecutive handles starting at
     `*first`. Returns TLX_OK or TLX_ERR. */
  int (*elems)(tlx_ctx *cx, uint64_t set, uint32_t sorted, uint64_t *first, uint64_t *n);
  /* Value handles live until the generated function returns. `release`
     frees the handles made after `mark` returned its watermark (bounds the
     handles of loop bodies). */
  uint64_t (*mark)(tlx_ctx *cx);
  void (*release)(tlx_ctx *cx, uint64_t mark);
  /* --- v5: value store handles (experimental, TLX_VALUE_STORE) --- */
  /* Run operation `op` of the host's value store operation table (see
     tlx_spec_info.refops_hash) on `args` (handles, integers, Booleans as
     0/1, encodings as pointers, as the operation states); the result goes
     to `out` (one word, or an encoding). Returns TLX_OK or TLX_ERR (the
     host re-runs the whole call in the interpreter). */
  int (*ref_op)(tlx_ctx *cx, uint32_t op, const uint64_t *args, uint64_t *out);
  /* The elements of the stored set `set` as `*n` handles at `*first`
     (immutable while the run lasts). Returns TLX_OK or TLX_ERR. */
  int (*ref_elems)(tlx_ctx *cx, uint64_t set, const uint64_t **first, uint64_t *n);
} tlx_host;

/* The Rust side of the ABI (`native.rs`) keeps `Host`, `HostFn::offset` and
 * `HOST_SIZE`/`HOST_ALIGN` in step with this declaration: the callbacks are
 * the nine fields, in this order, back to back. These assertions fail the C
 * build on a reorder, a gap, a stray field or a different alignment, and
 * `tests/native.rs` compiles this header and compares every offset, size,
 * alignment and prototype with the Rust descriptor. */
_Static_assert(sizeof(tlx_host) == 9 * sizeof(void (*)(void)), "tlx_host is its nine callbacks");
_Static_assert(_Alignof(tlx_host) == _Alignof(void (*)(void)), "tlx_host is aligned like its callbacks");
#define TLX_HOST_AFTER(prev, field) \
  _Static_assert(offsetof(tlx_host, field) == offsetof(tlx_host, prev) + sizeof(void (*)(void)), "tlx_host fields are back to back")
TLX_HOST_AFTER(emit, error);
TLX_HOST_AFTER(error, miss);
TLX_HOST_AFTER(miss, eval);
TLX_HOST_AFTER(eval, elems);
TLX_HOST_AFTER(elems, mark);
TLX_HOST_AFTER(mark, release);
TLX_HOST_AFTER(release, ref_op);
TLX_HOST_AFTER(ref_op, ref_elems);
#undef TLX_HOST_AFTER

typedef struct {
  uint32_t abi_version;
  uint32_t words;
  uint32_t n_actions;
  uint32_t n_invariants;
  const char *const *action_names;
  const char *const *invariant_names;
  uint32_t n_errors;
  const char *const *error_msgs;
  /* v3: number of host regions the code calls and the hash of the host's
     region table it was generated for (both 0 without regions). */
  uint32_t n_regions;
  uint64_t regions_hash;
  /* v5: number of value store operations the code calls and the hash of
     the host's operation table it was generated for (both 0 without). */
  uint32_t n_refops;
  uint64_t refops_hash;
} tlx_spec_info;

const tlx_spec_info *tlx_info(void);
int tlx_init(const tlx_host *h, tlx_ctx *cx);
int tlx_next(const tlx_host *h, tlx_ctx *cx, const uint64_t *s, uint32_t action);
/* 1 = holds, 0 = violated, TLX_ERR = error. */
int tlx_invariant(const tlx_host *h, tlx_ctx *cx, const uint64_t *s, uint32_t inv);
/* Action property `i` on the transition s -> t (optional symbol).
   1 = holds, 0 = violated, negative = error/unsupported. */
int tlx_action_property(const tlx_host *h, tlx_ctx *cx, const uint64_t *s, const uint64_t *t, uint32_t i);
/* Run all actions 0..n_actions in order on s (optional symbol).
   If action a < prio_count emits at least one state, stops early and returns
   TLX_OK. If an action returns a negative code (TLX_ERR/TLX_MISS/TLX_UNSUPPORTED),
   writes that action index to *failed_action_out (when non-NULL) and returns
   that negative code. */
int tlx_next_all(const tlx_host *h, tlx_ctx *cx, const uint64_t *s,
                 uint32_t prio_count, uint32_t *failed_action_out);
/* Check invariants start .. start + count in declaration order (optional symbol).
   Returns -1 if all hold; otherwise returns the first index i in
   [start, start + count) whose check did not return 1, and writes its raw
   status (0 = violated, negative = error/unsupported) to *status_out
   (when non-NULL). */
int tlx_inv_all(const tlx_host *h, tlx_ctx *cx, const uint64_t *s,
                uint32_t start, uint32_t count, int *status_out);

/* Fingerprint reference (64-bit mixing over words): the host's `fp_words`
 * and the JIT's `fp_words_ir` are checked against this compiled by cc. */
static inline uint64_t tlx_wymix(uint64_t a, uint64_t b) {
#ifdef __SIZEOF_INT128__
  __uint128_t r = (__uint128_t)a * (__uint128_t)b;
  return (uint64_t)r ^ (uint64_t)(r >> 64);
#else
  uint64_t a0 = (uint32_t)a, a1 = a >> 32;
  uint64_t b0 = (uint32_t)b, b1 = b >> 32;
  uint64_t p00 = a0 * b0, p01 = a0 * b1, p10 = a1 * b0, p11 = a1 * b1;
  uint64_t mid = (p00 >> 32) + (uint32_t)p01 + (uint32_t)p10;
  uint64_t lo = (p00 & 0xffffffffULL) | (mid << 32);
  uint64_t hi = p11 + (p01 >> 32) + (p10 >> 32) + (mid >> 32);
  return lo ^ hi;
#endif
}
/* 4-lane 128-bit folded-multiply hash (fixed odd multipliers, zero-factor safe). */
static inline uint64_t tlx_fp_words(const uint64_t *s, uint32_t n) {
  const uint64_t k0 = 0x2d358dccaa6c78a5ULL;
  const uint64_t k1 = 0x8bb84b93962eacc9ULL;
  const uint64_t k2 = 0x4b33a62ed433d4a3ULL;
  const uint64_t k3 = 0x4d5a2da51de1aa47ULL;
  const uint64_t k4 = 0xa0761d6478bd642fULL;
  const uint64_t k5 = 0xe7037ed1a0b428dbULL;
  uint64_t h0 = k4 ^ (uint64_t)n;
  if (n <= 4) {
    uint64_t m;
    if (n == 0) {
      m = k0;
    } else if (n == 1) {
      m = tlx_wymix(s[0] ^ k0, k1);
    } else if (n == 2) {
      m = tlx_wymix(s[0] ^ k0, k1) ^ tlx_wymix(s[1] ^ k2, k3);
    } else if (n == 3) {
      m = tlx_wymix(s[0] ^ k0, k1) ^ tlx_wymix(s[1] ^ k2, k3) ^ tlx_wymix(s[2] ^ k4, k5);
    } else {
      m = tlx_wymix(s[0] ^ k0, k1) ^ tlx_wymix(s[1] ^ k2, k3)
        ^ tlx_wymix(s[2] ^ k4, k5) ^ tlx_wymix(s[3] ^ k1, k2);
    }
    return tlx_wymix(m ^ h0, k5 ^ (uint64_t)n);
  }
  uint64_t h1 = k5 ^ (uint64_t)n;
  uint64_t h2 = k0 ^ (uint64_t)n;
  uint64_t h3 = k1 ^ (uint64_t)n;
  uint32_t i = 0;
  for (; i + 4 <= n; i += 4) {
    h0 = tlx_wymix(s[i + 0] ^ h0, k0);
    h1 = tlx_wymix(s[i + 1] ^ h1, k1);
    h2 = tlx_wymix(s[i + 2] ^ h2, k2);
    h3 = tlx_wymix(s[i + 3] ^ h3, k3);
  }
  if (i < n) { h0 = tlx_wymix(s[i++] ^ h0, k0); }
  if (i < n) { h1 = tlx_wymix(s[i++] ^ h1, k1); }
  if (i < n) { h2 = tlx_wymix(s[i++] ^ h2, k2); }
  uint64_t a = tlx_wymix(h0 ^ k4, k5) ^ tlx_wymix(h1 ^ k5, k0);
  uint64_t b = tlx_wymix(h2 ^ k0, k1) ^ tlx_wymix(h3 ^ k1, k2);
  return tlx_wymix((a ^ b) ^ (uint64_t)n, k3);
}
#endif
