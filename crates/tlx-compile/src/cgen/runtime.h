#define TLX_I32(v) ((v) >= -2147483648LL && (v) <= 2147483647LL)
static inline int tlx_add(int64_t a, int64_t b, int64_t *r) { return !__builtin_add_overflow(a, b, r) && TLX_I32(*r); }
static inline int tlx_sub(int64_t a, int64_t b, int64_t *r) { return !__builtin_sub_overflow(a, b, r) && TLX_I32(*r); }
static inline int tlx_mul(int64_t a, int64_t b, int64_t *r) { return !__builtin_mul_overflow(a, b, r) && TLX_I32(*r); }
static inline int tlx_divf(int64_t a, int64_t b, int64_t *r) {
  if (b == 0 || (a == INT64_MIN && b == -1)) return 0;
  int64_t q = a / b; if ((a % b != 0) && ((a < 0) != (b < 0))) q--; *r = q; return TLX_I32(q);
}
static inline int tlx_divn(int64_t a, int64_t b, int64_t *r) {
  if (b == 0) return 0;
  int32_t ai = (int32_t)a, bi = (int32_t)b;
  if (bi == 0) return 0;
  if (ai == INT32_MIN && bi == -1) { *r = INT32_MIN; return 1; }
  int32_t q = ai / bi;
  if (q < 0 && (int64_t)q * (int64_t)bi != (int64_t)ai) q--;
  *r = (int64_t)q;
  return 1;
}
static inline int tlx_pow(int64_t a, int64_t b, int64_t *r) {
  if (b < 0 || (a == 0 && b == 0)) return 0;
  if (b == 0) { *r = 1; return 1; }
  if (a == 0 || a == 1) { *r = a; return 1; }
  if (a == -1) { *r = (b % 2 == 0) ? 1 : -1; return 1; }
  int64_t x = 1; /* |a| >= 2: overflows within 32 steps */
  for (int64_t i = 0; i < b; i++) { if (__builtin_mul_overflow(x, a, &x) || !TLX_I32(x)) return 0; }
  *r = x; return 1;
}
static inline int tlx_gcd(int64_t a, int64_t b, int64_t *r) {
  uint64_t x = a < 0 ? -(uint64_t)a : (uint64_t)a, y = b < 0 ? -(uint64_t)b : (uint64_t)b;
  while (y != 0) { uint64_t t = x % y; x = y; y = t; }
  if (x > INT32_MAX) return 0;
  *r = (int64_t)x; return 1;
}
static inline int tlx_mod(int64_t a, int64_t b, int64_t *r) {
  if (b <= 0) return 0;
  int64_t m = a % b; if (m < 0) m += b; *r = m; return 1;
}
static inline int64_t tlx_bit(const uint64_t *s, int64_t n, int64_t r) {
  return r >= 0 && r < n * 64 && ((s[r >> 6] >> (r & 63)) & 1);
}
static inline uint64_t tlx_bget(const uint64_t *p, uint32_t word, uint32_t shift, uint32_t bits) {
  return (p[word] >> shift) & ((1ULL << bits) - 1ULL);
}
static inline void tlx_bset(uint64_t *p, uint32_t word, uint32_t shift, uint32_t bits, uint64_t val) {
  uint64_t m = (1ULL << bits) - 1ULL;
  p[word] = (p[word] & ~(m << shift)) | ((val & m) << shift);
}
static inline uint64_t tlx_sget(const uint64_t *p, uint32_t bits, uint32_t top, uint64_t idx) {
  uint32_t per = 64u / bits;
  uint64_t w = idx / per;
  uint32_t sh = top - ((uint32_t)(idx % per) + 1u) * bits;
  return (p[w] >> sh) & ((1ULL << bits) - 1ULL);
}
static inline void tlx_sset(uint64_t *p, uint32_t bits, uint32_t top, uint64_t idx, uint64_t val) {
  uint32_t per = 64u / bits;
  uint64_t w = idx / per;
  uint32_t sh = top - ((uint32_t)(idx % per) + 1u) * bits;
  uint64_t m = (1ULL << bits) - 1ULL;
  p[w] = (p[w] & ~(m << sh)) | ((val & m) << sh);
}
static inline int tlx_cmpw(const uint64_t *a, const uint64_t *b, uint32_t n) {
  for (uint32_t i = 0; i < n; i++) { if (a[i] != b[i]) return a[i] < b[i] ? -1 : 1; }
  return 0;
}
static inline int64_t tlx_sorted_member(const uint64_t *s, const uint64_t *x, uint32_t n) {
  int64_t lo = 0, hi = (int64_t)s[0] - 1;
  while (lo <= hi) { int64_t mid = (lo + hi) >> 1; int c = tlx_cmpw(s + 1 + mid * n, x, n);
    if (c == 0) return 1; if (c < 0) lo = mid + 1; else hi = mid - 1; }
  return 0;
}
static inline int tlx_sorted_insert(uint64_t *out, uint32_t words, const uint64_t *s, const uint64_t *x, uint32_t n, uint64_t max_card) {
  uint64_t len = s[0]; uint64_t pos = 0;
  while (pos < len) { int c = tlx_cmpw(s + 1 + pos * n, x, n); if (c == 0) { memcpy(out, s, words * 8); return 1; } if (c > 0) break; pos++; }
  if (len + 1 > max_card) return 0;
  memset(out, 0, words * 8); out[0] = len + 1;
  memcpy(out + 1, s + 1, pos * n * 8); memcpy(out + 1 + pos * n, x, n * 8);
  memcpy(out + 1 + (pos + 1) * n, s + 1 + pos * n, (len - pos) * n * 8);
  return 1;
}
/* Insert x (n words) into the sorted-array set s in place. */
static inline int tlx_sorted_add(uint64_t *s, const uint64_t *x, uint32_t n, uint64_t max_card) {
  uint64_t len = s[0]; uint64_t pos = 0;
  while (pos < len) { int c = tlx_cmpw(s + 1 + pos * n, x, n); if (c == 0) return 1; if (c > 0) break; pos++; }
  if (len + 1 > max_card) return 0;
  memmove(s + 1 + (pos + 1) * n, s + 1 + pos * n, (len - pos) * n * 8);
  memcpy(s + 1 + pos * n, x, n * 8); s[0] = len + 1;
  return 1;
}
/* Union (op 0), intersection (1) or difference (2) of sorted-array sets a
   and b into out (0 if more than max_card elements). */
static inline int tlx_sorted_op(int op, uint64_t *out, uint32_t words, const uint64_t *a, const uint64_t *b, uint32_t n, uint64_t max_card) {
  uint64_t la = a[0], lb = b[0], i = 0, j = 0, len = 0;
  memset(out, 0, words * 8);
  while (i < la || j < lb) {
    const uint64_t *x; int fa = 0, fb = 0;
    if (i < la && j < lb) {
      int c = tlx_cmpw(a + 1 + i * n, b + 1 + j * n, n);
      if (c == 0) { x = a + 1 + i * n; fa = fb = 1; }
      else if (c < 0) { x = a + 1 + i * n; fa = 1; }
      else { x = b + 1 + j * n; fb = 1; }
    } else if (i < la) { x = a + 1 + i * n; fa = 1; }
    else { x = b + 1 + j * n; fb = 1; }
    int keep = op == 0 || (op == 1 && fa && fb) || (op == 2 && fa && !fb);
    if (keep) {
      if (len == max_card) return 0;
      memcpy(out + 1 + len * n, x, n * 8); len++;
    }
    i += fa; j += fb;
  }
  out[0] = len;
  return 1;
}
/* Sorted-map helpers: `[len, k_0, v_0, k_1, v_1, ...]` with stride `ew = kw + rw`. */
static inline uint64_t tlx_smap_search(const uint64_t *m, const uint64_t *k, uint32_t kw, uint32_t ew, int *found) {
  uint64_t lo = 0, hi = m[0];
  while (lo < hi) {
    uint64_t mid = lo + ((hi - lo) >> 1);
    int c = tlx_cmpw(m + 1 + mid * ew, k, kw);
    if (c == 0) { *found = 1; return mid; }
    if (c < 0) lo = mid + 1; else hi = mid;
  }
  *found = 0;
  return lo;
}
static inline int64_t tlx_smap_find(const uint64_t *m, const uint64_t *k, uint32_t kw, uint32_t rw) {
  int found = 0;
  uint64_t pos = tlx_smap_search(m, k, kw, kw + rw, &found);
  return found ? (int64_t)pos : -1;
}
static inline int tlx_smap_insert(uint64_t *out, uint32_t words, const uint64_t *m, const uint64_t *k, const uint64_t *v, uint32_t kw, uint32_t rw, uint64_t max_card, int overwrite) {
  uint32_t ew = kw + rw;
  uint64_t len = m[0];
  int found = 0;
  uint64_t pos = tlx_smap_search(m, k, kw, ew, &found);
  if (found) {
    memcpy(out, m, words * 8);
    if (overwrite && rw > 0) memcpy(out + 1 + pos * ew + kw, v, rw * 8);
    return 1;
  }
  if (len + 1 > max_card) return 0;
  memset(out, 0, words * 8);
  out[0] = len + 1;
  memcpy(out + 1, m + 1, pos * ew * 8);
  memcpy(out + 1 + pos * ew, k, kw * 8);
  if (rw > 0) memcpy(out + 1 + pos * ew + kw, v, rw * 8);
  memcpy(out + 1 + (pos + 1) * ew, m + 1 + pos * ew, (len - pos) * ew * 8);
  return 1;
}
static inline void tlx_smap_del(uint64_t *out, uint32_t words, const uint64_t *m, const uint64_t *k, uint32_t kw, uint32_t rw) {
  uint32_t ew = kw + rw;
  uint64_t len = m[0];
  int found = 0;
  uint64_t pos = tlx_smap_search(m, k, kw, ew, &found);
  if (!found) {
    memcpy(out, m, words * 8);
    return;
  }
  memset(out, 0, words * 8);
  out[0] = len - 1;
  memcpy(out + 1, m + 1, pos * ew * 8);
  memcpy(out + 1 + pos * ew, m + 1 + (pos + 1) * ew, (len - pos - 1) * ew * 8);
}
static inline int tlx_smap_add(uint64_t *m, const uint64_t *k, const uint64_t *v, uint32_t kw, uint32_t rw, uint64_t max_card) {
  uint32_t ew = kw + rw;
  uint64_t len = m[0];
  int found = 0;
  uint64_t pos = tlx_smap_search(m, k, kw, ew, &found);
  if (found) {
    if (rw > 0) memcpy(m + 1 + pos * ew + kw, v, rw * 8);
    return 1;
  }
  if (len + 1 > max_card) return 0;
  memmove(m + 1 + (pos + 1) * ew, m + 1 + pos * ew, (len - pos) * ew * 8);
  memcpy(m + 1 + pos * ew, k, kw * 8);
  if (rw > 0) memcpy(m + 1 + pos * ew + kw, v, rw * 8);
  m[0] = len + 1;
  return 1;
}
static inline int tlx_smap_merge(uint64_t *out, uint32_t words, const uint64_t *a, const uint64_t *b, uint32_t kw, uint32_t rw, uint64_t max_card) {
  uint32_t ew = kw + rw;
  uint64_t la = a[0], lb = b[0], i = 0, j = 0, len = 0;
  memset(out, 0, words * 8);
  while (i < la || j < lb) {
    const uint64_t *e; int fa = 0, fb = 0;
    if (i < la && j < lb) {
      int c = tlx_cmpw(a + 1 + i * ew, b + 1 + j * ew, kw);
      if (c == 0) { e = a + 1 + i * ew; fa = fb = 1; }
      else if (c < 0) { e = a + 1 + i * ew; fa = 1; }
      else { e = b + 1 + j * ew; fb = 1; }
    } else if (i < la) { e = a + 1 + i * ew; fa = 1; }
    else { e = b + 1 + j * ew; fb = 1; }
    if (len == max_card) return 0;
    memcpy(out + 1 + len * ew, e, ew * 8);
    len++; i += fa; j += fb;
  }
  out[0] = len;
  return 1;
}
static inline void tlx_smap_dom(uint64_t *out, uint32_t out_words, const uint64_t *m, uint32_t kw, uint32_t rw) {
  uint32_t ew = kw + rw;
  uint64_t len = m[0];
  memset(out, 0, out_words * 8);
  out[0] = len;
  for (uint64_t i = 0; i < len; i++) memcpy(out + 1 + i * kw, m + 1 + i * ew, kw * 8);
}
static inline int64_t tlx_card(const uint64_t *s, int64_t n) {
  int64_t c = 0; for (int64_t i = 0; i < n; i++) c += __builtin_popcountll(s[i]); return c;
}

/* Prefix ordering ABI: declarations checked against encoded_order::schema by
   tests/encoded_order.rs. The JIT calls Rust; C retains its inline loops. */
enum {
  TLXC_ORDER_WORDS = 0, TLXC_ORDER_SET = 1, TLXC_ORDER_PRODUCT = 2, TLXC_ORDER_UNION = 3,
  TLXC_ORDER_SORTED_SET = 4, TLXC_ORDER_BITSET_RANKED = 5, TLXC_ORDER_UNION_RANKED = 6,
  TLXC_ORDER_PACKED_WORD = 7,
  TLXC_ORDER_OPCODE = 0, TLXC_ORDER_WIDTH = 1, TLXC_ORDER_SPAN = 2,
  TLXC_ORDER_CHILDREN = 3, TLXC_ORDER_HEADER = 4,
  TLXC_ORDER_MAX_SORTED_SET_CARD = 64
};
static void tlx_order_indices(const uint64_t *p, const uint64_t *s, uint64_t *out);
static int tlx_order_compare(const uint64_t *p, const uint64_t *a, const uint64_t *b) {
  uint64_t op = p[TLXC_ORDER_OPCODE];
  if (op == TLXC_ORDER_WORDS) {
    for (uint64_t i = 0; i < p[TLXC_ORDER_WIDTH]; i++) if (a[i] != b[i]) return a[i] < b[i] ? -1 : 1;
    return 0;
  }
  if (op == TLXC_ORDER_SET) {
    uint64_t w = p[TLXC_ORDER_WIDTH];
    int ca = 0, cb = 0;
    for (uint64_t i = 0; i < w; i++) { ca += __builtin_popcountll(a[i]); cb += __builtin_popcountll(b[i]); }
    if (ca != cb) return ca < cb ? -1 : 1;
    for (uint64_t i = 0; i < w; i++) {
      uint64_t d = a[i] ^ b[i];
      if (d) return (a[i] & (1ULL << __builtin_ctzll(d))) ? -1 : 1;
    }
    return 0;
  }
  if (op == TLXC_ORDER_PRODUCT) {
    const uint64_t *c = p + TLXC_ORDER_HEADER;
    for (uint64_t i = 0, off = 0; i < p[TLXC_ORDER_CHILDREN]; i++) {
      int cmp = tlx_order_compare(c, a + off, b + off);
      if (cmp) return cmp;
      off += c[TLXC_ORDER_WIDTH]; c += c[TLXC_ORDER_SPAN];
    }
    return 0;
  }
  if (op == TLXC_ORDER_UNION) {
    if (a[0] != b[0]) return a[0] < b[0] ? -1 : 1;
    const uint64_t *c = p + TLXC_ORDER_HEADER;
    for (uint64_t i = 0; i < a[0]; i++) c += c[TLXC_ORDER_SPAN];
    return tlx_order_compare(c, a + 1, b + 1);
  }
  if (op == TLXC_ORDER_SORTED_SET) {
    uint64_t la = a[0], lb = b[0];
    if (la != lb) return la < lb ? -1 : 1;
    if (la == 0) return 0;
    const uint64_t *c = p + TLXC_ORDER_HEADER;
    uint64_t ew = c[TLXC_ORDER_WIDTH];
    if (la == 1) return tlx_order_compare(c, a + 1, b + 1);
    if (memcmp(a + 1, b + 1, la * ew * sizeof(uint64_t)) == 0) return 0;
    uint64_t oa[TLXC_ORDER_MAX_SORTED_SET_CARD], ob[TLXC_ORDER_MAX_SORTED_SET_CARD];
    tlx_order_indices(c, a, oa);
    tlx_order_indices(c, b, ob);
    for (uint64_t i = 0; i < la; i++) {
      int cmp = tlx_order_compare(c, a + 1 + oa[i] * ew, b + 1 + ob[i] * ew);
      if (cmp) return cmp;
    }
    return 0;
  }
  if (op == TLXC_ORDER_BITSET_RANKED) {
    uint64_t w = p[TLXC_ORDER_WIDTH];
    int ca = 0, cb = 0;
    for (uint64_t i = 0; i < w; i++) { ca += __builtin_popcountll(a[i]); cb += __builtin_popcountll(b[i]); }
    if (ca != cb) return ca < cb ? -1 : 1;
    if (memcmp(a, b, w * sizeof(uint64_t)) == 0) return 0;
    const uint64_t *ord = p + TLXC_ORDER_HEADER;
    uint64_t n = p[TLXC_ORDER_CHILDREN];
    for (uint64_t k = 0; k < n; k++) {
      uint64_t r = ord[k];
      uint64_t ba = (a[r >> 6] >> (r & 63)) & 1ULL;
      uint64_t bb = (b[r >> 6] >> (r & 63)) & 1ULL;
      if (ba != bb) return ba ? -1 : 1;
    }
    return 0;
  }
  if (op == TLXC_ORDER_PACKED_WORD) {
    uint64_t wa = a[0], wb = b[0];
    if (wa == wb) return 0;
    const uint64_t *c = p + TLXC_ORDER_HEADER;
    for (uint64_t i = 0; i < p[TLXC_ORDER_CHILDREN]; i++) {
      uint64_t desc = c[0];
      uint32_t sh = (uint32_t)(desc >> 8);
      uint32_t bits = (uint32_t)(desc & 0xffULL);
      uint64_t mask = (1ULL << bits) - 1ULL;
      uint64_t fa = (wa >> sh) & mask, fb = (wb >> sh) & mask;
      const uint64_t *sub = c + 1;
      if (fa != fb) {
        int cmp = tlx_order_compare(sub, &fa, &fb);
        if (cmp) return cmp;
      }
      c = sub + sub[TLXC_ORDER_SPAN];
    }
    return 0;
  }
  const uint64_t *ranks = p + TLXC_ORDER_HEADER;
  if (ranks[a[0]] != ranks[b[0]]) return ranks[a[0]] < ranks[b[0]] ? -1 : 1;
  const uint64_t *c = p + TLXC_ORDER_HEADER + p[TLXC_ORDER_CHILDREN];
  for (uint64_t i = 0; i < a[0]; i++) c += c[TLXC_ORDER_SPAN];
  return tlx_order_compare(c, a + 1, b + 1);
}
static void tlx_order_strided_indices(const uint64_t *p, const uint64_t *s, uint64_t stride, uint64_t *out) {
  for (uint64_t i = 0; i < s[0]; i++) {
    uint64_t j = i;
    while (j && tlx_order_compare(p, s + 1 + i * stride, s + 1 + out[j-1] * stride) < 0) {
      out[j] = out[j-1]; j--;
    }
    out[j] = i;
  }
}
static void tlx_order_indices(const uint64_t *p, const uint64_t *s, uint64_t *out) {
  tlx_order_strided_indices(p, s, p[TLXC_ORDER_WIDTH], out);
}

static uint64_t tlx_order_bit_indices(const uint64_t *keys, const uint64_t *s, uint64_t nw, uint64_t *out) {
  uint64_t n = 0;
  for (uint64_t i = 0; i < nw; i++) {
    uint64_t b = s[i];
    while (b) {
      uint64_t r = i * 64 + __builtin_ctzll(b), j = n;
      b &= b - 1;
      while (j && keys[r] < keys[out[j-1]]) { out[j] = out[j-1]; j--; }
      out[j] = r; n++;
    }
  }
  return n;
}

#ifdef TLX_ABI_H
/* Inlined state-word hashing and read-only FpSet duplicate pre-filtering.
 * `tlxc_fp_words*` must match `tlx_fp_words` (tlx_abi.h) and Rust's
 * `tlx_native::fp_words` bit-for-bit across every word length. */
static inline uint64_t tlxc_fp_words_1(uint64_t w0) {
  const uint64_t k = 0x9e3779b97f4a7c15ULL;
  uint64_t h = tlx_mix64((k ^ 1ULL) ^ w0) + k;
  return tlx_mix64(h);
}
static inline uint64_t tlxc_fp_words_2(uint64_t w0, uint64_t w1) {
  const uint64_t k = 0x9e3779b97f4a7c15ULL;
  uint64_t h = tlx_mix64((k ^ 2ULL) ^ w0) + k;
  h = tlx_mix64(h ^ w1) + k * 2ULL;
  return tlx_mix64(h);
}
static inline uint64_t tlxc_fp_words(const uint64_t *s, uint32_t n) {
  if (n == 1u) return tlxc_fp_words_1(s[0]);
  if (n == 2u) return tlxc_fp_words_2(s[0], s[1]);
  return tlx_fp_words(s, n);
}

/* Inline `SmallOrbitTable` `WordPerm` canonicalizer (`1 <= words <= 8`,
 * `plan_groups.is_empty()`), bit-exact with `SmallOrbitTable::orbit_fp`. */
static inline int tlxc_word_perm_eval_le(const tlx_orbit_ctx *o,
                                         const tlx_word_perm *wp,
                                         uint64_t src, uint64_t best,
                                         int prune, uint64_t *out) {
  uint64_t acc = src & wp->fixed_mask;
  if (prune && acc > best) return 0;
  uint32_t sn = wp->shifts_len;
  if (sn != 0u) {
    const tlx_shift_op *sp = o->shifts + wp->shifts_off;
    for (uint32_t i = 0; i < sn; i++) {
      uint64_t b = src & sp[i].src_mask;
      int8_t sh = sp[i].shift;
      acc |= (sh > 0) ? (b << (uint32_t)sh) : (b >> (uint32_t)(-sh));
    }
    if (prune && acc > best) return 0;
  }
  uint32_t ln = wp->lut8s_len;
  if (ln != 0u) {
    const tlx_byte_lut_op *lp = o->lut8s + wp->lut8s_off;
    for (uint32_t i = 0; i < ln; i++) {
      uint8_t idx = (uint8_t)((src >> lp[i].src_shift) & lp[i].mask);
      acc |= ((uint64_t)o->lut8_data[lp[i].lut_idx][idx]) << lp[i].dst_shift;
      if (prune && acc > best) return 0;
    }
  }
  uint32_t wn = wp->wide_len;
  if (wn != 0u) {
    const tlx_wide_atom_op *wp_ops = o->wide_ops + wp->wide_off;
    for (uint32_t i = 0; i < wn; i++) {
      uint64_t idx = (src >> wp_ops[i].src_shift) & wp_ops[i].mask;
      if (__builtin_expect(idx < (uint64_t)wp_ops[i].data_len, 1)) {
        acc |= o->wide_data[(uint64_t)wp_ops[i].data_offset + idx] << wp_ops[i].dst_shift;
      }
      if (prune && acc > best) return 0;
    }
  }
  *out = acc;
  return 1;
}

static inline uint64_t tlxc_small_orbit_fp(const tlx_orbit_ctx *o,
                                           const uint64_t *s, uint32_t words) {
  uint64_t best[TLXC_ORBIT_MAX_WORDS];
  uint64_t cand[TLXC_ORBIT_MAX_WORDS];
  if (words == 0u || words > TLXC_ORBIT_MAX_WORDS) return tlxc_fp_words(s, words);
  for (uint32_t i = 0; i < words; i++) best[i] = s[i];
  uint32_t num_perms = o->num_perms;
  uint32_t num_groups = o->num_word_groups;
  uint32_t off0 = o->word_offsets[0];
  uint64_t src0 = s[off0];
  uint64_t best0 = best[off0];
  const tlx_word_perm *perms0 = o->word_perms;
  for (uint32_t p = 0; p < num_perms; p++) {
    uint64_t c0;
    if (!tlxc_word_perm_eval_le(o, &perms0[p], src0, best0, 1, &c0)) continue;
    int less = (c0 < best0);
    cand[off0] = c0;
    int pruned = 0;
    const tlx_word_perm *gp = perms0 + p;
    for (uint32_t g = 1; g < num_groups; g++) {
      gp += num_perms;
      uint32_t off = o->word_offsets[g];
      uint64_t c;
      if (!less) {
        uint64_t b = best[off];
        if (!tlxc_word_perm_eval_le(o, gp, s[off], b, 1, &c)) {
          pruned = 1;
          break;
        }
        less = (c < b);
      } else {
        tlxc_word_perm_eval_le(o, gp, s[off], 0ULL, 0, &c);
      }
      cand[off] = c;
    }
    if (!pruned && less) {
      best0 = cand[off0];
      for (uint32_t g = 0; g < num_groups; g++) {
        uint32_t off = o->word_offsets[g];
        best[off] = cand[off];
      }
    }
  }
  return tlxc_fp_words(best, words);
}

static inline int tlx_probe_contains(const tlx_probe_ctx *p, uint8_t mode, uint64_t nfp) {
  uint64_t home = (uint64_t)(((__uint128_t)nfp * (__uint128_t)p->n) >> 64);
  uint64_t rem = p->len - home;
  uint64_t steps = rem < TLXC_PROBE_CAP ? rem : TLXC_PROBE_CAP;
  if (mode == TLXC_PROBE_RAW64) {
    const uint64_t *slots = (const uint64_t *)p->table_ptr;
    for (uint64_t d = 0; d < steps; d++) {
      uint64_t cur = __atomic_load_n(&slots[home + d], __ATOMIC_RELAXED);
      if (cur == nfp) return 1;
      if (cur == 0) return 0;
    }
    return 0;
  }
  const tlx_compact_line *lines = (const tlx_compact_line *)p->table_ptr;
  uint64_t low = nfp & p->low_mask;
  uint32_t q_lo = (uint32_t)low;
  uint16_t q_hi = (uint16_t)((low >> 32) & p->q_hi_mask);
  uint16_t step = (uint16_t)(1u << p->q_hi_bits);
  uint16_t want = (uint16_t)(TLXC_COMPACT_PUBLISHED_BASE | q_hi);
  uint64_t g = home / TLXC_COMPACT_SLOTS_PER_LINE;
  uint64_t k = home % TLXC_COMPACT_SLOTS_PER_LINE;
  for (uint64_t d = 0; d < steps; d++) {
    uint16_t cur = __atomic_load_n(&lines[g].hi[k], __ATOMIC_ACQUIRE);
    if (cur == want) {
      if (__atomic_load_n(&lines[g].lo[k], __ATOMIC_RELAXED) == q_lo) return 1;
    } else if (cur < TLXC_COMPACT_PUBLISHED_BASE) {
      return 0;
    }
    want = (uint16_t)(want + step);
    k++;
    if (k == TLXC_COMPACT_SLOTS_PER_LINE) {
      k = 0;
      g++;
    }
  }
  return 0;
}

static inline void tlx_probe_note_action(tlx_probe_ctx *p, uint32_t action) {
  if (action != p->last_action) {
    p->last_action = action;
    p->saved_pending_filtered = p->pending_filtered;
    p->saved_emitted_len = p->emitted_count;
  }
}

static inline int tlx_emit_state(const tlx_host *h, tlx_ctx *cx,
                                 const uint64_t *s1, uint32_t action,
                                 uint32_t words) {
  tlx_probe_ctx *p = ((const tlx_ctx_hdr *)cx)->probe;
  if (__builtin_expect(p != NULL && p->slab_cap > 0, 1)) {
    uint8_t mode = p->mode;
    uint64_t fp = 0;
    if (mode != TLXC_PROBE_NONE) {
      if (words > 0u && words <= TLXC_ORBIT_MAX_WORDS && p->orbit != NULL) {
        fp = tlxc_small_orbit_fp(p->orbit, s1, words);
      } else if (p->fp_fn != NULL) {
        fp = p->fp_fn(p->fp_ctx, s1, words);
      } else {
        fp = tlxc_fp_words(s1, words);
      }
      uint64_t nfp = fp == 0 ? 1ULL : fp;
      if (tlx_probe_contains(p, mode, nfp)) {
        tlx_probe_note_action(p, action);
        p->pending_filtered += 1;
        return TLX_OK;
      }
    }
    tlx_probe_note_action(p, action);
    if (__builtin_expect(p->emitted_count >= p->budget_cap && p->saved_emitted_len > 0, 0)) {
      p->paused_action = action;
      p->has_paused = 1;
      return TLX_STOP;
    }
    uint64_t slot = p->emitted_count - p->slab_base;
    if (__builtin_expect(slot < p->slab_cap, 1)) {
      if (words > 0u) {
        memcpy(p->out_words + slot * (uint64_t)words, s1, (size_t)words * sizeof(uint64_t));
      }
      if (p->out_fps != NULL) {
        p->out_fps[slot] = fp;
        p->out_filtered_before[slot] = p->pending_filtered;
        p->pending_filtered = 0;
      }
      if (p->out_actions != NULL) {
        p->out_actions[slot] = action;
      }
      p->emitted_count += 1;
      return TLX_OK;
    }
    if (mode != TLXC_PROBE_NONE) {
      p->candidate_fp = fp;
      p->has_candidate_fp = 1;
    }
  }
  return h->emit(cx, s1, action);
}
#endif
