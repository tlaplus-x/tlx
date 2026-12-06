/* Self-contained high-performance C11 BFS core for tlx standalone executables.
 * Included inside the generated single-TU model.c after spec predicates and
 * tlx_state_fp(), and before spec actions (init_fn, act_i). */

#ifndef TLX_STANDALONE_CORE_H
#define TLX_STANDALONE_CORE_H

#define TLX_SLOTS_48 10u
#define TLX_BUCKET48_MIN_BITS 19u
#define TLX_BUCKET48_MIN_SLOTS (1ULL << 22)
#define TLX_EMPTY_HI 0u
#define TLX_MAX_CLAIMS 511u
#define TLX_CLAIM_LIMIT 512u
#define TLX_PLACE_CLAIM_HI 1u
#define TLX_REHASH_CHUNK_BYTES (2ULL << 20)
#define TLX_NO_PARENT UINT64_MAX
#define TLX_LOG_ERR (UINT64_MAX - 1ULL)

#if TLX_WORDS <= 8
#define TLX_BLOCK_CAP 256u
#define TLX_RING_CAP 128u
#elif TLX_WORDS <= 32
#define TLX_BLOCK_CAP 128u
#define TLX_RING_CAP 64u
#elif TLX_WORDS <= 128
#define TLX_BLOCK_CAP 64u
#define TLX_RING_CAP 64u
#else
#define TLX_BLOCK_CAP 64u
#define TLX_RING_CAP 32u
#endif

#define TLX_RING_MASK (TLX_RING_CAP - 1u)
#define TLX_CHECKED_OUTSIDE_SLOTS (1u << 16)
#define TLX_TRACE_CHUNK_SHIFT 17u
#define TLX_TRACE_CHUNK_LEN (1u << TLX_TRACE_CHUNK_SHIFT)
#define TLX_TRACE_CHUNK_MASK (TLX_TRACE_CHUNK_LEN - 1u)
#define TLX_OVF_CHUNK_SHIFT 16u
#define TLX_OVF_CHUNK_LEN (1u << TLX_OVF_CHUNK_SHIFT)
#define TLX_OVF_CHUNK_MASK (TLX_OVF_CHUNK_LEN - 1u)
#define TLX_OVF_MAX_CHUNKS 16384u
#define TLX_FP_STRIPE_BATCH 64u
#define TLX_SEEN_BITS 16u
#define TLX_SEEN_CAP (1u << TLX_SEEN_BITS)
#define TLX_SEEN_MASK (TLX_SEEN_CAP - 1u)

enum {
  TLX_ST_OK = 0,
  TLX_ST_INV_VIOLATED = 1,
  TLX_ST_APROP_VIOLATED = 2,
  TLX_ST_DEADLOCK = 3,
  TLX_ST_FP_FULL = 4,
  TLX_ST_FALLBACK = 5,
  TLX_ST_MISS = 6,
  TLX_ST_TRAIN_DONE = 7
};

/* --- OS memory helpers --- */

static void *tlx_mmap_zeroed(size_t bytes, size_t align, int *is_mapped_out) {
  if (bytes >= (1ULL << 20)) {
    size_t page = (size_t)sysconf(_SC_PAGESIZE);
    if (page == 0) page = 4096;
    size_t len = (bytes + page - 1) & ~(page - 1);
    size_t extra = align > page ? align : 0;
    size_t map_len = len + extra;
    void *p = mmap(NULL, map_len, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANON, -1, 0);
    if (p != MAP_FAILED) {
      uintptr_t base = (uintptr_t)p;
      uintptr_t start = extra ? ((base + extra - 1) & ~(extra - 1)) : base;
      size_t head = (size_t)(start - base);
      size_t tail = map_len - head - len;
      if (head > 0) munmap(p, head);
      if (tail > 0) munmap((void *)(start + len), tail);
#ifdef MADV_HUGEPAGE
      madvise((void *)start, len, MADV_HUGEPAGE);
#endif
      *is_mapped_out = 1;
      return (void *)start;
    }
  }
  void *ptr = NULL;
  size_t a = align < sizeof(void *) ? sizeof(void *) : align;
  size_t sz = (bytes + a - 1) & ~(a - 1);
  if (sz == 0) sz = a;
  if (posix_memalign(&ptr, a, sz) != 0 || !ptr) return NULL;
  memset(ptr, 0, sz);
  *is_mapped_out = 0;
  return ptr;
}

static void tlx_munmap_or_free(void *ptr, size_t bytes, int is_mapped) {
  if (!ptr) return;
  if (is_mapped) {
    size_t page = (size_t)sysconf(_SC_PAGESIZE);
    if (page == 0) page = 4096;
    size_t len = (bytes + page - 1) & ~(page - 1);
    munmap(ptr, len);
  } else {
    free(ptr);
  }
}

static void tlx_discard_range(void *base, size_t total_bytes, int is_mapped, size_t byte_lo, size_t byte_hi) {
  if (!is_mapped || byte_lo >= byte_hi) return;
  if (byte_hi > total_bytes) byte_hi = total_bytes;
  size_t page = (size_t)sysconf(_SC_PAGESIZE);
  if (page == 0) page = 4096;
  size_t lo = (byte_lo + page - 1) & ~(page - 1);
  size_t hi = byte_hi & ~(page - 1);
  if (lo < hi) {
#if defined(__APPLE__)
    madvise((uint8_t *)base + lo, hi - lo, MADV_FREE_REUSABLE);
#else
    madvise((uint8_t *)base + lo, hi - lo, MADV_DONTNEED);
#endif
  }
}

/* --- Fingerprint Set (DirectBitset / Bucket64 / Bucket48) --- */

typedef struct __attribute__((aligned(64))) {
  uint64_t slots[8];
} tlx_line64;

_Static_assert(sizeof(tlx_line64) == 64, "tlx_line64 must be 64 bytes");

typedef struct __attribute__((aligned(64))) {
  uint64_t hi_w[3]; /* 10x uint16_t slots packed 4/4/2 for C11 64-bit atomic SIMD loads */
  uint32_t lo[TLX_SLOTS_48];
} tlx_line;

_Static_assert(sizeof(tlx_line) == 64, "tlx_line must be 64 bytes");

static inline uint16_t tlx_hi_get_st(const tlx_line *ln, size_t pos) {
  return (uint16_t)(ln->hi_w[pos >> 2] >> ((pos & 3u) * 16u));
}

static inline void tlx_hi_set_st(tlx_line *ln, size_t pos, uint16_t val) {
  uint32_t sh = (uint32_t)((pos & 3u) * 16u);
  ln->hi_w[pos >> 2] = (ln->hi_w[pos >> 2] & ~(0xFFFFULL << sh)) | ((uint64_t)val << sh);
}

static inline uint16_t tlx_hi_load(const tlx_line *ln, size_t pos, int mo) {
  uint64_t w = __atomic_load_n(&ln->hi_w[pos >> 2], mo);
  return (uint16_t)(w >> ((pos & 3u) * 16u));
}

static inline int tlx_hi_cas(tlx_line *ln, size_t pos, uint16_t expected, uint16_t desired,
                             uint16_t *actual_out, int succ_mo, int fail_mo) {
  uint64_t *wp = &ln->hi_w[pos >> 2];
  uint32_t sh = (uint32_t)((pos & 3u) * 16u);
  uint64_t mask = 0xFFFFULL << sh;
  uint64_t exp_lane = (uint64_t)expected << sh;
  uint64_t des_lane = (uint64_t)desired << sh;
  uint64_t w = __atomic_load_n(wp, fail_mo);
  for (;;) {
    if ((w & mask) != exp_lane) {
      if (actual_out) *actual_out = (uint16_t)(w >> sh);
      return 0;
    }
    uint64_t nw = (w & ~mask) | des_lane;
    if (__atomic_compare_exchange_n(wp, &w, nw, 1, succ_mo, fail_mo)) {
      return 1;
    }
  }
}

static inline void tlx_stat_inc(uint64_t *p) {
  __atomic_store_n(p, *p + 1, __ATOMIC_RELAXED);
}

static inline void tlx_stat_add(uint64_t *p, uint64_t delta) {
  __atomic_store_n(p, *p + delta, __ATOMIC_RELAXED);
}

static inline void tlx_stat_set_u32(uint32_t *p, uint32_t v) {
  __atomic_store_n(p, v, __ATOMIC_RELAXED);
}

static inline int tlx_mem_reserve(size_t *alloc_bytes, size_t maxmem, int can_spill, size_t bytes) {
  size_t now = __atomic_fetch_add(alloc_bytes, bytes, __ATOMIC_RELAXED) + bytes;
  if (maxmem != SIZE_MAX && can_spill && now > maxmem) {
    __atomic_fetch_sub(alloc_bytes, bytes, __ATOMIC_RELAXED);
    return 0;
  }
  return 1;
}

typedef struct {
  pthread_mutex_t mu;
  uint64_t *chunks[TLX_OVF_MAX_CHUNKS];
  uint32_t len;
  size_t *alloc_bytes;
  size_t maxmem;
  int can_spill;
} tlx_overflow;

static void tlx_ovf_init(tlx_overflow *o, size_t *alloc_bytes, size_t maxmem, int can_spill) {
  pthread_mutex_init(&o->mu, NULL);
  memset(o->chunks, 0, sizeof(o->chunks));
  o->len = 0;
  o->alloc_bytes = alloc_bytes;
  o->maxmem = maxmem;
  o->can_spill = can_spill;
}

static void tlx_ovf_free(tlx_overflow *o) {
  size_t bytes = (size_t)TLX_OVF_CHUNK_LEN * sizeof(uint64_t);
  for (uint32_t i = 0; i < TLX_OVF_MAX_CHUNKS; i++) {
    if (o->chunks[i]) {
      free(o->chunks[i]);
      if (o->alloc_bytes) __atomic_fetch_sub(o->alloc_bytes, bytes, __ATOMIC_RELAXED);
    }
  }
  pthread_mutex_destroy(&o->mu);
}

static inline uint64_t tlx_ovf_get(const tlx_overflow *o, uint32_t idx) {
  uint64_t *ch = __atomic_load_n(&o->chunks[idx >> TLX_OVF_CHUNK_SHIFT], __ATOMIC_ACQUIRE);
  return ch[idx & TLX_OVF_CHUNK_MASK];
}

static int tlx_ovf_push(tlx_overflow *o, uint64_t fp, uint32_t *idx_out) {
  pthread_mutex_lock(&o->mu);
  uint32_t idx = o->len;
  uint32_t c = idx >> TLX_OVF_CHUNK_SHIFT;
  uint32_t off = idx & TLX_OVF_CHUNK_MASK;
  if (c >= TLX_OVF_MAX_CHUNKS) {
    pthread_mutex_unlock(&o->mu);
    return 0;
  }
  uint64_t *ch = o->chunks[c];
  if (!ch) {
    size_t bytes = (size_t)TLX_OVF_CHUNK_LEN * sizeof(uint64_t);
    if (o->alloc_bytes && !tlx_mem_reserve(o->alloc_bytes, o->maxmem, o->can_spill, bytes)) {
      pthread_mutex_unlock(&o->mu);
      return 0;
    }
    ch = (uint64_t *)calloc(TLX_OVF_CHUNK_LEN, sizeof(uint64_t));
    if (!ch) {
      if (o->alloc_bytes) __atomic_fetch_sub(o->alloc_bytes, bytes, __ATOMIC_RELAXED);
      pthread_mutex_unlock(&o->mu);
      return 0;
    }
    __atomic_store_n(&o->chunks[c], ch, __ATOMIC_RELEASE);
  }
  ch[off] = fp;
  o->len = idx + 1;
  pthread_mutex_unlock(&o->mu);
  *idx_out = idx;
  return 1;
}

typedef enum {
  TLX_FP_BUCKET64 = 0,
  TLX_FP_BUCKET48 = 1,
  TLX_FP_BITSET = 2
} tlx_fp_kind;

typedef struct {
  tlx_fp_kind kind;
  void *buf;
  size_t buf_bytes;
  int is_mapped;
  size_t n;          /* logical slot capacity */
  size_t cap;        /* Bucket64: num_lines * 8; Bucket48: num_lines * 10 */
  size_t mask;       /* num_lines - 1 */
  size_t lines;      /* power-of-2 cache-line count */
  size_t high_at;
  size_t hard_at;
  /* Bucket48 quotienting params */
  uint32_t line_bits;
  uint32_t q_hi_bits;
  uint16_t q_hi_mask;
  uint16_t tag_base;
  uint16_t pub_base;
  uint16_t d_max_tag;
  size_t d_inline_max;
  tlx_overflow *ovf;
} tlx_table;

static inline size_t tlx_hard_at(size_t n) {
  return (n / 10u) * 9u + ((n % 10u) * 9u + 9u) / 10u;
}

static inline size_t tlx_high_at(size_t n) {
  return (n / 4u) * 3u + ((n % 4u) * 3u) / 4u;
}

static inline uint64_t tlx_norm_fp(uint64_t fp) {
  return fp == 0 ? 1ULL : fp;
}

static inline size_t tlx_next_pow2(size_t v) {
  if (v <= 1) return 1;
  return (size_t)1ULL << (64u - (uint32_t)__builtin_clzll((uint64_t)(v - 1)));
}

static inline uint64_t tlx_reconstruct_bucket48(const tlx_table *t, size_t cur_line, size_t d_line, uint16_t h, uint32_t lo_val) {
  size_t home_line = (cur_line - d_line) & t->mask;
  uint64_t q = (((uint64_t)(h & t->q_hi_mask)) << 32) | (uint64_t)lo_val;
  return (q << t->line_bits) | (uint64_t)home_line;
}

static int tlx_table_init(tlx_table *t, size_t n, int use_bitset, size_t maxmem, int can_spill,
                          size_t *alloc_bytes, size_t replace_bytes) {
  memset(t, 0, sizeof(*t));
  if (use_bitset && TLX_DIRECT_BITSET_BITS > 0) {
    size_t nbits = (size_t)1ULL << TLX_DIRECT_BITSET_BITS;
    size_t bytes = (nbits + 7) >> 3;
    if (bytes < 64) bytes = 64;
    if (alloc_bytes && maxmem != SIZE_MAX && can_spill) {
      size_t cur = __atomic_load_n(alloc_bytes, __ATOMIC_RELAXED);
      size_t base = cur >= replace_bytes ? (cur - replace_bytes) : 0;
      if (bytes > maxmem || base > maxmem - bytes) return 0;
    }
    t->kind = TLX_FP_BITSET;
    t->n = nbits;
    t->cap = nbits;
    t->buf_bytes = bytes;
    t->high_at = nbits;
    t->hard_at = nbits;
    t->buf = tlx_mmap_zeroed(bytes, 64, &t->is_mapped);
    if (!t->buf) return 0;
    if (alloc_bytes) __atomic_fetch_add(alloc_bytes, bytes, __ATOMIC_RELAXED);
    return 1;
  }
  if (n < 1024) n = 1024;
  size_t cap64 = tlx_next_pow2(n);
  size_t bytes64 = cap64 * sizeof(uint64_t);
  if (n < TLX_BUCKET48_MIN_SLOTS || bytes64 <= maxmem / 2) {
    if (alloc_bytes && maxmem != SIZE_MAX && can_spill) {
      size_t cur = __atomic_load_n(alloc_bytes, __ATOMIC_RELAXED);
      size_t base = cur >= replace_bytes ? (cur - replace_bytes) : 0;
      if (bytes64 > maxmem || base > maxmem - bytes64) return 0;
    }
    t->kind = TLX_FP_BUCKET64;
    t->n = n;
    t->cap = cap64;
    t->lines = cap64 >> 3;
    t->mask = t->lines - 1;
    t->high_at = tlx_high_at(n);
    t->hard_at = tlx_hard_at(n);
    t->buf_bytes = bytes64;
    t->buf = tlx_mmap_zeroed(t->buf_bytes, TLX_REHASH_CHUNK_BYTES, &t->is_mapped);
    if (!t->buf) return 0;
    if (alloc_bytes) __atomic_fetch_add(alloc_bytes, t->buf_bytes, __ATOMIC_RELAXED);
    return 1;
  }
  uint32_t b = TLX_BUCKET48_MIN_BITS;
  while (b < 34u && ((size_t)1ULL << b) * (size_t)TLX_SLOTS_48 < n) {
    b++;
  }
  size_t num_lines = (size_t)1ULL << b;
  size_t cap_slots = num_lines * (size_t)TLX_SLOTS_48;
  size_t buf_bytes = num_lines * sizeof(tlx_line);
  if (alloc_bytes && maxmem != SIZE_MAX && can_spill) {
    size_t cur = __atomic_load_n(alloc_bytes, __ATOMIC_RELAXED);
    size_t base = cur >= replace_bytes ? (cur - replace_bytes) : 0;
    if (buf_bytes > maxmem || base > maxmem - buf_bytes) return 0;
  }
  t->kind = TLX_FP_BUCKET48;
  t->lines = num_lines;
  t->line_bits = b;
  t->mask = num_lines - 1;
  t->cap = cap_slots;
  t->n = cap_slots;
  t->high_at = tlx_high_at(cap_slots);
  t->hard_at = tlx_hard_at(cap_slots);
  uint32_t q_bits = 64u - b;
  t->q_hi_bits = q_bits > 32u ? (q_bits - 32u) : 0u;
  t->q_hi_mask = t->q_hi_bits == 0u ? 0u : (uint16_t)((1u << t->q_hi_bits) - 1u);
  uint32_t tb = (TLX_CLAIM_LIMIT + (1u << t->q_hi_bits) - 1u) >> t->q_hi_bits;
  if (tb < 1u) tb = 1u;
  t->tag_base = (uint16_t)tb;
  t->pub_base = (uint16_t)(t->tag_base << t->q_hi_bits);
  t->d_max_tag = (uint16_t)((1u << (16u - t->q_hi_bits)) - 1u);
  t->d_inline_max = (size_t)(t->d_max_tag - t->tag_base);
  t->buf_bytes = buf_bytes;
  t->buf = tlx_mmap_zeroed(t->buf_bytes, TLX_REHASH_CHUNK_BYTES, &t->is_mapped);
  if (!t->buf) return 0;
  t->ovf = (tlx_overflow *)calloc(1, sizeof(tlx_overflow));
  if (!t->ovf) {
    tlx_munmap_or_free(t->buf, t->buf_bytes, t->is_mapped);
    t->buf = NULL;
    return 0;
  }
  tlx_ovf_init(t->ovf, alloc_bytes, maxmem, can_spill);
  if (alloc_bytes) __atomic_fetch_add(alloc_bytes, t->buf_bytes, __ATOMIC_RELAXED);
  return 1;
}

static void tlx_table_free(tlx_table *t, size_t *alloc_bytes) {
  if (t->buf) {
    tlx_munmap_or_free(t->buf, t->buf_bytes, t->is_mapped);
    if (alloc_bytes) __atomic_fetch_sub(alloc_bytes, t->buf_bytes, __ATOMIC_RELAXED);
    t->buf = NULL;
  }
  if (t->ovf) {
    tlx_ovf_free(t->ovf);
    free(t->ovf);
    t->ovf = NULL;
  }
}

/* --- Slab-allocated flat frontier blocks & TraceLog --- */

#define TLX_SLAB_BYTES (512ULL << 10)

typedef struct tlx_slab {
  struct tlx_slab *next;
  size_t used;
  size_t cap;
  uint8_t *data;
  int is_mapped;
} tlx_slab;

typedef struct {
  uint64_t *words;
  uint64_t *logs;
  uint32_t len;
  uint64_t base_pos;
} tlx_block;

typedef struct {
  tlx_block *items;
  size_t len;
  size_t cap;
  size_t cursor;
  tlx_slab *slabs;
} tlx_block_list;

static void tlx_list_init(tlx_block_list *l) {
  memset(l, 0, sizeof(*l));
}

static void tlx_slab_push_free(tlx_slab **free_list, tlx_slab *s) {
  while (s) {
    tlx_slab *nx = s->next;
    s->used = 0;
    s->next = *free_list;
    *free_list = s;
    s = nx;
  }
}

static void tlx_slab_free_all(tlx_slab *s) {
  while (s) {
    tlx_slab *nx = s->next;
    tlx_munmap_or_free(s->data, s->cap, s->is_mapped);
    free(s);
    s = nx;
  }
}

static uint8_t *tlx_slab_alloc(tlx_block_list *l, tlx_slab **free_list, size_t bytes,
                               size_t *alloc_bytes, size_t maxmem, int can_spill) {
  bytes = (bytes + 63u) & ~(size_t)63u;
  if (l->slabs && l->slabs->used + bytes <= l->slabs->cap) {
    uint8_t *p = l->slabs->data + l->slabs->used;
    l->slabs->used += bytes;
    return p;
  }
  tlx_slab *s = NULL;
  if (*free_list && (*free_list)->cap >= bytes) {
    s = *free_list;
    *free_list = s->next;
    s->used = 0;
  } else {
    size_t cap = bytes > TLX_SLAB_BYTES ? bytes : TLX_SLAB_BYTES;
    if (!tlx_mem_reserve(alloc_bytes, maxmem, can_spill, cap)) return NULL;
    s = (tlx_slab *)malloc(sizeof(tlx_slab));
    if (!s) {
      __atomic_fetch_sub(alloc_bytes, cap, __ATOMIC_RELAXED);
      return NULL;
    }
    s->data = (uint8_t *)tlx_mmap_zeroed(cap, 64, &s->is_mapped);
    if (!s->data) {
      __atomic_fetch_sub(alloc_bytes, cap, __ATOMIC_RELAXED);
      free(s);
      return NULL;
    }
    s->cap = cap;
    s->used = 0;
  }
  s->next = l->slabs;
  l->slabs = s;
  uint8_t *p = s->data;
  s->used = bytes;
  return p;
}

static int tlx_list_push_block(tlx_block_list *l, tlx_block b) {
  if (l->len == l->cap) {
    size_t nc = l->cap ? l->cap * 2 : 64;
    tlx_block *ni = (tlx_block *)realloc(l->items, nc * sizeof(tlx_block));
    if (!ni) return 0;
    l->items = ni;
    l->cap = nc;
  }
  l->items[l->len++] = b;
  return 1;
}

typedef struct {
  uint64_t parent;
  uint64_t fp;
} tlx_log_entry;

typedef struct {
  tlx_log_entry **chunks;
  int *mapped;
  size_t n_chunks;
  size_t cap_chunks;
  size_t len;
} tlx_tracelog;

static void tlx_tracelog_init(tlx_tracelog *tl) {
  memset(tl, 0, sizeof(*tl));
}

static void tlx_tracelog_free(tlx_tracelog *tl) {
  size_t bytes = (size_t)TLX_TRACE_CHUNK_LEN * sizeof(tlx_log_entry);
  for (size_t i = 0; i < tl->n_chunks; i++) {
    tlx_munmap_or_free(tl->chunks[i], bytes, tl->mapped[i]);
  }
  free(tl->chunks);
  free(tl->mapped);
}

static __attribute__((noinline)) tlx_log_entry *tlx_tracelog_grow(
    tlx_tracelog *tl, size_t c, size_t *alloc_bytes, size_t maxmem, int can_spill) {
  if (c >= tl->cap_chunks) {
    size_t nc = tl->cap_chunks ? tl->cap_chunks * 2 : 16;
    tlx_log_entry **arr = (tlx_log_entry **)realloc(tl->chunks, nc * sizeof(tlx_log_entry *));
    int *marr = (int *)realloc(tl->mapped, nc * sizeof(int));
    if (!arr || !marr) {
      if (arr) tl->chunks = arr;
      if (marr) tl->mapped = marr;
      return NULL;
    }
    tl->chunks = arr;
    tl->mapped = marr;
    tl->cap_chunks = nc;
  }
  size_t bytes = (size_t)TLX_TRACE_CHUNK_LEN * sizeof(tlx_log_entry);
  if (!tlx_mem_reserve(alloc_bytes, maxmem, can_spill, bytes)) return NULL;
  int is_mapped = 0;
  tlx_log_entry *ch = NULL;
  if (tl->n_chunks >= 1) {
    /* Use 2 MiB THP-backed mmap once the trace log grows past the first chunk
     * to eliminate hundreds of thousands of 4 KiB minor page faults. */
    ch = (tlx_log_entry *)tlx_mmap_zeroed(bytes, 64, &is_mapped);
  } else {
    ch = (tlx_log_entry *)malloc(bytes);
    is_mapped = 0;
  }
  if (!ch) {
    __atomic_fetch_sub(alloc_bytes, bytes, __ATOMIC_RELAXED);
    return NULL;
  }
  tl->chunks[tl->n_chunks] = ch;
  tl->mapped[tl->n_chunks] = is_mapped;
  tl->n_chunks++;
  return ch;
}

static inline uint64_t tlx_tracelog_push(tlx_tracelog *tl, size_t *alloc_bytes, size_t maxmem, int can_spill,
                                         uint32_t worker_id, uint64_t parent, uint64_t fp) {
  size_t idx = tl->len;
  size_t c = idx >> TLX_TRACE_CHUNK_SHIFT;
  size_t off = idx & TLX_TRACE_CHUNK_MASK;
  if (__builtin_expect(c >= tl->n_chunks, 0)) {
    if (!tlx_tracelog_grow(tl, c, alloc_bytes, maxmem, can_spill)) return TLX_LOG_ERR;
  }
  tl->chunks[c][off].parent = parent;
  tl->chunks[c][off].fp = fp;
  tl->len = idx + 1;
  return ((uint64_t)worker_id << 48) | (uint64_t)idx;
}

/* --- Prefetch ring slot --- */

typedef struct {
  uint64_t words[TLX_WORD_STORAGE];
  uint64_t fp;
  uint64_t parent_log;
  uint32_t parent_idx;
  uint32_t skipped_after;
  uint8_t in_model;
#if TLX_REP_ORDER
  uint64_t parent_pos;
  uint32_t edge_idx;
#endif
} tlx_ring_slot;

#if TLX_REP_ORDER
#define TLX_ORD_SHARDS 256u
#define TLX_ORD_SHARD_MASK (TLX_ORD_SHARDS - 1u)

typedef struct {
  uint64_t fp;
  uint64_t key;
} tlx_ord_slot;

typedef struct __attribute__((aligned(64))) {
  pthread_mutex_t mu;
  tlx_ord_slot *slots;
  size_t cap;
  size_t len;
  int dirty;
} tlx_ord_shard;

typedef struct {
  uint64_t fp;
  uint64_t key;
  uint64_t parent_log;
} tlx_cand;

typedef struct {
  uint64_t key;
  uint32_t wid;
  uint32_t cidx;
} tlx_win_ref;
#endif

/* --- Global engine state --- */

typedef struct __attribute__((aligned(128))) {
  uint64_t val;
} tlx_padded_u64;

typedef struct tlx_global tlx_global;

typedef struct tlx_worker {
  tlx_global *g;
  uint32_t me;
  uint32_t cur_depth;
  uint32_t max_depth;
  uint64_t generated;
  uint64_t distinct_added;
  uint64_t fp_stripe;
  uint64_t fp_quota;
  uint64_t outdegree[32];

  /* Current block being expanded (for action properties & outdegree) */
  const uint64_t *cur_states;
  const uint64_t *cur_logs;
  uint32_t cur_si;
  uint64_t cur_parent_log;
  uint64_t cur_parent_gen;
  uint32_t parent_new[TLX_BLOCK_CAP];

  /* Cross-state L1 prefetch ring */
  tlx_ring_slot ring[TLX_RING_CAP];
  uint32_t ring_head;
  uint32_t ring_tail;

  /* Per-worker exact direct-mapped L2 duplicate filter (normalized non-zero
   * fps already in-flight or in global FpSet; avoids DRAM traffic on hits). */
  uint64_t *seen_cache;

  /* Deferred action violation latch so TLX_ERR/TLX_MISS inside an action
   * always takes precedence over an invariant/action-property violation. */
  int in_action;
  int pending_viol_status;
  uint32_t pending_viol_idx;
  uint64_t pending_viol_log;
  uint32_t viol_parent_idx;

  /* Open next-level flat block */
  uint64_t *out_words;
  uint64_t *out_logs;
  uint32_t out_len;
  tlx_block_list next_list;
  tlx_slab *free_slabs;
  uint64_t next_count;
  uint64_t level_expanded;

  /* Trace log & outside-constraint invariant cache */
  tlx_tracelog log;
  uint64_t *checked_outside;

  /* Init staging */
  uint64_t *init_buf;
  size_t init_len;
  size_t init_cap;

  /* Local stop status */
  int local_status;
  uint32_t cur_block_left;
  uint32_t viol_idx;
  uint64_t viol_log;
#if TLX_REP_ORDER
  uint64_t cur_parent_pos;
  tlx_cand *cands;
  size_t cand_len;
  size_t cand_cap;
  uint64_t *cand_words;
  size_t cand_words_cap;
  tlx_win_ref *wins;
  size_t win_len;
  size_t win_cap;
  int ord_viol_status;
  uint32_t ord_viol_idx;
  uint64_t ord_viol_key;
  uint64_t ord_viol_fp;
  uint64_t ord_viol_plog;
  uint64_t ord_dl_pos;
  uint64_t ord_dl_log;
#endif
} tlx_worker;

struct tlx_global {
  uint32_t n_workers;
  int single_threaded;
  int check_deadlock;
  int fp_fixed;
  int can_spill;
  size_t fp_limit;
  size_t maxmem;
  __attribute__((aligned(128))) size_t alloc_bytes;
  uint64_t train_states;
  uint64_t train_ms;
  uint64_t start_ns;
  uint64_t progress_first_ms;
  uint64_t progress_every_ms;

  /* Active fingerprint table (read-mostly; swapped only at safepoint) */
  __attribute__((aligned(128))) tlx_table table;
  tlx_table next_table;
  /* Isolated on its own cache line to prevent false sharing with table metadata */
  __attribute__((aligned(128))) uint64_t fp_count;
  __attribute__((aligned(128))) int grow_req;
  __attribute__((aligned(128))) int stop;
  tlx_padded_u64 claims[TLX_MAX_CLAIMS];

  /* Safepoint / parallel grow state */
  pthread_mutex_t sp_mu;
  pthread_cond_t sp_cv;
  uint32_t active_workers;
  uint32_t sp_parked;
  uint32_t sp_participants;
  uint32_t sp_rehash_done;
  int sp_phase; /* 0 = normal, 1 = rehashing, 2 = exiting */
  size_t rehash_next;
  size_t rehash_units;
  size_t rehash_unit_slots;
  int rehash_failed;

  /* Outcome latch */
  pthread_mutex_t outcome_mu;
  int status;
  int in_init;
  uint32_t viol_idx;
  uint64_t viol_log;
  uint64_t fp_full_entries;

  /* Level-synchronous BFS barrier & current frontier */
  tlx_block_list *cur_lists;
  uint32_t cur_depth;
  uint64_t cur_level_states;
  int solo_level;
  int all_done;
  int workers_ready;
  pthread_mutex_t bar_mu;
  pthread_cond_t bar_cv;
  uint32_t bar_arrived;
  uint64_t bar_gen;

  /* Worker handles */
  tlx_worker *workers;

  /* Stats */
  uint64_t init_generated;
  uint64_t init_distinct;
#if TLX_REP_ORDER
  int rep_order;
  tlx_ord_shard ord_shards[TLX_ORD_SHARDS];
  size_t *ord_counts;
  size_t ord_counts_cap;
  tlx_win_ref *ord_sorted;
  size_t ord_sorted_cap;
  size_t ord_total_win;
  size_t ord_chunk;
#endif
};

static inline uint64_t tlx_now_ns(void) {
  struct timespec ts;
  clock_gettime(CLOCK_MONOTONIC, &ts);
  return (uint64_t)ts.tv_sec * 1000000000ULL + (uint64_t)ts.tv_nsec;
}

static inline void tlx_record_outcome(tlx_global *g, int status, int in_init, uint32_t viol_idx, uint64_t viol_log) {
  if (__atomic_load_n(&g->stop, __ATOMIC_RELAXED)) return;
  pthread_mutex_lock(&g->outcome_mu);
  if (!g->stop) {
    g->status = status;
    g->in_init = in_init;
    g->viol_idx = viol_idx;
    g->viol_log = viol_log;
    if (status == TLX_ST_FP_FULL) {
      g->fp_full_entries = g->table.hard_at;
    }
    __atomic_store_n(&g->stop, 1, __ATOMIC_RELEASE);
  }
  pthread_mutex_unlock(&g->outcome_mu);
}

/* --- FpSet Wait-Free Helping & Rehash --- */

static inline void tlx_fp_prefetch(const tlx_table *t, uint64_t fp) {
  if (__builtin_expect(t->kind == TLX_FP_BUCKET64, 1)) {
    const tlx_line64 *ln = (const tlx_line64 *)t->buf + ((size_t)fp & t->mask);
    __builtin_prefetch(ln, 1, 3);
  } else if (t->kind == TLX_FP_BUCKET48) {
    const tlx_line *ln = (const tlx_line *)t->buf + ((size_t)fp & t->mask);
    __builtin_prefetch(ln, 1, 3);
  } else {
    /* DirectBitset: caller passes raw state word s[0] as fp */
    const uint64_t *bits = (const uint64_t *)t->buf;
    __builtin_prefetch(&bits[fp >> 6], 1, 3);
  }
}

static __attribute__((noinline)) uint16_t tlx_help_claim(tlx_global *g, tlx_line *ln, size_t pos) {
  uint16_t cur = tlx_hi_load(ln, pos, __ATOMIC_ACQUIRE);
  if (cur == TLX_EMPTY_HI || cur >= TLX_CLAIM_LIMIT) return cur;
  uint64_t p = __atomic_load_n(&g->claims[cur - 1].val, __ATOMIC_ACQUIRE);
  uint16_t now = tlx_hi_load(ln, pos, __ATOMIC_ACQUIRE);
  if (now != cur) return now;
  uint16_t want_hi = (uint16_t)(p >> 32);
  uint32_t want_lo = (uint32_t)p;
  __atomic_store_n(&ln->lo[pos], want_lo, __ATOMIC_RELAXED);
  uint16_t actual = cur;
  if (tlx_hi_cas(ln, pos, cur, want_hi, &actual, __ATOMIC_ACQ_REL, __ATOMIC_ACQUIRE)) {
    return want_hi;
  }
  return actual;
}

static int tlx_table_place_exclusive(tlx_table *dst, uint64_t fp) {
  if (dst->kind == TLX_FP_BUCKET64) {
    tlx_line64 *lines = (tlx_line64 *)dst->buf;
    size_t mask = dst->mask;
    size_t cur_line = (size_t)fp & mask;
    for (size_t d_line = 0; d_line < dst->lines; d_line++) {
      tlx_line64 *ln = &lines[cur_line];
      for (size_t pos = 0; pos < 8; pos++) {
        uint64_t zero = 0;
        if (__atomic_load_n(&ln->slots[pos], __ATOMIC_RELAXED) == 0 &&
            __atomic_compare_exchange_n(&ln->slots[pos], &zero, fp, 0, __ATOMIC_RELAXED, __ATOMIC_RELAXED)) {
          return 1;
        }
      }
      cur_line = (cur_line + 1) & mask;
    }
    return 0;
  }
  tlx_line *lines = (tlx_line *)dst->buf;
  size_t mask = dst->mask;
  size_t line_idx = (size_t)fp & mask;
  uint64_t q = fp >> dst->line_bits;
  uint32_t q_lo = (uint32_t)q;
  uint16_t q_hi = (uint16_t)(q >> 32);
  size_t cur_line = line_idx;
  for (size_t d_line = 0; d_line < dst->lines; d_line++) {
    tlx_line *ln = &lines[cur_line];
    for (size_t pos = 0; pos < TLX_SLOTS_48; pos++) {
      if (tlx_hi_load(ln, pos, __ATOMIC_RELAXED) == TLX_EMPTY_HI) {
        if (tlx_hi_cas(ln, pos, TLX_EMPTY_HI, TLX_PLACE_CLAIM_HI, NULL, __ATOMIC_RELAXED, __ATOMIC_RELAXED)) {
          uint32_t lo_val = q_lo;
          uint16_t want;
          if (d_line < dst->d_inline_max) {
            want = (uint16_t)(((dst->tag_base + (uint16_t)d_line) << dst->q_hi_bits) | q_hi);
          } else {
            if (!tlx_ovf_push(dst->ovf, fp, &lo_val)) return 0;
            want = (uint16_t)((dst->d_max_tag << dst->q_hi_bits) | q_hi);
          }
          __atomic_store_n(&ln->lo[pos], lo_val, __ATOMIC_RELAXED);
          tlx_hi_cas(ln, pos, TLX_PLACE_CLAIM_HI, want, NULL, __ATOMIC_RELAXED, __ATOMIC_RELAXED);
          return 1;
        }
      }
    }
    cur_line = (cur_line + 1) & mask;
  }
  return 0;
}

static int tlx_rehash_range(tlx_global *g, const tlx_table *old_t, tlx_table *new_t, size_t lo, size_t hi) {
  if (old_t->kind == TLX_FP_BUCKET64) {
    if (hi > old_t->lines) hi = old_t->lines;
    if (lo >= hi) return 1;
    const tlx_line64 *lines = (const tlx_line64 *)old_t->buf;
    for (size_t l = lo; l < hi; l++) {
      if (__builtin_expect(__atomic_load_n(&g->rehash_failed, __ATOMIC_RELAXED), 0)) return 0;
      const tlx_line64 *ln = &lines[l];
      for (size_t pos = 0; pos < 8; pos++) {
        uint64_t fp = ln->slots[pos];
        if (fp != 0 && !tlx_table_place_exclusive(new_t, fp)) {
          __atomic_store_n(&g->rehash_failed, 1, __ATOMIC_RELEASE);
          return 0;
        }
      }
    }
    tlx_discard_range(old_t->buf, old_t->buf_bytes, old_t->is_mapped, lo * sizeof(tlx_line64), hi * sizeof(tlx_line64));
    return 1;
  }
  if (hi > old_t->lines) hi = old_t->lines;
  if (lo >= hi) return 1;
  const tlx_line *lines = (const tlx_line *)old_t->buf;
  for (size_t l = lo; l < hi; l++) {
    if (__builtin_expect(__atomic_load_n(&g->rehash_failed, __ATOMIC_RELAXED), 0)) return 0;
    const tlx_line *ln = &lines[l];
    for (size_t pos = 0; pos < TLX_SLOTS_48; pos++) {
      uint16_t h = tlx_hi_get_st(ln, pos);
      if (h == TLX_EMPTY_HI) continue;
      uint32_t lo_val = ln->lo[pos];
      uint16_t tag = h >> old_t->q_hi_bits;
      uint64_t fp;
      if (tag == old_t->d_max_tag) {
        fp = tlx_ovf_get(old_t->ovf, lo_val);
      } else {
        size_t d_line = (size_t)(tag - old_t->tag_base);
        fp = tlx_reconstruct_bucket48(old_t, l, d_line, h, lo_val);
      }
      if (!tlx_table_place_exclusive(new_t, fp)) {
        __atomic_store_n(&g->rehash_failed, 1, __ATOMIC_RELEASE);
        return 0;
      }
    }
  }
  tlx_discard_range(old_t->buf, old_t->buf_bytes, old_t->is_mapped, lo * sizeof(tlx_line), hi * sizeof(tlx_line));
  return 1;
}

static size_t tlx_next_table_size(const tlx_global *g) {
  size_t old_n = g->table.n;
  size_t next_n = (old_n >= (4ULL << 20) && old_n <= (SIZE_MAX / 32u) && old_n * 32ULL <= g->maxmem / 8)
                      ? (old_n * 4)
                      : (old_n * 2);
  if (next_n > g->fp_limit) next_n = g->fp_limit;
  if (next_n >= TLX_BUCKET48_MIN_SLOTS && next_n > old_n) {
    size_t cap64 = tlx_next_pow2(next_n);
    if (cap64 * sizeof(uint64_t) > g->maxmem / 2) {
      uint32_t b = TLX_BUCKET48_MIN_BITS;
      while (b < 34u && ((size_t)1ULL << b) * (size_t)TLX_SLOTS_48 < next_n) b++;
      size_t cap_slots = ((size_t)1ULL << b) * (size_t)TLX_SLOTS_48;
      if (cap_slots > g->fp_limit && b > TLX_BUCKET48_MIN_BITS) {
        size_t smaller = ((size_t)1ULL << (b - 1u)) * (size_t)TLX_SLOTS_48;
        if (smaller > old_n) return smaller;
      }
    }
  }
  return next_n;
}

static void tlx_sp_begin_grow_locked(tlx_global *g) {
  size_t old_n = g->table.n;
  size_t next_n = tlx_next_table_size(g);
  if (next_n <= old_n) {
    /* Cannot grow further: clear grow_req; hard_at will decide FP_FULL or FALLBACK */
    __atomic_store_n(&g->grow_req, 0, __ATOMIC_RELEASE);
    g->sp_phase = 2;
    g->sp_rehash_done = g->sp_parked;
    pthread_cond_broadcast(&g->sp_cv);
    return;
  }
  if (!tlx_table_init(&g->next_table, next_n, 0, g->maxmem, g->can_spill, &g->alloc_bytes, g->table.buf_bytes)) {
    tlx_record_outcome(g, TLX_ST_FALLBACK, 0, 0, TLX_NO_PARENT);
    __atomic_store_n(&g->grow_req, 0, __ATOMIC_RELEASE);
    g->sp_phase = 2;
    g->sp_rehash_done = g->sp_parked;
    pthread_cond_broadcast(&g->sp_cv);
    return;
  }
  size_t unit_size = TLX_REHASH_CHUNK_BYTES / 64u;
  size_t total_units = g->table.lines;
  if (unit_size < 4096) unit_size = 4096;
  g->rehash_unit_slots = unit_size;
  g->rehash_units = (total_units + unit_size - 1) / unit_size;
  g->rehash_next = 0;
  __atomic_store_n(&g->rehash_failed, 0, __ATOMIC_RELAXED);
  g->sp_rehash_done = 0;
  g->sp_participants = g->sp_parked;
  g->sp_phase = 1;
  pthread_cond_broadcast(&g->sp_cv);
}

static __attribute__((noinline)) void tlx_sp_park(tlx_global *g) {
  if (g->single_threaded) {
    if (!g->grow_req) return;
    size_t old_n = g->table.n;
    size_t next_n = tlx_next_table_size(g);
    if (next_n <= old_n) {
      g->grow_req = 0;
      return;
    }
    if (!tlx_table_init(&g->next_table, next_n, 0, g->maxmem, g->can_spill, &g->alloc_bytes, g->table.buf_bytes)) {
      tlx_record_outcome(g, TLX_ST_FALLBACK, 0, 0, TLX_NO_PARENT);
      g->grow_req = 0;
      return;
    }
    g->rehash_failed = 0;
    size_t total = g->table.lines;
    size_t unit = TLX_REHASH_CHUNK_BYTES / 64u;
    for (size_t lo = 0; lo < total; lo += unit) {
      if (!tlx_rehash_range(g, &g->table, &g->next_table, lo, lo + unit)) break;
    }
    if (g->rehash_failed) {
      tlx_table_free(&g->next_table, &g->alloc_bytes);
      memset(&g->next_table, 0, sizeof(g->next_table));
      tlx_record_outcome(g, TLX_ST_FALLBACK, 0, 0, TLX_NO_PARENT);
    } else {
      tlx_table_free(&g->table, &g->alloc_bytes);
      g->table = g->next_table;
      memset(&g->next_table, 0, sizeof(g->next_table));
    }
    g->grow_req = 0;
    return;
  }
  pthread_mutex_lock(&g->sp_mu);
  while (g->sp_phase != 0) {
    pthread_cond_wait(&g->sp_cv, &g->sp_mu);
  }
  if (!__atomic_load_n(&g->grow_req, __ATOMIC_ACQUIRE)) {
    pthread_mutex_unlock(&g->sp_mu);
    return;
  }
  g->sp_parked++;
  if (g->sp_parked == g->active_workers) {
    tlx_sp_begin_grow_locked(g);
  } else {
    while (g->sp_phase == 0) {
      pthread_cond_wait(&g->sp_cv, &g->sp_mu);
    }
  }
  int phase = g->sp_phase;
  pthread_mutex_unlock(&g->sp_mu);

  if (phase == 1) {
    for (;;) {
      size_t u = __atomic_fetch_add(&g->rehash_next, 1, __ATOMIC_RELAXED);
      if (u >= g->rehash_units) break;
      size_t lo = u * g->rehash_unit_slots;
      size_t hi = lo + g->rehash_unit_slots;
      if (!tlx_rehash_range(g, &g->table, &g->next_table, lo, hi)) break;
    }
    pthread_mutex_lock(&g->sp_mu);
    g->sp_rehash_done++;
    if (g->sp_rehash_done == g->sp_participants) {
      if (__atomic_load_n(&g->rehash_failed, __ATOMIC_ACQUIRE)) {
        tlx_table_free(&g->next_table, &g->alloc_bytes);
        memset(&g->next_table, 0, sizeof(g->next_table));
        tlx_record_outcome(g, TLX_ST_FALLBACK, 0, 0, TLX_NO_PARENT);
      } else {
        tlx_table_free(&g->table, &g->alloc_bytes);
        g->table = g->next_table;
        memset(&g->next_table, 0, sizeof(g->next_table));
      }
      __atomic_store_n(&g->grow_req, 0, __ATOMIC_RELEASE);
      g->sp_phase = 2;
      pthread_cond_broadcast(&g->sp_cv);
    } else {
      while (g->sp_phase == 1) {
        pthread_cond_wait(&g->sp_cv, &g->sp_mu);
      }
    }
  } else {
    pthread_mutex_lock(&g->sp_mu);
  }
  g->sp_parked--;
  if (g->sp_parked == 0) {
    g->sp_phase = 0;
    pthread_cond_broadcast(&g->sp_cv);
  }
  pthread_mutex_unlock(&g->sp_mu);
}

static void tlx_sp_leave(tlx_global *g) {
  if (g->single_threaded) return;
  pthread_mutex_lock(&g->sp_mu);
  while (g->sp_phase != 0) {
    pthread_cond_wait(&g->sp_cv, &g->sp_mu);
  }
  g->active_workers--;
  if (__atomic_load_n(&g->grow_req, __ATOMIC_ACQUIRE) && g->active_workers > 0 && g->sp_parked == g->active_workers) {
    tlx_sp_begin_grow_locked(g);
  }
  pthread_mutex_unlock(&g->sp_mu);
}

/* Returns: 1 = newly inserted, 0 = duplicate, -1 = full/stopped */
static __attribute__((noinline)) int tlx_fp_insert_bucket64_st_slow(tlx_table *t, uint64_t fp, size_t cur_line) {
  tlx_line64 *lines = (tlx_line64 *)t->buf;
  size_t mask = t->mask;
  for (size_t d_line = 1; d_line < t->lines; d_line++) {
    tlx_line64 *ln = &lines[cur_line];
    for (size_t pos = 0; pos < 8; pos++) {
      uint64_t cur = ln->slots[pos];
      if (cur == fp) return 0;
      if (cur == 0) { ln->slots[pos] = fp; return 1; }
    }
    cur_line = (cur_line + 1) & mask;
  }
  return -1;
}

static inline int tlx_fp_insert_bucket64_st(tlx_table *t, uint64_t fp) {
  size_t line_idx = (size_t)fp & t->mask;
  tlx_line64 *ln = (tlx_line64 *)t->buf + line_idx;
#ifdef __AVX2__
  __m256i v0 = _mm256_load_si256((const __m256i *)&ln->slots[0]);
  __m256i v1 = _mm256_load_si256((const __m256i *)&ln->slots[4]);
  __m256i vfp = _mm256_set1_epi64x((long long)fp);
  __m256i eq = _mm256_or_si256(_mm256_cmpeq_epi64(v0, vfp), _mm256_cmpeq_epi64(v1, vfp));
  if (__builtin_expect(!_mm256_testz_si256(eq, eq), 1)) return 0;
  __m256i vz = _mm256_setzero_si256();
  int z0 = _mm256_movemask_pd(_mm256_castsi256_pd(_mm256_cmpeq_epi64(v0, vz)));
  if (z0 != 0) { ln->slots[__builtin_ctz((uint32_t)z0)] = fp; return 1; }
  int z1 = _mm256_movemask_pd(_mm256_castsi256_pd(_mm256_cmpeq_epi64(v1, vz)));
  if (z1 != 0) { ln->slots[4 + __builtin_ctz((uint32_t)z1)] = fp; return 1; }
#else
  for (size_t pos = 0; pos < 8; pos++) {
    uint64_t cur = ln->slots[pos];
    if (cur == fp) return 0;
    if (cur == 0) { ln->slots[pos] = fp; return 1; }
  }
#endif
  return tlx_fp_insert_bucket64_st_slow(t, fp, (line_idx + 1) & t->mask);
}

static __attribute__((noinline)) int tlx_fp_insert_bucket48_st_slow(
    tlx_table *t, uint64_t fp, size_t line_idx, uint32_t q_lo, uint16_t q_hi) {
  tlx_line *lines = (tlx_line *)t->buf;
  size_t mask = t->mask;
  size_t cur_line = (line_idx + 1) & mask;
  for (size_t d_line = 1; d_line < t->lines; d_line++) {
    tlx_line *ln = &lines[cur_line];
    int is_inline = (d_line < t->d_inline_max);
    uint16_t want = is_inline ? (uint16_t)(((t->tag_base + (uint16_t)d_line) << t->q_hi_bits) | q_hi)
                              : (uint16_t)((t->d_max_tag << t->q_hi_bits) | q_hi);
#ifdef __SSE2__
    __m128i v = _mm_load_si128((const __m128i *)ln->hi_w);
    __m128i vw = _mm_set1_epi16((short)want);
    __m128i eq = _mm_or_si128(_mm_cmpeq_epi16(v, vw), _mm_cmpeq_epi16(v, _mm_setzero_si128()));
    uint32_t m16 = (uint32_t)_mm_movemask_epi8(eq);
    while (m16 != 0) {
      uint32_t pos = (uint32_t)__builtin_ctz(m16) >> 1;
      uint16_t x = tlx_hi_get_st(ln, pos);
      if (x == TLX_EMPTY_HI) {
        if (is_inline) {
          ln->lo[pos] = q_lo;
        } else {
          uint32_t oi = 0;
          if (!tlx_ovf_push(t->ovf, fp, &oi)) return -1;
          ln->lo[pos] = oi;
        }
        tlx_hi_set_st(ln, pos, want);
        return 1;
      }
      if (is_inline ? (ln->lo[pos] == q_lo) : (tlx_ovf_get(t->ovf, ln->lo[pos]) == fp)) return 0;
      m16 &= ~(3u << (pos * 2));
    }
    for (uint32_t pos = 8; pos < TLX_SLOTS_48; pos++) {
      uint16_t x = tlx_hi_get_st(ln, pos);
      if (x == TLX_EMPTY_HI) {
        if (is_inline) {
          ln->lo[pos] = q_lo;
        } else {
          uint32_t oi = 0;
          if (!tlx_ovf_push(t->ovf, fp, &oi)) return -1;
          ln->lo[pos] = oi;
        }
        tlx_hi_set_st(ln, pos, want);
        return 1;
      }
      if (x == want && (is_inline ? (ln->lo[pos] == q_lo) : (tlx_ovf_get(t->ovf, ln->lo[pos]) == fp))) return 0;
    }
#else
    for (uint32_t pos = 0; pos < TLX_SLOTS_48; pos++) {
      uint16_t x = tlx_hi_get_st(ln, pos);
      if (x == TLX_EMPTY_HI) {
        if (is_inline) {
          ln->lo[pos] = q_lo;
        } else {
          uint32_t oi = 0;
          if (!tlx_ovf_push(t->ovf, fp, &oi)) return -1;
          ln->lo[pos] = oi;
        }
        tlx_hi_set_st(ln, pos, want);
        return 1;
      }
      if (x == want && (is_inline ? (ln->lo[pos] == q_lo) : (tlx_ovf_get(t->ovf, ln->lo[pos]) == fp))) return 0;
    }
#endif
    cur_line = (cur_line + 1) & mask;
  }
  return -1;
}

static inline int tlx_fp_insert_bucket48_st(tlx_table *t, uint64_t fp) {
  size_t line_idx = (size_t)fp & t->mask;
  uint64_t q = fp >> t->line_bits;
  uint32_t q_lo = (uint32_t)q;
  uint16_t q_hi = (uint16_t)(q >> 32);
  uint16_t want = (uint16_t)(t->pub_base | q_hi);
  tlx_line *ln = (tlx_line *)t->buf + line_idx;
#ifdef __SSE2__
  __m128i v = _mm_load_si128((const __m128i *)ln->hi_w);
  __m128i vw = _mm_set1_epi16((short)want);
  uint32_t m16 = (uint32_t)_mm_movemask_epi8(_mm_cmpeq_epi16(v, vw));
  if (__builtin_expect(m16 != 0, 1)) {
    do {
      uint32_t pos = (uint32_t)__builtin_ctz(m16) >> 1;
      if (__builtin_expect(ln->lo[pos] == q_lo, 1)) return 0;
      m16 &= ~(3u << (pos * 2));
    } while (m16 != 0);
  }
  uint64_t w2 = ln->hi_w[2];
  uint16_t h8 = (uint16_t)w2, h9 = (uint16_t)(w2 >> 16);
  if (h8 == want && ln->lo[8] == q_lo) return 0;
  if (h9 == want && ln->lo[9] == q_lo) return 0;
  /* Fast home-line empty-slot insert when not full */
  uint32_t z16 = (uint32_t)_mm_movemask_epi8(_mm_cmpeq_epi16(v, _mm_setzero_si128()));
  if (__builtin_expect(z16 != 0, 1)) {
    uint32_t pos = (uint32_t)__builtin_ctz(z16) >> 1;
    ln->lo[pos] = q_lo;
    tlx_hi_set_st(ln, pos, want);
    return 1;
  }
  if (h8 == TLX_EMPTY_HI) { ln->lo[8] = q_lo; tlx_hi_set_st(ln, 8, want); return 1; }
  if (h9 == TLX_EMPTY_HI) { ln->lo[9] = q_lo; tlx_hi_set_st(ln, 9, want); return 1; }
#else
  for (uint32_t pos = 0; pos < TLX_SLOTS_48; pos++) {
    uint16_t x = tlx_hi_get_st(ln, pos);
    if (x == want && ln->lo[pos] == q_lo) return 0;
    if (x == TLX_EMPTY_HI) { ln->lo[pos] = q_lo; tlx_hi_set_st(ln, pos, want); return 1; }
  }
#endif
  return tlx_fp_insert_bucket48_st_slow(t, fp, line_idx, q_lo, q_hi);
}

static __attribute__((noinline)) int tlx_fp_insert_bucket64_mt_slow(
    tlx_table *t, uint64_t fp, size_t cur_line, size_t start_pos) {
  tlx_line64 *lines = (tlx_line64 *)t->buf;
  size_t mask = t->mask;
  for (size_t d_line = 0; d_line < t->lines; d_line++) {
    tlx_line64 *ln = &lines[cur_line];
    for (size_t pos = start_pos; pos < 8; pos++) {
      uint64_t cur = __atomic_load_n(&ln->slots[pos], __ATOMIC_RELAXED);
      if (cur == fp) return 0;
      if (cur == 0) {
        uint64_t zero = 0;
        if (__atomic_compare_exchange_n(&ln->slots[pos], &zero, fp, 0, __ATOMIC_RELAXED, __ATOMIC_RELAXED)) {
          return 1;
        }
        if (zero == fp) return 0;
      }
    }
    cur_line = (cur_line + 1) & mask;
    start_pos = 0;
  }
  return -1;
}

static inline int tlx_fp_insert_bucket64_mt(tlx_table *t, uint64_t fp) {
  size_t line_idx = (size_t)fp & t->mask;
  tlx_line64 *ln = (tlx_line64 *)t->buf + line_idx;
  uint64_t s0 = __atomic_load_n(&ln->slots[0], __ATOMIC_RELAXED);
  uint64_t s1 = __atomic_load_n(&ln->slots[1], __ATOMIC_RELAXED);
  uint64_t s2 = __atomic_load_n(&ln->slots[2], __ATOMIC_RELAXED);
  uint64_t s3 = __atomic_load_n(&ln->slots[3], __ATOMIC_RELAXED);
  uint64_t s4 = __atomic_load_n(&ln->slots[4], __ATOMIC_RELAXED);
  uint64_t s5 = __atomic_load_n(&ln->slots[5], __ATOMIC_RELAXED);
  uint64_t s6 = __atomic_load_n(&ln->slots[6], __ATOMIC_RELAXED);
  uint64_t s7 = __atomic_load_n(&ln->slots[7], __ATOMIC_RELAXED);
#ifdef __AVX2__
  __m256i v0 = _mm256_set_epi64x((long long)s3, (long long)s2, (long long)s1, (long long)s0);
  __m256i v1 = _mm256_set_epi64x((long long)s7, (long long)s6, (long long)s5, (long long)s4);
  __m256i vfp = _mm256_set1_epi64x((long long)fp);
  __m256i eq = _mm256_or_si256(_mm256_cmpeq_epi64(v0, vfp), _mm256_cmpeq_epi64(v1, vfp));
  if (__builtin_expect(!_mm256_testz_si256(eq, eq), 1)) return 0;
  __m256i vz = _mm256_setzero_si256();
  int z0 = _mm256_movemask_pd(_mm256_castsi256_pd(_mm256_cmpeq_epi64(v0, vz)));
  int z1 = _mm256_movemask_pd(_mm256_castsi256_pd(_mm256_cmpeq_epi64(v1, vz)));
  uint32_t z = (uint32_t)z0 | ((uint32_t)z1 << 4);
  if (__builtin_expect(z != 0, 1)) {
    uint32_t pos = (uint32_t)__builtin_ctz(z);
    uint64_t zero = 0;
    if (__builtin_expect(__atomic_compare_exchange_n(&ln->slots[pos], &zero, fp, 0, __ATOMIC_RELAXED, __ATOMIC_RELAXED), 1)) {
      return 1;
    }
    if (zero == fp) return 0;
    return tlx_fp_insert_bucket64_mt_slow(t, fp, line_idx, pos + 1);
  }
#else
  uint64_t ss[8] = {s0, s1, s2, s3, s4, s5, s6, s7};
  for (size_t pos = 0; pos < 8; pos++) {
    if (ss[pos] == fp) return 0;
  }
  for (size_t pos = 0; pos < 8; pos++) {
    if (ss[pos] == 0) {
      uint64_t zero = 0;
      if (__atomic_compare_exchange_n(&ln->slots[pos], &zero, fp, 0, __ATOMIC_RELAXED, __ATOMIC_RELAXED)) return 1;
      if (zero == fp) return 0;
      return tlx_fp_insert_bucket64_mt_slow(t, fp, line_idx, pos + 1);
    }
  }
#endif
  return tlx_fp_insert_bucket64_mt_slow(t, fp, (line_idx + 1) & t->mask, 0);
}

static inline int tlx_fp_resolve_mt(tlx_global *g, tlx_table *t, tlx_line *ln, size_t pos, uint16_t cur,
                                    uint16_t want, uint64_t fp, uint32_t q_lo, uint16_t cid, int is_inline,
                                    int *has_ovf, uint32_t *ovf_idx) {
  if (cur != TLX_EMPTY_HI && cur < TLX_CLAIM_LIMIT) {
    cur = tlx_help_claim(g, ln, pos);
  }
  if (cur == want) {
    uint32_t lo = __atomic_load_n(&ln->lo[pos], __ATOMIC_RELAXED);
    if (is_inline ? (lo == q_lo) : (tlx_ovf_get(t->ovf, lo) == fp)) return 0;
    return 2; /* continue */
  }
  if (cur != TLX_EMPTY_HI) return 2;
  uint32_t lo_val;
  if (is_inline) {
    lo_val = q_lo;
  } else if (*has_ovf) {
    lo_val = *ovf_idx;
  } else {
    if (!tlx_ovf_push(t->ovf, fp, ovf_idx)) return -1;
    *has_ovf = 1;
    lo_val = *ovf_idx;
  }
  uint64_t claim = (((uint64_t)want) << 32) | (uint64_t)lo_val;
  __atomic_store_n(&g->claims[cid - 1].val, claim, __ATOMIC_RELEASE);
  uint16_t other = TLX_EMPTY_HI;
  if (tlx_hi_cas(ln, pos, TLX_EMPTY_HI, cid, &other, __ATOMIC_ACQ_REL, __ATOMIC_ACQUIRE)) {
    __atomic_store_n(&ln->lo[pos], lo_val, __ATOMIC_RELAXED);
    tlx_hi_cas(ln, pos, cid, want, NULL, __ATOMIC_RELEASE, __ATOMIC_RELAXED);
    return 1;
  }
  if (other != TLX_EMPTY_HI && other < TLX_CLAIM_LIMIT) {
    other = tlx_help_claim(g, ln, pos);
  }
  if (other == want) {
    uint32_t lo = __atomic_load_n(&ln->lo[pos], __ATOMIC_RELAXED);
    if (is_inline ? (lo == q_lo) : (tlx_ovf_get(t->ovf, lo) == fp)) return 0;
  }
  return 2;
}

static __attribute__((noinline)) int tlx_fp_insert_bucket48_mt_slow(
    tlx_global *g, tlx_table *t, uint64_t fp, uint16_t cid, size_t line_idx, uint32_t q_lo, uint16_t q_hi) {
  tlx_line *lines = (tlx_line *)t->buf;
  size_t mask = t->mask;
  size_t cur_line = line_idx;
  int has_ovf = 0;
  uint32_t ovf_idx = 0;
#ifdef __SSE2__
  const __m128i v_pub_mask = _mm_set1_epi16((short)(uint16_t)(~(TLX_CLAIM_LIMIT - 1u)));
  const __m128i v_zero = _mm_setzero_si128();
#endif

  for (size_t d_line = 0; d_line < t->lines; d_line++) {
    tlx_line *ln = &lines[cur_line];
    int is_inline = (d_line < t->d_inline_max);
    uint16_t want = is_inline ? (uint16_t)(((t->tag_base + (uint16_t)d_line) << t->q_hi_bits) | q_hi)
                              : (uint16_t)((t->d_max_tag << t->q_hi_bits) | q_hi);
    uint64_t w0 = __atomic_load_n(&ln->hi_w[0], __ATOMIC_ACQUIRE);
    uint64_t w1 = __atomic_load_n(&ln->hi_w[1], __ATOMIC_ACQUIRE);
#ifdef __SSE2__
    __m128i v = _mm_set_epi64x((long long)w1, (long long)w0);
    __m128i vw = _mm_set1_epi16((short)want);
    __m128i match = _mm_or_si128(_mm_cmpeq_epi16(v, vw),
                                 _mm_cmpeq_epi16(_mm_and_si128(v, v_pub_mask), v_zero));
    uint32_t m16 = (uint32_t)_mm_movemask_epi8(match);
    while (m16 != 0) {
      uint32_t pos = (uint32_t)__builtin_ctz(m16) >> 1;
      uint16_t cur = (uint16_t)(((pos < 4 ? w0 : w1) >> ((pos & 3u) * 16u)));
      if (cur == want) {
        uint32_t lo = __atomic_load_n(&ln->lo[pos], __ATOMIC_RELAXED);
        if (is_inline ? (lo == q_lo) : (tlx_ovf_get(t->ovf, lo) == fp)) return 0;
      } else if (cur < TLX_CLAIM_LIMIT) {
        int r = tlx_fp_resolve_mt(g, t, ln, pos, cur, want, fp, q_lo, cid, is_inline, &has_ovf, &ovf_idx);
        if (r != 2) return r;
      }
      m16 &= ~(3u << (pos * 2));
    }
    uint64_t w2 = __atomic_load_n(&ln->hi_w[2], __ATOMIC_ACQUIRE);
    for (uint32_t pos = 8; pos < TLX_SLOTS_48; pos++) {
      uint16_t cur = (uint16_t)(w2 >> ((pos & 3u) * 16u));
      if (cur == want) {
        uint32_t lo = __atomic_load_n(&ln->lo[pos], __ATOMIC_RELAXED);
        if (is_inline ? (lo == q_lo) : (tlx_ovf_get(t->ovf, lo) == fp)) return 0;
      } else if (cur < TLX_CLAIM_LIMIT) {
        int r = tlx_fp_resolve_mt(g, t, ln, pos, cur, want, fp, q_lo, cid, is_inline, &has_ovf, &ovf_idx);
        if (r != 2) return r;
      }
    }
#else
    uint64_t w2 = __atomic_load_n(&ln->hi_w[2], __ATOMIC_ACQUIRE);
    uint64_t ws[3] = {w0, w1, w2};
    for (uint32_t pos = 0; pos < TLX_SLOTS_48; pos++) {
      uint16_t cur = (uint16_t)(ws[pos >> 2] >> ((pos & 3u) * 16u));
      if (cur == want || cur < TLX_CLAIM_LIMIT) {
        int r = tlx_fp_resolve_mt(g, t, ln, pos, cur, want, fp, q_lo, cid, is_inline, &has_ovf, &ovf_idx);
        if (r != 2) return r;
      }
    }
#endif
    cur_line = (cur_line + 1) & mask;
  }
  return -1;
}

static inline int tlx_fp_insert_bucket48_mt(tlx_global *g, tlx_table *t, uint64_t fp, uint16_t cid) {
  size_t line_idx = (size_t)fp & t->mask;
  uint64_t q = fp >> t->line_bits;
  uint32_t q_lo = (uint32_t)q;
  uint16_t q_hi = (uint16_t)(q >> 32);
  uint16_t want = (uint16_t)(t->pub_base | q_hi);
  tlx_line *ln = (tlx_line *)t->buf + line_idx;
  uint64_t w0 = __atomic_load_n(&ln->hi_w[0], __ATOMIC_ACQUIRE);
  uint64_t w1 = __atomic_load_n(&ln->hi_w[1], __ATOMIC_ACQUIRE);
#ifdef __SSE2__
  __m128i v = _mm_set_epi64x((long long)w1, (long long)w0);
  __m128i vw = _mm_set1_epi16((short)want);
  uint32_t m16 = (uint32_t)_mm_movemask_epi8(_mm_cmpeq_epi16(v, vw));
  if (__builtin_expect(m16 != 0, 1)) {
    do {
      uint32_t pos = (uint32_t)__builtin_ctz(m16) >> 1;
      if (__builtin_expect(__atomic_load_n(&ln->lo[pos], __ATOMIC_RELAXED) == q_lo, 1)) return 0;
      m16 &= ~(3u << (pos * 2));
    } while (m16 != 0);
  }
  uint64_t w2 = __atomic_load_n(&ln->hi_w[2], __ATOMIC_ACQUIRE);
  if ((uint16_t)w2 == want && __atomic_load_n(&ln->lo[8], __ATOMIC_RELAXED) == q_lo) return 0;
  if ((uint16_t)(w2 >> 16) == want && __atomic_load_n(&ln->lo[9], __ATOMIC_RELAXED) == q_lo) return 0;
#else
  uint64_t w2 = __atomic_load_n(&ln->hi_w[2], __ATOMIC_ACQUIRE);
  uint64_t ws[3] = {w0, w1, w2};
  for (uint32_t pos = 0; pos < TLX_SLOTS_48; pos++) {
    uint16_t cur = (uint16_t)(ws[pos >> 2] >> ((pos & 3u) * 16u));
    if (cur == want && __atomic_load_n(&ln->lo[pos], __ATOMIC_RELAXED) == q_lo) return 0;
  }
#endif
  return tlx_fp_insert_bucket48_mt_slow(g, t, fp, cid, line_idx, q_lo, q_hi);
}

static __attribute__((noinline)) int tlx_fp_contains(tlx_global *g, tlx_table *t, uint64_t fp) {
  if (t->kind == TLX_FP_BUCKET64) {
    tlx_line64 *lines = (tlx_line64 *)t->buf;
    size_t mask = t->mask;
    size_t cur_line = (size_t)fp & mask;
    for (size_t d_line = 0; d_line < t->lines; d_line++) {
      tlx_line64 *ln = &lines[cur_line];
      for (size_t pos = 0; pos < 8; pos++) {
        uint64_t cur = g->single_threaded ? ln->slots[pos] : __atomic_load_n(&ln->slots[pos], __ATOMIC_RELAXED);
        if (cur == fp) return 1;
        if (cur == 0) return 0;
      }
      cur_line = (cur_line + 1) & mask;
    }
    return 0;
  }
  tlx_line *lines = (tlx_line *)t->buf;
  size_t mask = t->mask;
  size_t cur_line = (size_t)fp & mask;
  uint64_t q = fp >> t->line_bits;
  uint32_t q_lo = (uint32_t)q;
  uint16_t q_hi = (uint16_t)(q >> 32);
  for (size_t d_line = 0; d_line < t->lines; d_line++) {
    tlx_line *ln = &lines[cur_line];
    int is_inline = (d_line < t->d_inline_max);
    uint16_t want = is_inline ? (uint16_t)(((t->tag_base + (uint16_t)d_line) << t->q_hi_bits) | q_hi)
                              : (uint16_t)((t->d_max_tag << t->q_hi_bits) | q_hi);
    for (uint32_t pos = 0; pos < TLX_SLOTS_48; pos++) {
      uint16_t cur = g->single_threaded ? tlx_hi_get_st(ln, pos) : tlx_hi_load(ln, pos, __ATOMIC_ACQUIRE);
      if (!g->single_threaded && cur != TLX_EMPTY_HI && cur < TLX_CLAIM_LIMIT) {
        cur = tlx_help_claim(g, ln, pos);
      }
      if (cur == TLX_EMPTY_HI) return 0;
      if (cur == want) {
        uint32_t lo = g->single_threaded ? ln->lo[pos] : __atomic_load_n(&ln->lo[pos], __ATOMIC_RELAXED);
        if (is_inline ? (lo == q_lo) : (tlx_ovf_get(t->ovf, lo) == fp)) return 1;
      }
    }
    cur_line = (cur_line + 1) & mask;
  }
  return 0;
}

static __attribute__((noinline)) int tlx_fp_insert_slow(tlx_worker *w, uint64_t fp, int can_park, int in_init) {
  tlx_global *g = w->g;
  for (;;) {
    if (__atomic_load_n(&g->stop, __ATOMIC_RELAXED)) return -1;
    if (tlx_fp_contains(g, &g->table, fp)) return 0;
    if (g->table.n < g->fp_limit) {
      __atomic_store_n(&g->grow_req, 1, __ATOMIC_RELEASE);
      if (can_park) {
        tlx_sp_park(g);
      } else {
        return -1;
      }
      if (__atomic_load_n(&g->stop, __ATOMIC_RELAXED)) return -1;
      uint64_t cnt = __atomic_load_n(&g->fp_count, __ATOMIC_RELAXED);
      if (cnt < g->table.hard_at) {
        int r;
        if (g->single_threaded) {
          r = g->table.kind == TLX_FP_BUCKET64 ? tlx_fp_insert_bucket64_st(&g->table, fp)
                                               : tlx_fp_insert_bucket48_st(&g->table, fp);
        } else {
          r = g->table.kind == TLX_FP_BUCKET64 ? tlx_fp_insert_bucket64_mt(&g->table, fp)
                                               : tlx_fp_insert_bucket48_mt(g, &g->table, fp, (uint16_t)(w->me + 1));
        }
        if (r >= 0) return r;
      }
      continue;
    }
    if (g->fp_fixed || !g->can_spill) {
      tlx_record_outcome(g, TLX_ST_FP_FULL, in_init, 0, TLX_NO_PARENT);
    } else {
      tlx_record_outcome(g, TLX_ST_FALLBACK, in_init, 0, TLX_NO_PARENT);
    }
    return -1;
  }
}

static __attribute__((noinline)) void tlx_fp_on_insert_slow(tlx_worker *w) {
  tlx_global *g = w->g;
  tlx_table *t = &g->table;
  uint64_t added = w->fp_stripe;
  w->fp_stripe = 0;
  uint64_t now = __atomic_fetch_add(&g->fp_count, added, __ATOMIC_RELAXED) + added;
  if (now >= t->high_at && t->n < g->fp_limit) {
    __atomic_store_n(&g->grow_req, 1, __ATOMIC_RELEASE);
  }
  if (now + 4096 < t->hard_at) {
    uint64_t room = (t->hard_at - now) / (g->n_workers * 2 + 1);
    if (room > 512) room = 512;
    w->fp_quota = room;
  } else {
    w->fp_quota = 0;
  }
}

/* Insert normalized fp (or raw s[0] for TLX_FP_BITSET).
 * Returns: 1 = new, 0 = dup, -1 = stopped/full. */
static inline int tlx_fp_insert(tlx_worker *w, uint64_t fp, int can_park, int in_init) {
  tlx_global *g = w->g;
  tlx_table *t = &g->table;
  if (TLX_DIRECT_BITSET_BITS > 0 && t->kind == TLX_FP_BITSET) {
    uint64_t *bits = (uint64_t *)t->buf;
    size_t wi = (size_t)(fp >> 6);
    uint64_t mask = 1ULL << (fp & 63u);
    if (g->single_threaded) {
      if (bits[wi] & mask) return 0;
      bits[wi] |= mask;
      tlx_stat_inc(&w->distinct_added);
      return 1;
    }
    if (__atomic_load_n(&bits[wi], __ATOMIC_RELAXED) & mask) return 0;
    uint64_t prev = __atomic_fetch_or(&bits[wi], mask, __ATOMIC_RELAXED);
    if (prev & mask) return 0;
    tlx_stat_inc(&w->distinct_added);
    return 1;
  }
  uint64_t nfp = tlx_norm_fp(fp);
  if (__builtin_expect(w->fp_quota == 0, 0)) {
    uint64_t cnt = g->single_threaded ? g->fp_count : __atomic_load_n(&g->fp_count, __ATOMIC_RELAXED);
    if (__builtin_expect(cnt >= t->hard_at, 0)) {
      int r = tlx_fp_insert_slow(w, nfp, can_park, in_init);
      if (r == 1) {
        tlx_stat_inc(&w->distinct_added);
        if (g->single_threaded) g->fp_count++;
        else __atomic_fetch_add(&g->fp_count, 1, __ATOMIC_RELAXED);
      }
      return r;
    }
    if (cnt + 4096 < t->hard_at) {
      uint64_t room = g->single_threaded ? (t->hard_at - cnt) : ((t->hard_at - cnt) / (g->n_workers * 2 + 1));
      if (room > 512) room = 512;
      w->fp_quota = room;
    }
  }
  int r;
  if (g->single_threaded) {
    r = __builtin_expect(t->kind == TLX_FP_BUCKET64, 1)
            ? tlx_fp_insert_bucket64_st(t, nfp)
            : tlx_fp_insert_bucket48_st(t, nfp);
  } else {
    r = __builtin_expect(t->kind == TLX_FP_BUCKET64, 1)
            ? tlx_fp_insert_bucket64_mt(t, nfp)
            : tlx_fp_insert_bucket48_mt(g, t, nfp, (uint16_t)(w->me + 1));
  }
  if (__builtin_expect(r < 0, 0)) {
    w->fp_quota = 0;
    r = tlx_fp_insert_slow(w, nfp, can_park, in_init);
  }
  if (r == 1) {
    tlx_stat_inc(&w->distinct_added);
    if (w->fp_quota > 0) w->fp_quota--;
    if (g->single_threaded) {
      g->fp_count++;
      if (__builtin_expect(g->fp_count >= t->high_at && t->n < g->fp_limit, 0)) {
        g->grow_req = 1;
      }
    } else {
      w->fp_stripe++;
      if (__builtin_expect(w->fp_stripe >= TLX_FP_STRIPE_BATCH || w->fp_quota == 0, 0)) {
        tlx_fp_on_insert_slow(w);
      }
    }
  }
  return r;
}

/* --- Output flat block writer --- */

static __attribute__((noinline)) int tlx_worker_flush_out(tlx_worker *w) {
  if (w->out_len == 0) return 1;
  tlx_block b;
  b.words = w->out_words;
  b.logs = w->out_logs;
  b.len = w->out_len;
  b.base_pos = 0;
  if (!tlx_list_push_block(&w->next_list, b)) return 0;
  w->out_words = NULL;
  w->out_logs = NULL;
  w->out_len = 0;
  return 1;
}

static __attribute__((noinline)) int tlx_worker_open_out(tlx_worker *w) {
  tlx_global *g = w->g;
  size_t wbytes = (size_t)TLX_BLOCK_CAP * (size_t)TLX_WORDS * sizeof(uint64_t);
  size_t lbytes = (size_t)TLX_BLOCK_CAP * sizeof(uint64_t);
  if (TLX_WORDS > 0) {
    w->out_words = (uint64_t *)tlx_slab_alloc(&w->next_list, &w->free_slabs, wbytes,
                                              &g->alloc_bytes, g->maxmem, g->can_spill);
    if (!w->out_words) return 0;
  } else {
    w->out_words = NULL;
  }
  w->out_logs = (uint64_t *)tlx_slab_alloc(&w->next_list, &w->free_slabs, lbytes,
                                           &g->alloc_bytes, g->maxmem, g->can_spill);
  if (!w->out_logs) return 0;
  w->out_len = 0;
  return 1;
}

static inline int tlx_worker_push_next(tlx_worker *w, const uint64_t *s1, uint64_t child_log) {
  if (__builtin_expect(w->out_len == TLX_BLOCK_CAP || !w->out_logs, 0)) {
    if (w->out_len == TLX_BLOCK_CAP && !tlx_worker_flush_out(w)) return 0;
    if (!tlx_worker_open_out(w)) return 0;
  }
  uint32_t idx = w->out_len++;
  if (TLX_WORDS > 0) {
    memcpy(w->out_words + (size_t)idx * TLX_WORDS, s1, (size_t)TLX_WORDS * sizeof(uint64_t));
  }
  w->out_logs[idx] = child_log;
  tlx_stat_inc(&w->next_count);
  return 1;
}

/* --- Per-worker exact direct-mapped L2 duplicate filter --- */

static inline int tlx_seen_hit(const uint64_t *cache, uint64_t nfp) {
  return cache[(size_t)nfp & TLX_SEEN_MASK] == nfp;
}

static inline void tlx_seen_put(tlx_worker *w, uint64_t nfp) {
  w->seen_cache[(size_t)nfp & TLX_SEEN_MASK] = nfp;
}

static __attribute__((noinline)) void tlx_flush_pending_viol(tlx_worker *w) {
  if (w->pending_viol_status != 0) {
    tlx_record_outcome(w->g, w->pending_viol_status, 0, w->pending_viol_idx, w->pending_viol_log);
    w->pending_viol_status = 0;
    w->local_status = -1;
  }
}

static inline int tlx_latch_or_stop(tlx_worker *w, int status, uint32_t idx, uint64_t log, uint32_t parent_idx) {
  if (w->in_action && parent_idx == w->cur_si) {
    if (w->pending_viol_status == 0) {
      w->pending_viol_status = status;
      w->pending_viol_idx = idx;
      w->pending_viol_log = log;
      w->viol_parent_idx = parent_idx;
    }
    return 1; /* let act_i finish checking for TLX_ERR / TLX_MISS */
  }
  w->viol_parent_idx = parent_idx;
  tlx_record_outcome(w->g, status, 0, idx, log);
  w->local_status = -1;
  return 0;
}

static inline void tlx_count_skipped(tlx_worker *w) {
  if (__builtin_expect(w->ring_head == w->ring_tail, 0)) {
    tlx_stat_inc(&w->generated);
  } else {
    w->ring[(w->ring_tail - 1u) & TLX_RING_MASK].skipped_after++;
  }
}

/* --- Cross-state L1 Prefetch Ring --- */

#if TLX_REP_ORDER
/* Read-only FpSet membership check during parallel level expansion (table is
 * immutable throughout expansion in rep_order mode). */
static inline int tlx_ord_fp_contains(const tlx_table *t, uint64_t nfp) {
  if (__builtin_expect(t->kind == TLX_FP_BUCKET64, 1)) {
    const tlx_line64 *lines = (const tlx_line64 *)t->buf;
    size_t mask = t->mask;
    size_t cur = (size_t)nfp & mask;
    for (size_t d = 0; d < t->lines; d++) {
      const tlx_line64 *ln = &lines[cur];
      for (uint32_t p = 0; p < 8u; p++) {
        uint64_t v = ln->slots[p];
        if (v == nfp) return 1;
        if (v == 0) return 0;
      }
      cur = (cur + 1u) & mask;
    }
    return 0;
  }
  const tlx_line *lines = (const tlx_line *)t->buf;
  size_t mask = t->mask;
  size_t cur_line = (size_t)nfp & mask;
  uint64_t q = nfp >> t->line_bits;
  uint32_t q_lo = (uint32_t)q;
  uint16_t q_hi = (uint16_t)(q >> 32);
  for (size_t d_line = 0; d_line < t->lines; d_line++) {
    const tlx_line *ln = &lines[cur_line];
    int is_inline = (d_line < t->d_inline_max);
    uint16_t want = is_inline ? (uint16_t)(((t->tag_base + (uint16_t)d_line) << t->q_hi_bits) | q_hi)
                              : (uint16_t)((t->d_max_tag << t->q_hi_bits) | q_hi);
    for (uint32_t pos = 0; pos < TLX_SLOTS_48; pos++) {
      uint16_t x = tlx_hi_get_st(ln, pos);
      if (x == TLX_EMPTY_HI) return 0;
      if (x == want && (is_inline ? (ln->lo[pos] == q_lo) : (tlx_ovf_get(t->ovf, ln->lo[pos]) == nfp))) return 1;
    }
    cur_line = (cur_line + 1u) & mask;
  }
  return 0;
}

static inline int tlx_ord_shard_offer(tlx_global *g, tlx_ord_shard *sh, uint64_t nfp, uint64_t key) {
  pthread_mutex_lock(&sh->mu);
  if (!sh->slots) {
    size_t cap = 1024u;
    size_t bytes = cap * sizeof(tlx_ord_slot);
    if (!tlx_mem_reserve(&g->alloc_bytes, g->maxmem, g->can_spill, bytes)) {
      pthread_mutex_unlock(&sh->mu);
      return -1;
    }
    sh->slots = (tlx_ord_slot *)calloc(cap, sizeof(tlx_ord_slot));
    if (!sh->slots) {
      __atomic_fetch_sub(&g->alloc_bytes, bytes, __ATOMIC_RELAXED);
      pthread_mutex_unlock(&sh->mu);
      return -1;
    }
    sh->cap = cap;
  } else if ((sh->len + 1u) * 2u >= sh->cap) {
    size_t ncap = sh->cap * 2u;
    if (ncap > SIZE_MAX / sizeof(tlx_ord_slot)) {
      pthread_mutex_unlock(&sh->mu);
      return -1;
    }
    size_t nbytes = ncap * sizeof(tlx_ord_slot);
    if (!tlx_mem_reserve(&g->alloc_bytes, g->maxmem, g->can_spill, nbytes)) {
      pthread_mutex_unlock(&sh->mu);
      return -1;
    }
    tlx_ord_slot *ns = (tlx_ord_slot *)calloc(ncap, sizeof(tlx_ord_slot));
    if (!ns) {
      __atomic_fetch_sub(&g->alloc_bytes, nbytes, __ATOMIC_RELAXED);
      pthread_mutex_unlock(&sh->mu);
      return -1;
    }
    size_t nmask = ncap - 1u;
    for (size_t i = 0; i < sh->cap; i++) {
      uint64_t ofp = sh->slots[i].fp;
      if (ofp != 0) {
        size_t p = (size_t)(ofp ^ (ofp >> 33)) & nmask;
        while (ns[p].fp != 0) p = (p + 1u) & nmask;
        ns[p] = sh->slots[i];
      }
    }
    size_t obytes = sh->cap * sizeof(tlx_ord_slot);
    free(sh->slots);
    __atomic_fetch_sub(&g->alloc_bytes, obytes, __ATOMIC_RELAXED);
    sh->slots = ns;
    sh->cap = ncap;
  }
  size_t mask = sh->cap - 1u;
  size_t p = (size_t)(nfp ^ (nfp >> 33)) & mask;
  for (;;) {
    uint64_t cur = sh->slots[p].fp;
    if (cur == 0) {
      sh->slots[p].fp = nfp;
      sh->slots[p].key = key;
      sh->len++;
      sh->dirty = 1;
      pthread_mutex_unlock(&sh->mu);
      return 1;
    }
    if (cur == nfp) {
      if (key < sh->slots[p].key) {
        sh->slots[p].key = key;
        pthread_mutex_unlock(&sh->mu);
        return 1;
      }
      pthread_mutex_unlock(&sh->mu);
      return 0;
    }
    p = (p + 1u) & mask;
  }
}

static inline uint64_t tlx_ord_shard_best_key(const tlx_ord_shard *sh, uint64_t nfp) {
  size_t mask = sh->cap - 1u;
  size_t p = (size_t)(nfp ^ (nfp >> 33)) & mask;
  for (;;) {
    if (sh->slots[p].fp == nfp) return sh->slots[p].key;
    p = (p + 1u) & mask;
  }
}

static void tlx_ord_shard_clear(tlx_global *g, tlx_ord_shard *sh) {
  if (!sh->dirty) return;
  if (sh->cap > 65536u) {
    size_t obytes = sh->cap * sizeof(tlx_ord_slot);
    free(sh->slots);
    __atomic_fetch_sub(&g->alloc_bytes, obytes, __ATOMIC_RELAXED);
    sh->slots = NULL;
    sh->cap = 0;
  } else if (sh->slots) {
    memset(sh->slots, 0, sh->cap * sizeof(tlx_ord_slot));
  }
  sh->len = 0;
  sh->dirty = 0;
}

static __attribute__((noinline)) int tlx_worker_grow_cands(tlx_worker *w) {
  tlx_global *g = w->g;
  size_t nc = w->cand_cap ? w->cand_cap * 2u : 256u;
  size_t c_elem = sizeof(tlx_cand);
  size_t w_elem = (size_t)TLX_WORD_STORAGE * sizeof(uint64_t);
  if (nc > SIZE_MAX / (c_elem + w_elem)) return 0;
  size_t c_delta = (nc - w->cand_cap) * c_elem;
  size_t w_delta = (nc - w->cand_words_cap) * w_elem;
  if (!tlx_mem_reserve(&g->alloc_bytes, g->maxmem, g->can_spill, c_delta + w_delta)) return 0;
  tlx_cand *ncands = (tlx_cand *)realloc(w->cands, nc * c_elem);
  if (!ncands) {
    __atomic_fetch_sub(&g->alloc_bytes, c_delta + w_delta, __ATOMIC_RELAXED);
    return 0;
  }
  w->cands = ncands;
  uint64_t *nwords = (uint64_t *)realloc(w->cand_words, nc * w_elem);
  if (!nwords) {
    w->cand_cap = nc;
    __atomic_fetch_sub(&g->alloc_bytes, w_delta, __ATOMIC_RELAXED);
    return 0;
  }
  w->cand_words = nwords;
  w->cand_cap = nc;
  w->cand_words_cap = nc;
  return 1;
}

static inline int tlx_worker_push_cand(tlx_worker *w, uint64_t fp, uint64_t key, uint64_t parent_log, const uint64_t *words) {
  if (__builtin_expect(w->cand_len >= (size_t)UINT32_MAX, 0)) return 0;
  if (__builtin_expect(w->cand_len == w->cand_cap, 0)) {
    if (!tlx_worker_grow_cands(w)) return 0;
  }
  size_t idx = w->cand_len++;
  w->cands[idx].fp = fp;
  w->cands[idx].key = key;
  w->cands[idx].parent_log = parent_log;
  if (TLX_WORDS > 0) {
    memcpy(w->cand_words + idx * TLX_WORD_STORAGE, words, (size_t)TLX_WORDS * sizeof(uint64_t));
  }
  return 1;
}

static inline int tlx_worker_push_win(tlx_worker *w, uint64_t key, uint32_t cidx) {
  if (__builtin_expect(w->win_len == w->win_cap, 0)) {
    tlx_global *g = w->g;
    size_t nc = w->win_cap ? w->win_cap * 2u : 256u;
    if (nc > SIZE_MAX / sizeof(tlx_win_ref)) return 0;
    size_t delta = (nc - w->win_cap) * sizeof(tlx_win_ref);
    if (!tlx_mem_reserve(&g->alloc_bytes, g->maxmem, g->can_spill, delta)) return 0;
    tlx_win_ref *nw = (tlx_win_ref *)realloc(w->wins, nc * sizeof(tlx_win_ref));
    if (!nw) {
      __atomic_fetch_sub(&g->alloc_bytes, delta, __ATOMIC_RELAXED);
      return 0;
    }
    w->wins = nw;
    w->win_cap = nc;
  }
  size_t idx = w->win_len++;
  w->wins[idx].key = key;
  w->wins[idx].wid = w->me;
  w->wins[idx].cidx = cidx;
  return 1;
}
#endif

static inline int tlx_ring_pop_one(tlx_worker *w) {
  tlx_ring_slot *sl = &w->ring[w->ring_head & TLX_RING_MASK];
  w->ring_head++;
  tlx_stat_inc(&w->generated);

#if TLX_REP_ORDER
  if (w->g->rep_order) {
    tlx_global *g = w->g;
    uint64_t nfp = tlx_norm_fp(sl->fp);
    if (tlx_ord_fp_contains(&g->table, nfp)) {
      if (w->seen_cache) tlx_seen_put(w, nfp);
    } else {
      if (__builtin_expect(sl->parent_pos >= (1ULL << 40) || sl->edge_idx >= (1u << 24), 0)) {
        return tlx_latch_or_stop(w, TLX_ST_FALLBACK, 0u, TLX_NO_PARENT, sl->parent_idx);
      }
      uint64_t key = (sl->parent_pos << 24) | (uint64_t)sl->edge_idx;
      tlx_ord_shard *sh = &g->ord_shards[(nfp >> 8) & TLX_ORD_SHARD_MASK];
      int r = tlx_ord_shard_offer(g, sh, nfp, key);
      if (__builtin_expect(r < 0, 0)) {
        return tlx_latch_or_stop(w, TLX_ST_FALLBACK, 0u, TLX_NO_PARENT, sl->parent_idx);
      }
      if (r == 1) {
        if (__builtin_expect(!tlx_worker_push_cand(w, sl->fp, key, sl->parent_log, sl->words), 0)) {
          return tlx_latch_or_stop(w, TLX_ST_FALLBACK, 0u, TLX_NO_PARENT, sl->parent_idx);
        }
      }
    }
    if (sl->skipped_after) {
      tlx_stat_add(&w->generated, sl->skipped_after);
    }
    return 1;
  }
#endif

  int is_new = 1;
  uint64_t real_fp = sl->fp;
  if (sl->in_model) {
    int ins = tlx_fp_insert(w, sl->fp, 1, 0);
    if (__builtin_expect(ins < 0, 0)) {
      w->local_status = -1;
      return 0;
    }
    is_new = ins;
#if !TLX_FP_FALLIBLE
    if (TLX_DIRECT_BITSET_BITS > 0 && w->g->table.kind == TLX_FP_BITSET && is_new) {
      real_fp = tlx_state_fp(sl->words);
    }
#endif
  } else {
#if !TLX_FP_FALLIBLE
    if (TLX_DIRECT_BITSET_BITS > 0 && w->g->table.kind == TLX_FP_BITSET) {
      real_fp = tlx_state_fp(sl->words);
    }
#endif
#if TLX_PURE_INVS && !TLX_HAS_SYMMETRY
    if (real_fp != 0 && w->checked_outside &&
        w->checked_outside[real_fp & (TLX_CHECKED_OUTSIDE_SLOTS - 1u)] == real_fp) {
      is_new = 0;
    }
#endif
  }

  uint64_t child_log = TLX_NO_PARENT;
  uint32_t p = sl->parent_idx;
  if (is_new) {
    tlx_global *g = w->g;
    child_log = tlx_tracelog_push(&w->log, &g->alloc_bytes, g->maxmem, g->can_spill, w->me, sl->parent_log, real_fp);
    if (__builtin_expect(child_log == TLX_LOG_ERR, 0)) {
      tlx_record_outcome(g, TLX_ST_FALLBACK, 0, 0, TLX_NO_PARENT);
      w->local_status = -1;
      return 0;
    }
    if (sl->in_model) {
      w->parent_new[p]++;
      uint32_t nd = w->cur_depth + 1;
      if (nd > w->max_depth) tlx_stat_set_u32(&w->max_depth, nd);
    }
#if TLX_N_INVS > 0
    uint32_t vidx = 0;
    int inv_rc = tlx_check_invs(sl->words, &vidx);
    if (__builtin_expect(inv_rc != 1, 0)) {
      int st = (inv_rc == 0) ? TLX_ST_INV_VIOLATED : TLX_ST_FALLBACK;
      return tlx_latch_or_stop(w, st, inv_rc == 0 ? vidx : 0u, inv_rc == 0 ? child_log : TLX_NO_PARENT, p);
    }
#endif
    if (!sl->in_model) {
#if TLX_PURE_INVS && !TLX_HAS_SYMMETRY
      if (real_fp != 0) {
        if (!w->checked_outside) {
          w->checked_outside = (uint64_t *)calloc(TLX_CHECKED_OUTSIDE_SLOTS, sizeof(uint64_t));
        }
        if (w->checked_outside) {
          w->checked_outside[real_fp & (TLX_CHECKED_OUTSIDE_SLOTS - 1u)] = real_fp;
        }
      }
#endif
    }
  }

#if TLX_N_APROPS > 0
  {
    const uint64_t *s0 = w->cur_states + (size_t)p * TLX_WORDS;
    uint32_t aidx = 0;
    int ap_rc = tlx_check_aprops(s0, sl->words, &aidx);
    if (__builtin_expect(ap_rc != 1, 0)) {
      if (ap_rc == 0) {
        if (child_log == TLX_NO_PARENT) {
#if !TLX_FP_FALLIBLE
          if (TLX_DIRECT_BITSET_BITS > 0 && w->g->table.kind == TLX_FP_BITSET) {
            real_fp = tlx_state_fp(sl->words);
          }
#endif
          tlx_global *g = w->g;
          child_log = tlx_tracelog_push(&w->log, &g->alloc_bytes, g->maxmem, g->can_spill, w->me, sl->parent_log, real_fp);
          if (__builtin_expect(child_log == TLX_LOG_ERR, 0)) {
            tlx_record_outcome(g, TLX_ST_FALLBACK, 0, 0, TLX_NO_PARENT);
            w->local_status = -1;
            return 0;
          }
        }
        return tlx_latch_or_stop(w, TLX_ST_APROP_VIOLATED, aidx, child_log, p);
      }
      return tlx_latch_or_stop(w, TLX_ST_FALLBACK, 0u, TLX_NO_PARENT, p);
    }
  }
#endif

  if (is_new && sl->in_model) {
    if (__builtin_expect(!tlx_worker_push_next(w, sl->words, child_log), 0)) {
      tlx_record_outcome(w->g, TLX_ST_FALLBACK, 0, 0, TLX_NO_PARENT);
      w->local_status = -1;
      return 0;
    }
  }
  if (sl->skipped_after) {
    tlx_stat_add(&w->generated, sl->skipped_after);
  }
  return 1;
}

static inline int tlx_ring_drain(tlx_worker *w) {
  while (w->ring_head != w->ring_tail) {
    if (!tlx_ring_pop_one(w)) return 0;
    if (__builtin_expect(w->pending_viol_status != 0, 0)) return 1;
  }
  return 1;
}

static inline int tlx_ring_push(tlx_worker *w, const uint64_t *s1) {
  if (__builtin_expect(w->pending_viol_status != 0, 0)) return 1;
  int in_model = 1;
#if TLX_N_CONSTRAINTS > 0
  {
    int cr = tlx_check_constraints(s1);
    if (__builtin_expect(cr < 0, 0)) {
      if (!tlx_ring_drain(w)) return 0;
      return tlx_latch_or_stop(w, TLX_ST_FALLBACK, 0u, TLX_NO_PARENT, w->cur_si);
    }
    in_model = cr;
  }
#endif
#if TLX_N_ACONSTRAINTS > 0
  if (in_model) {
    const uint64_t *s0 = w->cur_states + (size_t)w->cur_si * TLX_WORDS;
    int acr = tlx_check_aconstraints(s0, s1);
    if (__builtin_expect(acr < 0, 0)) {
      if (!tlx_ring_drain(w)) return 0;
      return tlx_latch_or_stop(w, TLX_ST_FALLBACK, 0u, TLX_NO_PARENT, w->cur_si);
    }
    in_model = acr;
  }
#endif
  uint64_t fp;
#if TLX_FP_FALLIBLE
  {
    int fp_rc_ = tlx_state_fp_checked(s1, &fp);
    if (__builtin_expect(fp_rc_ < 0, 0)) {
      w->pending_viol_status = 0;
      tlx_record_outcome(w->g, fp_rc_ == TLX_MISS ? TLX_ST_MISS : TLX_ST_FALLBACK, 0, 0, TLX_NO_PARENT);
      w->local_status = -1;
      return 0;
    }
  }
#if TLX_N_APROPS == 0
  if (in_model && w->seen_cache) {
    uint64_t nfp = tlx_norm_fp(fp);
    if (__builtin_expect(tlx_seen_hit(w->seen_cache, nfp), 1)) {
      tlx_count_skipped(w);
      w->cur_parent_gen++;
      return 1;
    }
#if TLX_REP_ORDER
    if (!w->g->rep_order) tlx_seen_put(w, nfp);
#else
    tlx_seen_put(w, nfp);
#endif
  }
#endif
#else
  if (TLX_DIRECT_BITSET_BITS > 0 && w->g->table.kind == TLX_FP_BITSET) {
    fp = s1[0];
  } else {
    fp = tlx_state_fp(s1);
#if TLX_N_APROPS == 0
    if (in_model && w->seen_cache) {
      uint64_t nfp = tlx_norm_fp(fp);
      if (__builtin_expect(tlx_seen_hit(w->seen_cache, nfp), 1)) {
        tlx_count_skipped(w);
        w->cur_parent_gen++;
        return 1;
      }
#if TLX_REP_ORDER
      if (!w->g->rep_order) tlx_seen_put(w, nfp);
#else
      tlx_seen_put(w, nfp);
#endif
    }
#endif
  }
#endif
  if (__builtin_expect(w->ring_tail - w->ring_head == TLX_RING_CAP, 0)) {
    if (!tlx_ring_pop_one(w)) return 0;
    if (__builtin_expect(w->pending_viol_status != 0, 0)) return 1;
  }
  if (in_model) {
    tlx_fp_prefetch(&w->g->table, (TLX_DIRECT_BITSET_BITS > 0 && w->g->table.kind == TLX_FP_BITSET) ? fp : tlx_norm_fp(fp));
  }
  tlx_ring_slot *sl = &w->ring[w->ring_tail & TLX_RING_MASK];
  if (TLX_WORDS > 0) {
    memcpy(sl->words, s1, (size_t)TLX_WORDS * sizeof(uint64_t));
  }
  sl->fp = fp;
  sl->parent_log = w->cur_parent_log;
  sl->parent_idx = w->cur_si;
  sl->skipped_after = 0;
  sl->in_model = (uint8_t)in_model;
#if TLX_REP_ORDER
  sl->parent_pos = w->cur_parent_pos;
  sl->edge_idx = w->cur_parent_gen >= (1ULL << 24) ? (1u << 24) : (uint32_t)w->cur_parent_gen;
#endif
  w->ring_tail++;
  w->cur_parent_gen++;
  return 1;
}

/* Direct emit for all actions (zero staging copy). */
static inline int tlx_emit_direct(tlx_worker *w, const uint64_t *s1) {
  return tlx_ring_push(w, s1) ? 0 : 1;
}

/* Self-loop (s1 == s0) emit when TLX_N_APROPS == 0 && TLX_N_ACONSTRAINTS == 0:
 * s0 is already in FpSet, in_model, and invariant-checked. */
static inline void tlx_emit_stutter_direct(tlx_worker *w) {
  if (__builtin_expect(w->pending_viol_status != 0, 0)) return;
  tlx_count_skipped(w);
  w->cur_parent_gen++;
}

static inline int tlx_init_emit(tlx_worker *w, const uint64_t *s1) {
  if (w->init_len == w->init_cap) {
    size_t nc = w->init_cap ? w->init_cap * 2 : 64;
    size_t elem_bytes = (size_t)TLX_WORD_STORAGE * sizeof(uint64_t);
    if (nc > SIZE_MAX / elem_bytes) return 1;
    size_t delta = (nc - w->init_cap) * elem_bytes;
    tlx_global *g = w->g;
    if (!tlx_mem_reserve(&g->alloc_bytes, g->maxmem, g->can_spill, delta)) return 1;
    uint64_t *nb = (uint64_t *)realloc(w->init_buf, nc * elem_bytes);
    if (!nb) {
      __atomic_fetch_sub(&g->alloc_bytes, delta, __ATOMIC_RELAXED);
      return 1;
    }
    w->init_buf = nb;
    w->init_cap = nc;
  }
  if (TLX_WORDS > 0) {
    memcpy(w->init_buf + w->init_len * TLX_WORDS, s1, (size_t)TLX_WORDS * sizeof(uint64_t));
  }
  w->init_len++;
  return 0;
}

#endif
