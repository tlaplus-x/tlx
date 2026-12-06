/* Driver, parallel level-synchronous BFS, trace reconstruction and CLI IPC
 * for tlx standalone C executables. Included at the end of model.c. */

#ifndef TLX_STANDALONE_MAIN_H
#define TLX_STANDALONE_MAIN_H

static void tlx_expand_block(tlx_worker *w, const tlx_block *b) {
  w->cur_states = b->words;
  w->cur_logs = b->logs;
  uint32_t n = b->len;
  tlx_global *g = w->g;
  uint32_t done_parents = 0;

  for (uint32_t si = 0; si < n; si++) {
    if (__builtin_expect(__atomic_load_n(&g->stop, __ATOMIC_RELAXED), 0)) {
      w->cur_block_left += n - si;
      break;
    }
    if (__builtin_expect(g->train_states > 0 && w->generated >= g->train_states, 0)) {
      tlx_record_outcome(g, TLX_ST_TRAIN_DONE, 0, 0, TLX_NO_PARENT);
      w->cur_block_left += n - si;
      break;
    }
    if (__builtin_expect(g->train_ms > 0 && (si & 63u) == 0, 0)) {
      uint64_t ms = (tlx_now_ns() - g->start_ns) / 1000000ULL;
      if (ms >= g->train_ms) {
        tlx_record_outcome(g, TLX_ST_TRAIN_DONE, 0, 0, TLX_NO_PARENT);
        w->cur_block_left += n - si;
        break;
      }
    }
    w->cur_si = si;
    w->cur_parent_log = b->logs[si];
    w->cur_parent_gen = 0;
    w->parent_new[si] = 0;
#if TLX_REP_ORDER
    w->cur_parent_pos = b->base_pos + (uint64_t)si;
#endif

    const uint64_t *s0 = TLX_WORDS > 0 ? (b->words + (size_t)si * TLX_WORDS) : NULL;
    int rc = tlx_expand_one(w, s0);
    if (__builtin_expect(rc < 0, 0)) {
      tlx_record_outcome(g, rc == TLX_MISS ? TLX_ST_MISS : TLX_ST_FALLBACK, 0, 0, TLX_NO_PARENT);
      w->cur_block_left += n - si;
      w->local_status = -1;
      for (uint32_t k = 0; k < done_parents; k++) {
        uint32_t deg = w->parent_new[k];
        w->outdegree[deg < 31 ? deg : 31]++;
      }
      return;
    }
    if (__builtin_expect(w->local_status != 0, 0)) {
      uint32_t vp = w->viol_parent_idx <= si ? w->viol_parent_idx : si;
      w->cur_block_left += n - (vp + 1);
      for (uint32_t k = 0; k < done_parents; k++) {
        uint32_t deg = w->parent_new[k];
        w->outdegree[deg < 31 ? deg : 31]++;
      }
      return;
    }
    if (__builtin_expect(w->cur_parent_gen == 0, 0)) {
      if (g->check_deadlock) {
#if TLX_REP_ORDER
        if (g->rep_order) {
          if (w->cur_parent_pos < w->ord_dl_pos) {
            w->ord_dl_pos = w->cur_parent_pos;
            w->ord_dl_log = w->cur_parent_log;
          }
          done_parents = si + 1;
          continue;
        }
#endif
        if (!tlx_ring_drain(w)) {
          uint32_t vp = w->viol_parent_idx <= si ? w->viol_parent_idx : si;
          w->cur_block_left += n - (vp + 1);
          for (uint32_t k = 0; k < done_parents; k++) {
            uint32_t deg = w->parent_new[k];
            w->outdegree[deg < 31 ? deg : 31]++;
          }
          return;
        }
        tlx_record_outcome(g, TLX_ST_DEADLOCK, 0, 0, w->cur_parent_log);
        w->cur_block_left += n - (si + 1);
        w->local_status = -1;
        for (uint32_t k = 0; k <= si; k++) {
          uint32_t deg = w->parent_new[k];
          w->outdegree[deg < 31 ? deg : 31]++;
        }
        return;
      }
    }
    done_parents = si + 1;
  }
  int ok = tlx_ring_drain(w);
  if (!ok && w->local_status != 0 && w->viol_parent_idx < n) {
    w->cur_block_left += n - (w->viol_parent_idx + 1);
  }
  uint32_t upto = ok ? done_parents : (w->viol_parent_idx < done_parents ? w->viol_parent_idx : done_parents);
#if TLX_REP_ORDER
  if (!g->rep_order)
#endif
  for (uint32_t k = 0; k < upto; k++) {
    uint32_t deg = w->parent_new[k];
    w->outdegree[deg < 31 ? deg : 31]++;
  }
  tlx_stat_add(&w->level_expanded, done_parents);
}

static void tlx_worker_expand_level(tlx_worker *w, int parallel) {
  tlx_global *g = w->g;
  uint32_t nlists = g->n_workers;
  uint32_t me = w->me;
  w->cur_depth = g->cur_depth;

  for (uint32_t k = 0; k < nlists; k++) {
    tlx_block_list *list = &g->cur_lists[(me + k) % nlists];
    for (;;) {
      if (__builtin_expect(__atomic_load_n(&g->stop, __ATOMIC_RELAXED), 0)) return;
      if (__builtin_expect(__atomic_load_n(&g->grow_req, __ATOMIC_RELAXED), 0)) {
        tlx_sp_park(g);
        if (__atomic_load_n(&g->stop, __ATOMIC_RELAXED)) return;
      }
      size_t idx = parallel ? __atomic_fetch_add(&list->cursor, 1, __ATOMIC_RELAXED) : list->cursor++;
      if (idx >= list->len) break;
      tlx_expand_block(w, &list->items[idx]);
      if (w->local_status != 0) return;
    }
  }
  if (!tlx_worker_flush_out(w)) {
    tlx_record_outcome(g, TLX_ST_FALLBACK, 0, 0, TLX_NO_PARENT);
    w->local_status = -1;
  }
}

static void tlx_level_install(tlx_global *g) {
  if (__atomic_load_n(&g->stop, __ATOMIC_ACQUIRE)) {
    /* Preserve cur_lists and next_count so final `left` stats stay accurate. */
    __atomic_store_n(&g->all_done, 1, __ATOMIC_RELEASE);
    return;
  }
  /* Recycle old current-level slabs into each worker's free list */
  for (uint32_t i = 0; i < g->n_workers; i++) {
    tlx_slab_push_free(&g->workers[i].free_slabs, g->cur_lists[i].slabs);
    g->cur_lists[i].slabs = NULL;
    g->cur_lists[i].len = 0;
    g->cur_lists[i].cursor = 0;
  }
  /* Swap each worker's next_list into cur_lists */
  uint64_t total_next = 0;
  for (uint32_t i = 0; i < g->n_workers; i++) {
    tlx_worker *w = &g->workers[i];
    if (w->fp_stripe > 0) {
      __atomic_fetch_add(&g->fp_count, w->fp_stripe, __ATOMIC_RELAXED);
      w->fp_stripe = 0;
    }
    tlx_block_list tmp = g->cur_lists[i];
    g->cur_lists[i] = w->next_list;
    g->cur_lists[i].cursor = 0;
    w->next_list = tmp;
    w->next_list.len = 0;
    w->next_list.cursor = 0;
    w->next_list.slabs = NULL;
    total_next += w->next_count;
    __atomic_store_n(&w->next_count, 0, __ATOMIC_RELAXED);
    __atomic_store_n(&w->level_expanded, 0, __ATOMIC_RELAXED);
  }
#if TLX_REP_ORDER
  if (g->rep_order) {
    uint64_t pos = 0;
    for (uint32_t i = 0; i < g->n_workers; i++) {
      for (size_t bi = 0; bi < g->cur_lists[i].len; bi++) {
        g->cur_lists[i].items[bi].base_pos = pos;
        pos += g->cur_lists[i].items[bi].len;
      }
    }
  }
#endif
  g->cur_depth++;
  __atomic_store_n(&g->cur_level_states, total_next, __ATOMIC_RELAXED);
  if (total_next == 0) {
    __atomic_store_n(&g->all_done, 1, __ATOMIC_RELEASE);
  } else {
    g->solo_level = (g->n_workers > 1 && total_next < (uint64_t)g->n_workers * 64ULL) ? 1 : 0;
    g->active_workers = g->solo_level ? 1 : g->n_workers;
  }
}

#if TLX_REP_ORDER
static void tlx_barrier_wait(tlx_global *g) {
  pthread_mutex_lock(&g->bar_mu);
  uint64_t gen = g->bar_gen;
  g->bar_arrived++;
  if (g->bar_arrived == g->n_workers) {
    g->bar_arrived = 0;
    g->bar_gen = gen + 1;
    pthread_cond_broadcast(&g->bar_cv);
  } else {
    while (g->bar_gen == gen) {
      pthread_cond_wait(&g->bar_cv, &g->bar_mu);
    }
  }
  pthread_mutex_unlock(&g->bar_mu);
}

/* Phase A (parallel): filter winning BFS-first candidates and check invariants. */
static void tlx_ord_phase_a(tlx_worker *w) {
  tlx_global *g = w->g;
  w->win_len = 0;
  w->ord_viol_status = 0;
  w->ord_viol_idx = 0;
  w->ord_viol_key = UINT64_MAX;
  w->ord_viol_fp = 0;
  w->ord_viol_plog = TLX_NO_PARENT;
  if (__atomic_load_n(&g->stop, __ATOMIC_ACQUIRE)) return;

  for (size_t ci = 0; ci < w->cand_len; ci++) {
    const tlx_cand *c = &w->cands[ci];
    uint64_t nfp = tlx_norm_fp(c->fp);
    const tlx_ord_shard *sh = &g->ord_shards[(nfp >> 8) & TLX_ORD_SHARD_MASK];
    if (tlx_ord_shard_best_key(sh, nfp) != c->key) continue;
    if (ci > (size_t)UINT32_MAX || !tlx_worker_push_win(w, c->key, (uint32_t)ci)) {
      tlx_record_outcome(g, TLX_ST_FALLBACK, 0, 0, TLX_NO_PARENT);
      return;
    }
#if TLX_N_INVS > 0
    uint32_t vidx = 0;
    const uint64_t *sw = w->cand_words + ci * TLX_WORD_STORAGE;
    int inv_rc = tlx_check_invs(sw, &vidx);
    if (__builtin_expect(inv_rc != 1, 0)) {
      if (inv_rc == 0) {
        if (c->key < w->ord_viol_key) {
          w->ord_viol_status = TLX_ST_INV_VIOLATED;
          w->ord_viol_idx = vidx;
          w->ord_viol_key = c->key;
          w->ord_viol_fp = c->fp;
          w->ord_viol_plog = c->parent_log;
        }
      } else {
        tlx_record_outcome(g, TLX_ST_FALLBACK, 0, 0, TLX_NO_PARENT);
        return;
      }
    }
#endif
  }
}

/* Phase B (single-threaded at Barrier 2): check BFS-first violations, sort winners
 * in O(N) BFS order by parent_pos, insert into FpSet, and install next level. */
static void tlx_level_install_ord(tlx_global *g) {
  if (__atomic_load_n(&g->stop, __ATOMIC_ACQUIRE)) {
    __atomic_store_n(&g->all_done, 1, __ATOMIC_RELEASE);
    return;
  }

  uint64_t best_dl_pos = UINT64_MAX;
  uint64_t best_dl_log = TLX_NO_PARENT;
  uint64_t best_viol_key = UINT64_MAX;
  uint32_t best_viol_idx = 0;
  uint64_t best_viol_fp = 0;
  uint64_t best_viol_plog = TLX_NO_PARENT;
  size_t total_win = 0;

  for (uint32_t i = 0; i < g->n_workers; i++) {
    tlx_worker *w = &g->workers[i];
    if (w->ord_dl_pos < best_dl_pos) {
      best_dl_pos = w->ord_dl_pos;
      best_dl_log = w->ord_dl_log;
    }
    if (w->ord_viol_status != 0 && w->ord_viol_key < best_viol_key) {
      best_viol_key = w->ord_viol_key;
      best_viol_idx = w->ord_viol_idx;
      best_viol_fp = w->ord_viol_fp;
      best_viol_plog = w->ord_viol_plog;
    }
    total_win += w->win_len;
  }

  int has_dl = (best_dl_pos != UINT64_MAX);
  int has_viol = (best_viol_key != UINT64_MAX);
  int dl_first = has_dl && (!has_viol || (best_dl_pos << 24) <= best_viol_key);
  int early_stop = has_dl || has_viol;

  uint64_t cur_n = g->cur_level_states;
  if (total_win == 0) {
    if (dl_first) {
      g->workers[0].outdegree[0] += best_dl_pos + 1u;
      if (cur_n > best_dl_pos + 1u) g->workers[0].cur_block_left += cur_n - (best_dl_pos + 1u);
      tlx_record_outcome(g, TLX_ST_DEADLOCK, 0, 0, best_dl_log);
      g->ord_total_win = 0;
      __atomic_store_n(&g->all_done, 1, __ATOMIC_RELEASE);
      return;
    }
    g->workers[0].outdegree[0] += cur_n;
    for (uint32_t s = 0; s < TLX_ORD_SHARDS; s++) tlx_ord_shard_clear(g, &g->ord_shards[s]);
    for (uint32_t i = 0; i < g->n_workers; i++) {
      g->workers[i].cand_len = 0;
      g->workers[i].win_len = 0;
      g->workers[i].ord_dl_pos = UINT64_MAX;
      __atomic_store_n(&g->workers[i].level_expanded, 0, __ATOMIC_RELAXED);
    }
    g->cur_depth++;
    __atomic_store_n(&g->cur_level_states, 0, __ATOMIC_RELAXED);
    __atomic_store_n(&g->all_done, 1, __ATOMIC_RELEASE);
    return;
  }

  /* Counting sort winners by parent_pos = key >> 24 in O(cur_n + total_win). */
  size_t need_counts = (size_t)cur_n + 1u;
  if (need_counts > g->ord_counts_cap) {
    size_t nc = g->ord_counts_cap ? g->ord_counts_cap : 1024u;
    while (nc < need_counts) {
      if (nc > SIZE_MAX / sizeof(size_t) / 2u) {
        tlx_record_outcome(g, TLX_ST_FALLBACK, 0, 0, TLX_NO_PARENT);
        __atomic_store_n(&g->all_done, 1, __ATOMIC_RELEASE);
        return;
      }
      nc *= 2u;
    }
    size_t delta = (nc - g->ord_counts_cap) * sizeof(size_t);
    if (!tlx_mem_reserve(&g->alloc_bytes, g->maxmem, g->can_spill, delta)) {
      tlx_record_outcome(g, TLX_ST_FALLBACK, 0, 0, TLX_NO_PARENT);
      __atomic_store_n(&g->all_done, 1, __ATOMIC_RELEASE);
      return;
    }
    size_t *np = (size_t *)realloc(g->ord_counts, nc * sizeof(size_t));
    if (!np) {
      __atomic_fetch_sub(&g->alloc_bytes, delta, __ATOMIC_RELAXED);
      tlx_record_outcome(g, TLX_ST_FALLBACK, 0, 0, TLX_NO_PARENT);
      __atomic_store_n(&g->all_done, 1, __ATOMIC_RELEASE);
      return;
    }
    g->ord_counts = np;
    g->ord_counts_cap = nc;
  }
  if (total_win > g->ord_sorted_cap) {
    size_t nc = g->ord_sorted_cap ? g->ord_sorted_cap : 1024u;
    while (nc < total_win) {
      if (nc > SIZE_MAX / sizeof(tlx_win_ref) / 2u) {
        tlx_record_outcome(g, TLX_ST_FALLBACK, 0, 0, TLX_NO_PARENT);
        __atomic_store_n(&g->all_done, 1, __ATOMIC_RELEASE);
        return;
      }
      nc *= 2u;
    }
    size_t delta = (nc - g->ord_sorted_cap) * sizeof(tlx_win_ref);
    if (!tlx_mem_reserve(&g->alloc_bytes, g->maxmem, g->can_spill, delta)) {
      tlx_record_outcome(g, TLX_ST_FALLBACK, 0, 0, TLX_NO_PARENT);
      __atomic_store_n(&g->all_done, 1, __ATOMIC_RELEASE);
      return;
    }
    tlx_win_ref *np = (tlx_win_ref *)realloc(g->ord_sorted, nc * sizeof(tlx_win_ref));
    if (!np) {
      __atomic_fetch_sub(&g->alloc_bytes, delta, __ATOMIC_RELAXED);
      tlx_record_outcome(g, TLX_ST_FALLBACK, 0, 0, TLX_NO_PARENT);
      __atomic_store_n(&g->all_done, 1, __ATOMIC_RELEASE);
      return;
    }
    g->ord_sorted = np;
    g->ord_sorted_cap = nc;
  }

  memset(g->ord_counts, 0, need_counts * sizeof(size_t));
  for (uint32_t i = 0; i < g->n_workers; i++) {
    tlx_worker *w = &g->workers[i];
    for (size_t j = 0; j < w->win_len; j++) {
      uint64_t p = w->wins[j].key >> 24;
      g->ord_counts[p + 1u]++;
    }
  }
  for (uint64_t p = 0; p < cur_n; p++) {
    g->ord_counts[p + 1u] += g->ord_counts[p];
  }
  for (uint32_t i = 0; i < g->n_workers; i++) {
    tlx_worker *w = &g->workers[i];
    for (size_t j = 0; j < w->win_len; j++) {
      uint64_t p = w->wins[j].key >> 24;
      g->ord_sorted[g->ord_counts[p]++] = w->wins[j];
    }
  }
  /* Insertion-sort each parent's slice (typically 2-6 items) by edge_idx. */
  size_t lo = 0;
  for (uint64_t p = 0; p < cur_n; p++) {
    size_t hi = g->ord_counts[p];
    for (size_t a = lo + 1u; a < hi; a++) {
      tlx_win_ref kv = g->ord_sorted[a];
      size_t b = a;
      while (b > lo && g->ord_sorted[b - 1u].key > kv.key) {
        g->ord_sorted[b] = g->ord_sorted[b - 1u];
        b--;
      }
      g->ord_sorted[b] = kv;
    }
    lo = hi;
  }

  /* Determine the exact BFS prefix to admit before any deadlock or invariant violation. */
  size_t prefix_len = total_win;
  size_t admit_len = total_win;
  if (early_stop) {
    if (dl_first) {
      prefix_len = (best_dl_pos == 0) ? 0u : g->ord_counts[best_dl_pos - 1u];
      admit_len = prefix_len;
    } else {
      uint64_t vp = best_viol_key >> 24;
      size_t v_lo = (vp == 0) ? 0u : g->ord_counts[vp - 1u];
      size_t v_hi = g->ord_counts[vp];
      prefix_len = v_lo;
      while (prefix_len < v_hi && g->ord_sorted[prefix_len].key < best_viol_key) {
        prefix_len++;
      }
      admit_len = prefix_len + 1u;
    }
  }

  /* Pre-grow FpSet single-threaded if needed so parallel Phase C inserts cannot overflow. */
  {
    int saved_st = g->single_threaded;
    g->single_threaded = 1;
    while (g->table.n < g->fp_limit && g->fp_count + (uint64_t)admit_len >= g->table.high_at) {
      size_t prev_n = g->table.n;
      g->grow_req = 1;
      tlx_sp_park(g);
      if (__atomic_load_n(&g->stop, __ATOMIC_ACQUIRE) || g->table.n == prev_n) break;
    }
    g->single_threaded = saved_st;
  }
  if (__atomic_load_n(&g->stop, __ATOMIC_ACQUIRE)) {
    g->ord_total_win = 0;
    __atomic_store_n(&g->all_done, 1, __ATOMIC_RELEASE);
    return;
  }

  /* Capacity check precedes deadlock / invariant verdict so an inadmissible winner
   * cannot decide the outcome, and reaching hard_at exactly is admitted. */
  uint64_t room = (g->table.hard_at > g->fp_count) ? (g->table.hard_at - g->fp_count) : 0;
  if ((uint64_t)admit_len > room) {
    size_t fit = (size_t)room;
    uint64_t full_p = g->ord_sorted[fit].key >> 24;
    for (uint64_t p = 0; p < full_p; p++) {
      size_t deg = g->ord_counts[p] - (p > 0 ? g->ord_counts[p - 1u] : 0u);
      g->workers[0].outdegree[deg < 31u ? deg : 31u]++;
    }
    if (fit > 0) {
      g->fp_count += (uint64_t)fit;
      tlx_stat_add(&g->workers[0].distinct_added, (uint64_t)fit);
      tlx_stat_add(&g->workers[0].next_count, (uint64_t)fit);
      uint32_t nd = g->cur_depth + 1u;
      if (nd > g->workers[0].max_depth) tlx_stat_set_u32(&g->workers[0].max_depth, nd);
    }
    if (cur_n > full_p + 1u) g->workers[0].cur_block_left += cur_n - (full_p + 1u);
    tlx_record_outcome(g, g->fp_fixed ? TLX_ST_FP_FULL : TLX_ST_FALLBACK, 0, 0, TLX_NO_PARENT);
    g->ord_total_win = 0;
    __atomic_store_n(&g->all_done, 1, __ATOMIC_RELEASE);
    return;
  }

  if (early_stop) {
    uint64_t stop_p = dl_first ? best_dl_pos : (best_viol_key >> 24);
    if (dl_first) {
      for (uint64_t p = 0; p <= stop_p; p++) {
        size_t deg = g->ord_counts[p] - (p > 0 ? g->ord_counts[p - 1u] : 0u);
        g->workers[0].outdegree[deg < 31u ? deg : 31u]++;
      }
      if (prefix_len > 0) {
        g->fp_count += (uint64_t)prefix_len;
        tlx_stat_add(&g->workers[0].distinct_added, (uint64_t)prefix_len);
        tlx_stat_add(&g->workers[0].next_count, (uint64_t)prefix_len);
        uint32_t nd = g->cur_depth + 1u;
        if (nd > g->workers[0].max_depth) tlx_stat_set_u32(&g->workers[0].max_depth, nd);
      }
      if (cur_n > stop_p + 1u) g->workers[0].cur_block_left += cur_n - (stop_p + 1u);
      tlx_record_outcome(g, TLX_ST_DEADLOCK, 0, 0, best_dl_log);
    } else {
      uint64_t vlog = tlx_tracelog_push(&g->workers[0].log, &g->alloc_bytes, g->maxmem, g->can_spill, 0, best_viol_plog, best_viol_fp);
      if (vlog == TLX_LOG_ERR) {
        tlx_record_outcome(g, TLX_ST_FALLBACK, 0, 0, TLX_NO_PARENT);
      } else {
        for (uint64_t p = 0; p < stop_p; p++) {
          size_t deg = g->ord_counts[p] - (p > 0 ? g->ord_counts[p - 1u] : 0u);
          g->workers[0].outdegree[deg < 31u ? deg : 31u]++;
        }
        g->fp_count += (uint64_t)admit_len;
        tlx_stat_add(&g->workers[0].distinct_added, (uint64_t)admit_len);
        if (prefix_len > 0) tlx_stat_add(&g->workers[0].next_count, (uint64_t)prefix_len);
        if (cur_n > stop_p + 1u) g->workers[0].cur_block_left += cur_n - (stop_p + 1u);
        uint32_t nd = g->cur_depth + 1u;
        if (nd > g->workers[0].max_depth) tlx_stat_set_u32(&g->workers[0].max_depth, nd);
        tlx_record_outcome(g, TLX_ST_INV_VIOLATED, 0, best_viol_idx, vlog);
      }
    }
    g->ord_total_win = 0;
    __atomic_store_n(&g->all_done, 1, __ATOMIC_RELEASE);
    return;
  }

  for (uint64_t p = 0; p < cur_n; p++) {
    size_t deg = g->ord_counts[p] - (p > 0 ? g->ord_counts[p - 1u] : 0u);
    g->workers[0].outdegree[deg < 31u ? deg : 31u]++;
  }

  /* Recycle old current-level slabs before parallel Phase C populates next_list. */
  for (uint32_t i = 0; i < g->n_workers; i++) {
    tlx_slab_push_free(&g->workers[i].free_slabs, g->cur_lists[i].slabs);
    g->cur_lists[i].slabs = NULL;
    g->cur_lists[i].len = 0;
    g->cur_lists[i].cursor = 0;
    g->workers[i].next_list.len = 0;
    g->workers[i].next_list.cursor = 0;
    g->workers[i].next_list.slabs = NULL;
    g->workers[i].out_words = NULL;
    g->workers[i].out_logs = NULL;
    g->workers[i].out_len = 0;
    __atomic_store_n(&g->workers[i].next_count, 0, __ATOMIC_RELAXED);
    __atomic_store_n(&g->workers[i].level_expanded, 0, __ATOMIC_RELAXED);
  }

  size_t chunk = (total_win + (size_t)g->n_workers - 1u) / (size_t)g->n_workers;
  if (chunk < TLX_BLOCK_CAP) chunk = TLX_BLOCK_CAP;
  g->ord_total_win = total_win;
  g->ord_chunk = chunk;
}

/* Phase C (parallel): each worker inserts its contiguous BFS slice into FpSet,
 * writes its own trace log & next_list blocks, and clears its shard slice. */
static void tlx_ord_phase_c(tlx_worker *w) {
  tlx_global *g = w->g;
  if (__atomic_load_n(&g->all_done, __ATOMIC_ACQUIRE)) return;

  size_t total = g->ord_total_win;
  size_t lo = (size_t)w->me * g->ord_chunk;
  if (lo < total) {
    size_t hi = (w->me + 1u == g->n_workers) ? total : lo + g->ord_chunk;
    if (hi > total) hi = total;
    int is_b64 = (g->table.kind == TLX_FP_BUCKET64);
    size_t tmask = g->table.mask;
    const uint8_t *tbuf = (const uint8_t *)g->table.buf;
    size_t line_sz = is_b64 ? sizeof(tlx_line64) : sizeof(tlx_line);
    for (size_t i = lo; i < hi; i++) {
      if (i + 16u < hi) {
        tlx_win_ref pref = g->ord_sorted[i + 16u];
        uint64_t pnfp = tlx_norm_fp(g->workers[pref.wid].cands[pref.cidx].fp);
        __builtin_prefetch(tbuf + ((size_t)pnfp & tmask) * line_sz, 1, 1);
      }
      tlx_win_ref ref = g->ord_sorted[i];
      tlx_worker *src = &g->workers[ref.wid];
      const tlx_cand *c = &src->cands[ref.cidx];
      const uint64_t *sw = src->cand_words + (size_t)ref.cidx * TLX_WORD_STORAGE;
      uint64_t nfp = tlx_norm_fp(c->fp);
      int ins = is_b64 ? tlx_fp_insert_bucket64_mt(&g->table, nfp)
                       : tlx_fp_insert_bucket48_mt(g, &g->table, nfp, (uint16_t)(w->me + 1u));
      if (__builtin_expect(ins < 0, 0)) {
        tlx_record_outcome(g, g->fp_fixed ? TLX_ST_FP_FULL : TLX_ST_FALLBACK, 0, 0, TLX_NO_PARENT);
        break;
      }
      uint64_t child_log = tlx_tracelog_push(&w->log, &g->alloc_bytes, g->maxmem, g->can_spill, w->me, c->parent_log, c->fp);
      if (__builtin_expect(child_log == TLX_LOG_ERR, 0) || !tlx_worker_push_next(w, sw, child_log)) {
        tlx_record_outcome(g, TLX_ST_FALLBACK, 0, 0, TLX_NO_PARENT);
        break;
      }
    }
    if (!__atomic_load_n(&g->stop, __ATOMIC_RELAXED) && !tlx_worker_flush_out(w)) {
      tlx_record_outcome(g, TLX_ST_FALLBACK, 0, 0, TLX_NO_PARENT);
    }
  }

  for (uint32_t s = w->me; s < TLX_ORD_SHARDS; s += g->n_workers) {
    tlx_ord_shard_clear(g, &g->ord_shards[s]);
  }
}

/* Phase D (single-threaded at Barrier 3): install next level & compute base_pos. */
static void tlx_ord_phase_d_commit(tlx_global *g) {
  if (__atomic_load_n(&g->all_done, __ATOMIC_ACQUIRE)) return;
  if (__atomic_load_n(&g->stop, __ATOMIC_ACQUIRE)) {
    __atomic_store_n(&g->all_done, 1, __ATOMIC_RELEASE);
    return;
  }

  size_t total_win = g->ord_total_win;
  for (uint32_t i = 0; i < g->n_workers; i++) {
    tlx_worker *w = &g->workers[i];
    tlx_block_list tmp = g->cur_lists[i];
    g->cur_lists[i] = w->next_list;
    g->cur_lists[i].cursor = 0;
    w->next_list = tmp;
    w->next_list.len = 0;
    w->next_list.cursor = 0;
    w->next_list.slabs = NULL;
    __atomic_store_n(&w->next_count, 0, __ATOMIC_RELAXED);
    w->cand_len = 0;
    w->win_len = 0;
    w->ord_dl_pos = UINT64_MAX;
  }

  uint64_t pos = 0;
  for (uint32_t i = 0; i < g->n_workers; i++) {
    for (size_t bi = 0; bi < g->cur_lists[i].len; bi++) {
      g->cur_lists[i].items[bi].base_pos = pos;
      pos += g->cur_lists[i].items[bi].len;
    }
  }

  g->fp_count += (uint64_t)total_win;
  tlx_stat_add(&g->workers[0].distinct_added, (uint64_t)total_win);
  g->cur_depth++;
  if (g->cur_depth > g->workers[0].max_depth) tlx_stat_set_u32(&g->workers[0].max_depth, g->cur_depth);
  __atomic_store_n(&g->cur_level_states, (uint64_t)total_win, __ATOMIC_RELAXED);
  g->solo_level = (g->n_workers > 1 && total_win < (uint64_t)g->n_workers * 64ULL) ? 1 : 0;
  g->active_workers = g->solo_level ? 1 : g->n_workers;
}
#endif

static void *tlx_worker_thread(void *arg) {
  tlx_worker *w = (tlx_worker *)arg;
  tlx_global *g = w->g;
  pthread_mutex_lock(&g->bar_mu);
  while (!g->workers_ready) {
    pthread_cond_wait(&g->bar_cv, &g->bar_mu);
  }
  pthread_mutex_unlock(&g->bar_mu);
  for (;;) {
    if (__atomic_load_n(&g->all_done, __ATOMIC_ACQUIRE)) break;
    if (!g->solo_level) {
      tlx_worker_expand_level(w, 1);
      tlx_sp_leave(g);
    } else if (w->me == 0) {
      tlx_worker_expand_level(w, 0);
      tlx_sp_leave(g);
    }
#if TLX_REP_ORDER
    if (g->rep_order) {
      tlx_barrier_wait(g);
      tlx_ord_phase_a(w);
      pthread_mutex_lock(&g->bar_mu);
      uint64_t gen = g->bar_gen;
      g->bar_arrived++;
      if (g->bar_arrived == g->n_workers) {
        g->bar_arrived = 0;
        tlx_level_install_ord(g);
        g->bar_gen = gen + 1;
        pthread_cond_broadcast(&g->bar_cv);
      } else {
        while (g->bar_gen == gen) {
          pthread_cond_wait(&g->bar_cv, &g->bar_mu);
        }
      }
      pthread_mutex_unlock(&g->bar_mu);
      tlx_ord_phase_c(w);
      pthread_mutex_lock(&g->bar_mu);
      uint64_t gen2 = g->bar_gen;
      g->bar_arrived++;
      if (g->bar_arrived == g->n_workers) {
        g->bar_arrived = 0;
        tlx_ord_phase_d_commit(g);
        g->bar_gen = gen2 + 1;
        pthread_cond_broadcast(&g->bar_cv);
      } else {
        while (g->bar_gen == gen2) {
          pthread_cond_wait(&g->bar_cv, &g->bar_mu);
        }
      }
      pthread_mutex_unlock(&g->bar_mu);
      continue;
    }
#endif
    /* Level barrier */
    pthread_mutex_lock(&g->bar_mu);
    uint64_t gen = g->bar_gen;
    g->bar_arrived++;
    if (g->bar_arrived == g->n_workers) {
      g->bar_arrived = 0;
      tlx_level_install(g);
      g->bar_gen = gen + 1;
      pthread_cond_broadcast(&g->bar_cv);
    } else {
      while (g->bar_gen == gen) {
        pthread_cond_wait(&g->bar_cv, &g->bar_mu);
      }
    }
    pthread_mutex_unlock(&g->bar_mu);
  }
  return NULL;
}

static void *tlx_progress_thread(void *arg) {
  tlx_global *g = (tlx_global *)arg;
  uint64_t wait_ms = g->progress_first_ms;
  while (!__atomic_load_n(&g->stop, __ATOMIC_RELAXED) && !__atomic_load_n(&g->all_done, __ATOMIC_RELAXED)) {
    uint64_t slept = 0;
    while (slept < wait_ms && !__atomic_load_n(&g->stop, __ATOMIC_RELAXED) && !__atomic_load_n(&g->all_done, __ATOMIC_RELAXED)) {
      uint64_t step = wait_ms - slept;
      if (step > 100) step = 100;
      struct timespec ts;
      ts.tv_sec = (time_t)(step / 1000);
      ts.tv_nsec = (long)((step % 1000) * 1000000ULL);
      nanosleep(&ts, NULL);
      slept += step;
    }
    if (__atomic_load_n(&g->stop, __ATOMIC_RELAXED) || __atomic_load_n(&g->all_done, __ATOMIC_RELAXED)) break;
    uint64_t gen = g->init_generated, dist = g->init_distinct, q = 0, expanded = 0;
    uint32_t md = 1;
    for (uint32_t i = 0; i < g->n_workers; i++) {
      gen += __atomic_load_n(&g->workers[i].generated, __ATOMIC_RELAXED);
      dist += __atomic_load_n(&g->workers[i].distinct_added, __ATOMIC_RELAXED);
      q += __atomic_load_n(&g->workers[i].next_count, __ATOMIC_RELAXED);
      expanded += __atomic_load_n(&g->workers[i].level_expanded, __ATOMIC_RELAXED);
      uint32_t d = __atomic_load_n(&g->workers[i].max_depth, __ATOMIC_RELAXED);
      if (d > md) md = d;
    }
    uint64_t cur_lvl = __atomic_load_n(&g->cur_level_states, __ATOMIC_RELAXED);
    if (cur_lvl > expanded) q += cur_lvl - expanded;
    fprintf(stdout, "P %" PRIu64 " %" PRIu64 " %" PRIu64 " %u\n", gen, dist, q, md);
    fflush(stdout);
    wait_ms = g->progress_every_ms > 0 ? g->progress_every_ms : 60000;
  }
  return NULL;
}

static int tlx_run_init(tlx_global *g) {
  int saved_st = g->single_threaded;
  g->single_threaded = 1;
  g->active_workers = 1;
  tlx_worker *w = &g->workers[0];
  int rc = init_fn(w);
  if (rc != TLX_OK) {
    tlx_record_outcome(g, rc == TLX_MISS ? TLX_ST_MISS : TLX_ST_FALLBACK, 1, 0, TLX_NO_PARENT);
    goto init_fail;
  }
  for (size_t i = 0; i < w->init_len; i++) {
    const uint64_t *s1 = TLX_WORDS > 0 ? (w->init_buf + i * TLX_WORDS) : w->init_buf;
    g->init_generated++;
    int in_model = 1;
#if TLX_N_CONSTRAINTS > 0
    int cr = tlx_check_constraints(s1);
    if (cr < 0) {
      tlx_record_outcome(g, TLX_ST_FALLBACK, 1, 0, TLX_NO_PARENT);
      goto init_fail;
    }
    in_model = cr;
#endif
#if TLX_FP_FALLIBLE
    uint64_t key = 0;
    int fp_rc = tlx_state_fp_checked(s1, &key);
    if (fp_rc < 0) {
      tlx_record_outcome(g, fp_rc == TLX_MISS ? TLX_ST_MISS : TLX_ST_FALLBACK, 1, 0, TLX_NO_PARENT);
      goto init_fail;
    }
    uint64_t real_fp = key;
#else
    uint64_t key = (TLX_DIRECT_BITSET_BITS > 0 && g->table.kind == TLX_FP_BITSET) ? s1[0] : tlx_state_fp(s1);
    uint64_t real_fp = (TLX_DIRECT_BITSET_BITS > 0 && g->table.kind == TLX_FP_BITSET) ? tlx_state_fp(s1) : key;
#endif
    int is_new = 1;
    if (in_model) {
      int ins = tlx_fp_insert(w, key, 1, 1);
      if (ins < 0) {
        goto init_fail;
      }
      if (g->grow_req) {
        tlx_sp_park(g);
        if (__atomic_load_n(&g->stop, __ATOMIC_RELAXED)) goto init_fail;
      }
      is_new = ins;
    } else {
#if TLX_PURE_INVS && !TLX_HAS_SYMMETRY
      if (real_fp != 0 && w->checked_outside &&
          w->checked_outside[real_fp & (TLX_CHECKED_OUTSIDE_SLOTS - 1u)] == real_fp) {
        is_new = 0;
      }
#endif
    }
    if (is_new) {
      uint64_t lr = tlx_tracelog_push(&w->log, &g->alloc_bytes, g->maxmem, g->can_spill, 0, TLX_NO_PARENT, real_fp);
      if (lr == TLX_LOG_ERR) {
        tlx_record_outcome(g, TLX_ST_FALLBACK, 1, 0, TLX_NO_PARENT);
        goto init_fail;
      }
      if (in_model) {
        g->init_distinct++;
        if (1u > w->max_depth) w->max_depth = 1u;
        if (!tlx_worker_push_next(w, s1, lr)) {
          tlx_record_outcome(g, TLX_ST_FALLBACK, 1, 0, TLX_NO_PARENT);
          goto init_fail;
        }
      }
#if TLX_N_INVS > 0
      uint32_t vidx = 0;
      int ir = tlx_check_invs(s1, &vidx);
      if (ir != 1) {
        if (ir == 0) {
          tlx_record_outcome(g, TLX_ST_INV_VIOLATED, 1, vidx, lr);
        } else {
          tlx_record_outcome(g, TLX_ST_FALLBACK, 1, 0, TLX_NO_PARENT);
        }
        goto init_fail;
      }
#endif
      if (!in_model) {
#if TLX_PURE_INVS && !TLX_HAS_SYMMETRY
        if (real_fp != 0) {
          if (!w->checked_outside) w->checked_outside = (uint64_t *)calloc(TLX_CHECKED_OUTSIDE_SLOTS, sizeof(uint64_t));
          if (w->checked_outside) w->checked_outside[real_fp & (TLX_CHECKED_OUTSIDE_SLOTS - 1u)] = real_fp;
        }
#endif
      }
    }
  }
  if (w->init_buf) {
    size_t ibytes = w->init_cap * (size_t)TLX_WORD_STORAGE * sizeof(uint64_t);
    free(w->init_buf);
    __atomic_fetch_sub(&g->alloc_bytes, ibytes, __ATOMIC_RELAXED);
    w->init_buf = NULL;
    w->init_len = 0;
    w->init_cap = 0;
  }
  w->distinct_added = 0;
  if (!tlx_worker_flush_out(w)) {
    tlx_record_outcome(g, TLX_ST_FALLBACK, 1, 0, TLX_NO_PARENT);
    g->single_threaded = saved_st;
    return 0;
  }
  g->single_threaded = saved_st;
  g->cur_depth = 0;
  tlx_level_install(g);
  return 1;

init_fail:
  w->distinct_added = 0;
  g->single_threaded = saved_st;
  return 0;
}

static void tlx_emit_trace_fps(tlx_global *g, uint64_t log_ref) {
  if (log_ref == TLX_NO_PARENT || log_ref == TLX_LOG_ERR) {
    fprintf(stdout, "T ERR\n");
    return;
  }
  size_t cap = 64, len = 0;
  uint64_t *fps = (uint64_t *)malloc(cap * sizeof(uint64_t));
  if (!fps) { fprintf(stdout, "T ERR\n"); return; }
  uint64_t cur = log_ref;
  while (cur != TLX_NO_PARENT) {
    uint32_t wid = (uint32_t)(cur >> 48);
    size_t idx = (size_t)(cur & ((1ULL << 48) - 1ULL));
    if (cur == TLX_LOG_ERR || wid >= g->n_workers || idx >= g->workers[wid].log.len) {
      free(fps);
      fprintf(stdout, "T ERR\n");
      return;
    }
    tlx_log_entry e = g->workers[wid].log.chunks[idx >> TLX_TRACE_CHUNK_SHIFT][idx & TLX_TRACE_CHUNK_MASK];
    if (len == cap) {
      if (cap > SIZE_MAX / (2u * sizeof(uint64_t))) {
        free(fps);
        fprintf(stdout, "T ERR\n");
        return;
      }
      cap *= 2;
      uint64_t *nf = (uint64_t *)realloc(fps, cap * sizeof(uint64_t));
      if (!nf) {
        free(fps);
        fprintf(stdout, "T ERR\n");
        return;
      }
      fps = nf;
    }
    fps[len++] = e.fp;
    cur = e.parent;
  }
  fprintf(stdout, "T %zu", len);
  for (size_t i = len; i > 0; i--) {
    fprintf(stdout, " %" PRIu64, fps[i - 1]);
  }
  fputc('\n', stdout);
  free(fps);
}

int main(int argc, char **argv) {
  tlx_global g;
  memset(&g, 0, sizeof(g));
  g.n_workers = 1;
  g.check_deadlock = 1;
  g.fp_limit = 1ULL << 30;
  g.maxmem = SIZE_MAX;
  size_t fp_init = 1ULL << 20;

  for (int i = 1; i < argc; i++) {
    if (strcmp(argv[i], "--workers") == 0 && i + 1 < argc) {
      long v = atol(argv[++i]);
      g.n_workers = (uint32_t)(v < 1 ? 1 : (v > 256 ? 256 : v));
    } else if (strcmp(argv[i], "--deadlock") == 0 && i + 1 < argc) {
      g.check_deadlock = atoi(argv[++i]) != 0;
    } else if (strcmp(argv[i], "--fp-init") == 0 && i + 1 < argc) {
      fp_init = (size_t)strtoull(argv[++i], NULL, 10);
    } else if (strcmp(argv[i], "--fp-limit") == 0 && i + 1 < argc) {
      g.fp_limit = (size_t)strtoull(argv[++i], NULL, 10);
    } else if (strcmp(argv[i], "--fp-fixed") == 0 && i + 1 < argc) {
      g.fp_fixed = atoi(argv[++i]) != 0;
    } else if (strcmp(argv[i], "--can-spill") == 0 && i + 1 < argc) {
      g.can_spill = atoi(argv[++i]) != 0;
    } else if (strcmp(argv[i], "--maxmem") == 0 && i + 1 < argc) {
      g.maxmem = (size_t)strtoull(argv[++i], NULL, 10);
    } else if (strcmp(argv[i], "--train-states") == 0 && i + 1 < argc) {
      g.train_states = strtoull(argv[++i], NULL, 10);
    } else if (strcmp(argv[i], "--train-ms") == 0 && i + 1 < argc) {
      g.train_ms = strtoull(argv[++i], NULL, 10);
    } else if (strcmp(argv[i], "--progress-first-ms") == 0 && i + 1 < argc) {
      g.progress_first_ms = strtoull(argv[++i], NULL, 10);
    } else if (strcmp(argv[i], "--progress-every-ms") == 0 && i + 1 < argc) {
      g.progress_every_ms = strtoull(argv[++i], NULL, 10);
    }
  }

  g.single_threaded = (g.n_workers == 1);
#if TLX_REP_ORDER
  g.rep_order = !g.single_threaded;
  for (uint32_t s = 0; s < TLX_ORD_SHARDS; s++) {
    pthread_mutex_init(&g.ord_shards[s].mu, NULL);
  }
#endif
  g.start_ns = tlx_now_ns();
  pthread_mutex_init(&g.sp_mu, NULL);
  pthread_cond_init(&g.sp_cv, NULL);
  pthread_mutex_init(&g.outcome_mu, NULL);
  pthread_mutex_init(&g.bar_mu, NULL);
  pthread_cond_init(&g.bar_cv, NULL);

  int use_bitset = 0;
#if TLX_DIRECT_BITSET_BITS > 0
  if (!g.fp_fixed) {
    size_t bbytes = (size_t)1ULL << (TLX_DIRECT_BITSET_BITS > 3 ? (TLX_DIRECT_BITSET_BITS - 3) : 0);
    if (bbytes <= g.maxmem / 4) use_bitset = 1;
  }
#endif
  if (!tlx_table_init(&g.table, fp_init, use_bitset, g.maxmem, !g.fp_fixed && g.can_spill, &g.alloc_bytes, 0)) {
    fprintf(stdout, "R %d 0 0 0 0 0 0 0 0 0\n", TLX_ST_FALLBACK);
    fflush(stdout);
    goto destroy_sync;
  }

  g.workers = (tlx_worker *)calloc(g.n_workers, sizeof(tlx_worker));
  g.cur_lists = (tlx_block_list *)calloc(g.n_workers, sizeof(tlx_block_list));
  if (!g.workers || !g.cur_lists) {
    free(g.workers);
    free(g.cur_lists);
    tlx_table_free(&g.table, &g.alloc_bytes);
    fprintf(stdout, "R %d 0 0 0 0 0 0 0 0 0\n", TLX_ST_FALLBACK);
    fflush(stdout);
    goto destroy_sync;
  }
  for (uint32_t i = 0; i < g.n_workers; i++) {
    g.workers[i].g = &g;
    g.workers[i].me = i;
#if TLX_REP_ORDER
    g.workers[i].ord_dl_pos = UINT64_MAX;
    g.workers[i].ord_dl_log = TLX_NO_PARENT;
    g.workers[i].ord_viol_key = UINT64_MAX;
#endif
    tlx_list_init(&g.workers[i].next_list);
    tlx_tracelog_init(&g.workers[i].log);
    tlx_list_init(&g.cur_lists[i]);
#if TLX_N_APROPS == 0
    if (g.table.kind != TLX_FP_BITSET) {
      size_t sc_bytes = (size_t)TLX_SEEN_CAP * sizeof(uint64_t);
      if (sc_bytes * (size_t)g.n_workers <= g.maxmem / 8 &&
          tlx_mem_reserve(&g.alloc_bytes, g.maxmem, g.can_spill, sc_bytes)) {
        g.workers[i].seen_cache = (uint64_t *)calloc(TLX_SEEN_CAP, sizeof(uint64_t));
        if (!g.workers[i].seen_cache) {
          __atomic_fetch_sub(&g.alloc_bytes, sc_bytes, __ATOMIC_RELAXED);
        }
      }
    }
#endif
  }

  if (tlx_run_init(&g)) {
    if (g.progress_first_ms > 0) {
      fprintf(stdout, "I %" PRIu64 " %" PRIu64 "\n", g.init_generated, g.init_distinct);
      fflush(stdout);
    }
    if (!g.all_done) {
      pthread_t prog_thr;
      int prog_started = 0;
      if (g.progress_first_ms > 0) {
        if (pthread_create(&prog_thr, NULL, tlx_progress_thread, &g) == 0) {
          prog_started = 1;
        }
      }
      if (g.single_threaded) {
        while (!g.all_done) {
          tlx_worker_expand_level(&g.workers[0], 0);
          tlx_level_install(&g);
        }
      } else {
        pthread_t *thrs = (pthread_t *)malloc(g.n_workers * sizeof(pthread_t));
        if (!thrs) {
          tlx_record_outcome(&g, TLX_ST_FALLBACK, 0, 0, TLX_NO_PARENT);
        } else {
          g.workers_ready = 0;
          uint32_t spawned = 1;
          for (uint32_t i = 1; i < g.n_workers; i++) {
            if (pthread_create(&thrs[i], NULL, tlx_worker_thread, &g.workers[i]) != 0) {
              break;
            }
            spawned++;
          }
          pthread_mutex_lock(&g.bar_mu);
          if (spawned < g.n_workers) {
            tlx_record_outcome(&g, TLX_ST_FALLBACK, 0, 0, TLX_NO_PARENT);
            __atomic_store_n(&g.all_done, 1, __ATOMIC_RELEASE);
          }
          g.workers_ready = 1;
          pthread_cond_broadcast(&g.bar_cv);
          pthread_mutex_unlock(&g.bar_mu);
          if (spawned == g.n_workers) {
            tlx_worker_thread(&g.workers[0]);
          }
          for (uint32_t i = 1; i < spawned; i++) {
            pthread_join(thrs[i], NULL);
          }
          free(thrs);
        }
      }
      if (prog_started) {
        __atomic_store_n(&g.all_done, 1, __ATOMIC_RELEASE);
        pthread_join(prog_thr, NULL);
      }
    }
  }

  uint64_t total_gen = g.init_generated;
  uint64_t total_dist = g.init_distinct;
  uint32_t max_depth = g.init_generated > 0 ? 1 : 0;
  uint64_t outdeg[32];
  memset(outdeg, 0, sizeof(outdeg));
  uint64_t left = 0;

  for (uint32_t i = 0; i < g.n_workers; i++) {
    tlx_worker *w = &g.workers[i];
    total_gen += w->generated;
    total_dist += w->distinct_added;
    if (w->max_depth > max_depth) max_depth = w->max_depth;
    for (int b = 0; b < 32; b++) outdeg[b] += w->outdegree[b];
    if (g.status != TLX_ST_OK) {
      left += w->next_count + w->cur_block_left;
      for (size_t bi = g.cur_lists[i].cursor; bi < g.cur_lists[i].len; bi++) {
        left += g.cur_lists[i].items[bi].len;
      }
    }
  }

  if (g.status == TLX_ST_TRAIN_DONE) {
    /* Clean exit for PGO profile flush */
    goto cleanup;
  }

  fprintf(stdout, "R %d %d %" PRIu64 " %" PRIu64 " %" PRIu64 " %" PRIu64 " %u %" PRIu64 " %u %" PRIu64 "\n",
          g.status, g.in_init, g.init_generated, g.init_distinct, total_gen, total_dist,
          max_depth, left, g.viol_idx, g.fp_full_entries);
  fprintf(stdout, "O");
  for (int b = 0; b < 32; b++) fprintf(stdout, " %" PRIu64, outdeg[b]);
  fputc('\n', stdout);
  if (g.status == TLX_ST_INV_VIOLATED || g.status == TLX_ST_APROP_VIOLATED || g.status == TLX_ST_DEADLOCK) {
    tlx_emit_trace_fps(&g, g.viol_log);
  }
  fflush(stdout);

cleanup:
  for (uint32_t i = 0; i < g.n_workers; i++) {
    tlx_slab_free_all(g.cur_lists[i].slabs);
    free(g.cur_lists[i].items);
    tlx_slab_free_all(g.workers[i].next_list.slabs);
    free(g.workers[i].next_list.items);
    tlx_slab_free_all(g.workers[i].free_slabs);
    tlx_tracelog_free(&g.workers[i].log);
    free(g.workers[i].seen_cache);
    free(g.workers[i].checked_outside);
    free(g.workers[i].init_buf);
#if TLX_REP_ORDER
    free(g.workers[i].cands);
    free(g.workers[i].cand_words);
    free(g.workers[i].wins);
#endif
  }
#if TLX_REP_ORDER
  free(g.ord_counts);
  free(g.ord_sorted);
  for (uint32_t s = 0; s < TLX_ORD_SHARDS; s++) {
    free(g.ord_shards[s].slots);
  }
#endif
  free(g.workers);
  free(g.cur_lists);
  tlx_table_free(&g.table, &g.alloc_bytes);
destroy_sync:
#if TLX_REP_ORDER
  for (uint32_t s = 0; s < TLX_ORD_SHARDS; s++) {
    pthread_mutex_destroy(&g.ord_shards[s].mu);
  }
#endif
  pthread_mutex_destroy(&g.sp_mu);
  pthread_cond_destroy(&g.sp_cv);
  pthread_mutex_destroy(&g.outcome_mu);
  pthread_mutex_destroy(&g.bar_mu);
  pthread_cond_destroy(&g.bar_cv);
  return 0;
}

#endif
