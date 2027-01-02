# Inventory of `unsafe` code

This is the audit of every `unsafe` block, `unsafe fn`, `unsafe trait`, `unsafe impl`, raw pointer,
`transmute`, unchecked index and lifetime-erasing thread-local in `crates/`, plus the FFI boundary
to generated C and the address-keyed caches that would misbehave if an address were reused. Keep
it current: new `unsafe` needs a relevant local safety argument and a reviewed file
entry below. `python3 scripts/unsafe_inventory.py` reconciles the register with source;
`doccheck.py` runs the same check.

**Summary.** The workspace has no `static mut` and no `ManuallyDrop`. `unsafe` falls into six
areas: the lock-free fingerprint set and its exclusive-access operations (`tlx-runtime`); the FFI
boundary to generated C and the JIT (`tlx-native`, `tlx-compile`); the append-only string interner
(`tlx-value`); I/O and OS calls (`libc`: `mmap`, `fcntl`, `statvfs`, signals, `sysconf`); byte
reinterpretation of plain-old-data; and lifetime erasure for scoped job and statistics callbacks.
Where an `unsafe fn` or `unsafe trait` is declared, the caller contract is a `# Safety` doc
section; `unsafe` blocks and `unsafe impl`s carry a `// SAFETY:` comment directly above them.
Tool results in [Miri](#miri) and [Tools](#tools) are historical reports, not
current-revision certification. [`.github/workflows/sanitizers.yml`](../.github/workflows/sanitizers.yml)
now reruns them on `main`, nightly and the pull-request paths that can change `unsafe` code, and a
passing run certifies that revision only. File coverage and local contract review do not establish
absence of undefined behavior.

Status values: **doc** = invariant documented as `SAFETY`/`# Safety` and checked at the call paths;
**assert** = a runtime check or `debug_assert` backs it; **test** = a test exercises the contract;
**removed** = the `unsafe` that used to be here is gone.

## 1. Inventory

Locations name files and functions (line numbers drift).

### tlx-value, tlx-layout

| # | Location | What | Invariant relied on | Status |
|---|---|---|---|---|
| 1 | `tlx-value/src/intern.rs`: `write_entry`, `entry`, `Sym::from_id` | append-only segmented table, read without a lock | an entry is initialized once under its shard lock before publishing a `Sym`; `unsafe Sym::from_id` requires an existing published symbol; safe `Sym::try_from_id` locks every shard before checking NEXT, so it waits for allocated but unwritten ids; segment pointers use Release/Acquire | Safety contracts; concurrent interning and checked-publication tests |
| 2 | `tlx-layout/src/dynval.rs`: `lookup_unchecked`; `layout.rs`: `decode_unchecked`, `Layout::decode_var_unchecked`, `Layout::decode_state_unchecked`; `layout_tree/mod.rs`: `LayoutNode::decode_unchecked`; `layout_tree/transcode.rs`: `LayoutTranscoder::transcode_unchecked`, `NodeTranscoder::transcode_unchecked`, `transcode_unchecked`; `permute/explicit.rs`, `permute/factor/mod.rs`: `apply_unchecked` | trusted raw words become `Value`/`Sym` | active Dyn handles originate in this process's `intern`, or tables restored in symbol-then-Dyn order, and are published through synchronization; unchecked recursive decoding and packed top-level scalar/bitset extraction preserve this contract for active child slots (`Dyn`/`Ref` remain word-aligned) | unsafe raw entry points with Safety contracts; safe lookup/decode/permute/transcode reject invalid handles and non-zero packed padding bits before materializing a value; `raw_handles` tests and Miri |

### tlx-runtime

| # | Location | What | Invariant relied on | Status |
|---|---|---|---|---|
| 3 | `fpset/table.rs`: `MappedBuf` (`zeroed`, `discard_bytes`, `Drop`, `unsafe impl Send/Sync`); `fpset/overflow.rs`: `alloc_demand_zero`, `free_demand_zero`, `page_size`, `Overflow` (`try_push`, `get`, `Drop`, `fixed_resident_bytes`, `unsafe impl Send/Sync`) | backing storage for open-addressing fingerprint tables (anonymous `mmap` with `MADV_HUGEPAGE` on Linux for `>= 1 MiB`, over-mapped and trimmed so the retained range starts on a `REHASH_CHUNK_BYTES` boundary, `alloc_zeroed` otherwise; `madvise` page reclamation on rehashed units; freed with `munmap`/`dealloc`) and lock-free demand-zero overflow storage (single demand-zero mapping for fixed caps, demand-zero segments for growing tables) | `MappedBuf` and `Overflow` uniquely own their allocations and expose shared access only through zero-valid atomics; `discard_bytes` is called only on completed rehash units while no thread touches them (rounded inward to OS page boundaries); the ranges stay mapped with zero-valid atomic slots, so reads afterwards are sound even though their contents are reset (zero on Linux, unspecified on macOS); the chunk-aligned base keeps every discard range whole-huge-page aligned; `Overflow` publishes demand-zero segments via `AcqRel`/`Acquire` CAS, unmaps losing candidates untouched, and frees exclusively on drop | `# Safety` on `discard_bytes`, `discard_slot_range`, and `free_demand_zero`; test-only assertion surfaces a failed `madvise` with its errno; doc on each block and impl |
| 4 | `fpset/table.rs`: `Raw64::slot`, `Compact::line`, `Table::fault_pages` (tests); `fpset/prefetch.rs`: `prefetch_line`, tests (`grow_to`); `fpset/raw_probe.rs`: `FpProbeView` (`contains_fast`, `unsafe impl Send/Sync`) | unchecked slot and 64-byte cache-line `Line` pointer arithmetic on the hot path; volatile page writes in a test-only faulting helper; architectural read-only L1 cache-line prefetch hints (`_mm_prefetch` on x86_64, `asm!("prfm pldl1keep, ...")` on aarch64, no-op under Miri/other arches); lifetime-bounded read-only `FpProbeView<'a>` atomic loads (`Relaxed` on `Raw64`, `Acquire` on `Compact48` `hi` + `Relaxed` on `lo`) bounded by `PROBE_CAP <= 28 < d_inline_max` | callers keep `i < n + OVERFLOW = len` and `g < lines = len.div_ceil(SLOTS_48)`: `home = fp * n >> 64 < n`, probes never wrap and stop at `len`, and inserts are refused (`Full`) at 90% load, far below `OVERFLOW`; `fault_pages` writes inside an exclusively owned zeroed table buffer; prefetch instructions are read-only, non-faulting hints on in-bounds pointers into the live `MappedBuf`; `FpProbeView<'a>` borrows `&'a FpSet` only when `!spilling()`, is dropped strictly before any `SP_GROW`/`rotate` safepoint or explorer callback, and observes monotonic insert-only slots (zero false positives) | `debug_assert`; `const` layout asserts; doc; `fpset::prefetch::tests` and `tlx-runtime/tests/fpset_probe.rs` |
| 5 | `fpset/mod.rs`: `UnsafeCell<Table>`, `UnsafeCell<Option<Box<Disk>>>`, `unsafe impl Sync for FpSet`, and the `unsafe fn`s `disk_mut`, `insert_exclusive`, `make_room`, `grow`, `grow_to`, `rotate`, `install_merge`, `drop_old`, `clear_exclusive`, `for_each_in_table_part`, `reserve`, `add_run` | `&self` methods read or replace the table and the disk tier | slots are atomics and runs are immutable `Arc`s, so shared use is read-only; replacing or changing the table or disk tier happens only under the **exclusive-access contract**: no other thread uses the set (except atomic counters like `len` and `old_bytes`) | `# Safety` on each `unsafe fn`; SAFETY on each `UnsafeCell` access and the `impl Sync`. High consequence if violated (use after free of a replaced table); no violating path known |
| 6 | `fpset/disk.rs`: page lookup | `slice::from_raw_parts` over a mapped page of fingerprints | the page holds `n` fingerprints, 8-byte aligned (`map_run`), within the live mapping | doc |
| 7 | `explore/mod.rs` (`drop_old`, `clear_exclusive` calls); `explore/relief.rs` (`install_merge`, `grow_to`, `rotate` calls); `explore/checkpoint/write.rs` (`for_each_in_table_part`, `_exit` on a configured abort); `explore/checkpoint/recover.rs` (`reserve`, `add_run`) | calls into `FpSet`'s exclusive-access operations | every active worker is parked (or none runs) and the others hold no reference into the set; checkpoint, recover, and sweep-line stratum-reset calls run before the workers start or at a level barrier | doc at every call site |
| 8 | `explore/safepoint.rs`: `JobFn` (`unsafe impl Send`), `Crew::broadcast` (`transmute` erasing a lifetime), `run_part` (raw deref); `explore/pipe.rs`: `PipeRing::{pop_front, clear}` | scoped jobs on a worker crew; fixed-capacity `MaybeUninit<T>` ring buffer (`PIPE_CAP = 16`) for software-pipelined successor prefetching | for `safepoint`: the pointee is `Sync`; the pointer is dereferenced only while the broadcast that owns it waits for its parts (each counted in `running`), so the closure is alive at every call; a panic in a part is caught and re-raised by the executor. For `PipeRing`: `N` is a non-zero power of two (compile-time asserted), `head < N`, `len <= N`, and initialized slots are exclusively `(head + i) & (N - 1)` for `0 <= i < len`; `pop_front` and `clear` advance `head` and decrement `len` before `assume_init_read` / `assume_init_drop` so unwinds never double-drop | doc; `explore::pipe::tests` (wrap-around, partial drain, drop/panic drop-count checks) |
| 9 | `live.rs`: `SOURCE` thread-local, `current`, `with_source` | `transmute` erasing the lifetime of `&dyn Source`; deref in `current()` | the pointer is installed only for the dynamic extent of `with_source(src, f)` and restored on return and on unwind (a guard-returning API that could be leaked or dropped out of order was replaced by this one) | doc; tests for nesting and panics |
| 10 | `io/mod.rs`: `unsafe trait Plain` (impls for `u8`, `u16`, `u32`, `u64`, `[u64; 2]`), `as_bytes`, `as_bytes_mut` | reinterprets `[T]` as bytes | `T: Plain` has no padding and every bit pattern is a valid `T` | `# Safety` contract on the trait; SAFETY on each block |
| 11 | `io/mod.rs`: `localtime_r`, `statvfs` | libc calls on zeroed `tm` / `statvfs` | an all-zero value is valid; the path is a NUL-terminated C string; the calls write only the struct they are given | doc |
| 12 | `io/store.rs`: `F_NOCACHE`, hole punching (`punch_hole`), `BlockStore::{map, map_sequential}` (`mmap`, `madvise`), `Mapping` (`unsafe impl Send/Sync`, `bytes`, `Drop` with `munmap`), `sysconf`; `io/mapped.rs`: `MappedSlice::as_slice` | OS calls on files the store opened; read-only mappings and typed `Plain` slice views | descriptors come from files the store opened; hole-punch offsets and lengths are page-aligned; mappings are read-only (`PROT_READ | MAP_SHARED`), unmapped strictly before unlinking the backing `BlockStore`; `Mapping::bytes` asserts bounds; `MappedArrayBuilder` enforces a single disjoint writer partition (`partitioned`) and range-checked writes so `written == len` proves full file initialization, and `finish` verifies unique store ownership (`Arc::strong_count == 1`), byte length `<= isize::MAX`, and `align_of::<T>()` alignment before `MappedSlice::as_slice` reinterprets `T: Plain` | doc; `assert`; mapped round-trip, retry-rejection, and quota tests |
| 13 | `io/durable.rs`: `sync_file` (macOS `fsync`) | `libc::fsync` on a valid descriptor | the descriptor is the open file's (the lock file uses std `File::try_lock`, the drive-cache flush std `sync_all`) | doc |
| 14 | `io/spillvec.rs`: `Iter::next`, `next_block` | `*self.ptr` and `*self.ptr.add(self.pos)` through a raw pointer into the current block | `ptr`/`len` point to the values of `cur` (a borrowed or owned block) and are refreshed only when the next block is loaded, so they stay valid while `pos < len` | doc on both derefs |
| 15 | `queue/codec.rs`: `put_raw`, `get_raw`, `put_xor`; `queue/reader.rs`: `Reader::next`; `explore/order/store.rs`: `CandStore::get`; `explore/order/positions.rs`: `Counts::zeros`, `NewClasses::new` | reinterprets `[u64]` as little-endian bytes (`from_raw_parts`), `copy_nonoverlapping`, `Vec::set_len` over reserved spare capacity; calls the `unsafe` `StateCodec::decode_trusted`/`decode_into_trusted`; converts uniquely owned zeroed `Box<[u32]>`/`Box<[u64]>` into `Box<[AtomicU32]>`/`Box<[AtomicU64]>` | little-endian targets only (the big-endian path is safe); the destination has exactly the words' bytes and does not overlap the source; exactly the bytes counted by `at` were written before `set_len`; a decoded record comes from the codec's encoder, or from a spilled segment whose bytes were verified against the checksums retained when the encoding was written (encoded-state contract below); `AtomicU32`/`AtomicU64` match `u32`/`u64` size, alignment (compile-time asserted) and representation on uniquely owned boxes | doc; `const` size/align asserts |
| 16 | `mem.rs`: `rss_bytes`, `physical_bytes` | `proc_pid_rusage` on a zeroed `rusage_info_v2` (macOS), `sysconf` | the flavor fills exactly that struct and writes only it; `sysconf` has no preconditions | doc |

### tlx-native, tlx-compile (generated code)

Contract, written on the module `tlx-native/src/native.rs`: loading native code is an
explicit unsafe trust boundary. `NativeLib::load` and `load_with` require the caller to
trust the code, dependencies, initializers, compiler, cache and path resolution.
`build::build` accepts arbitrary C; its content hash and atomic rename provide cache
reuse/publication, not authentication or an ABI proof. `dlopen` can execute initializers
before any metadata check, and calling `tlx_info` already requires its correct signature.
The loader reads only its version prefix before accepting the full metadata layout;
matching ABI/region/refop hashes detect incompatibility, not malicious code or invalid
pointers. Metadata and its string arrays must be immutable, readable and live with the
library. Entry points must obey state spans, callback signatures, call-scoped context
lifetimes and concurrency requirements. `NativeLib` owns the `Library` with the pointers.

All direct path-loader callers are reviewed in these files (rerun
`rg -n 'NativeLib::load|Self::load_with' crates`):

- `tlx-compile/src/enc/native.rs`: staged C builds consume only `CGen` output from verified
  IR and the corresponding region/refop tables; the VIEW build uses verified VIEW IR and
  its refop table. Both rely on the configured compiler/cache being trusted.
- `tlx-testkit/src/diff.rs`: the differential harness builds `CGen` output from verified
  IR with the same refop table and no regions, using a trusted test compiler/cache.
- `tlx-native/tests/native.rs`, `tests/bench_native.rs`: reviewed `COUNTERS` fixture with
  static metadata, two-word state buffers and no callbacks requiring tables. Refop
  rejection variants change only well-formed metadata and are never executed.
- `tlx-native/tests/mixed.rs`: reviewed `LIB` fixture's argument/result buffers match
  `table()`; version/count/hash rejection variants retain readable metadata. Its `saved`
  handle is touched only by the one single-threaded ended-call test; other entry points
  do not access it. Stale handles are checked by the host, never dereferenced by C.
- `tlx-compile/tests/mixed_cgen.rs`, `tests/jit_mixed.rs`: `CGen` output from verified IR,
  with the exact region table used by emission and host callbacks.
- `tlx-compile/tests/mixed_regions.rs`: reviewed hand-written `LIB` with `WORDS`-sized
  state buffers and argument/result slots matching `table()`.
- `tlx-compile/tests/exec_region.rs`: reviewed probe with two-word states and a single
  scalar input/output matching its host signature.

Every call has a local safety argument. Compile-fail doctests forbid safe path loading;
ABI, region and refop rejection tests use well-formed fixtures, without malicious-library
or UB probes. `loaded_library_keeps_code_and_metadata_alive` removes backing files and
build inputs, moves the sole library owner to another thread, then exercises Init, Next,
invariant and copied metadata. It proves positive keepalive behavior without invoking
pointers after their owner is dropped.

| # | Location | What | Invariant relied on | Status |
|---|---|---|---|---|
| 17 | `native.rs`: `NativeLib::{load, load_with}`, `strings`; caller files listed above | `dlopen`, `tlx_info` and symbol lookups, C strings | unsafe caller establishes trusted code and valid metadata before any version check; table checks reject incompatibility; owned `Library` keeps code/data alive | `# Safety`, local caller proofs, compile-fail and keepalive/rejection tests |
| 18 | `native.rs`: `check_len`, `check_probe`, `NativeLib::{init_flat, next_flat, next_dedup, next_all_flat, next_all_dedup_bounded, init_mixed_flat, next_mixed_flat, next_mixed_dedup, init_states, successors, invariant_*, invariants_all_raw, action_property_*, ...}` (`unsafe fn call`/`call_with_probe`/`call_mixed`/`call_mixed_with_probe`); `probe.rs`: `unsafe fn RawProbe::{from_raw_parts, with_fp_fn, with_orbit}`; `tlx-compile/src/enc/model/tier.rs`: `raw_probe_of`, `raw_probe_small_orbit`, `raw_probe_factor_sym`, `raw_probe_semi_factor_sym`, `raw_probe_projected_view`, `raw_probe_projected_orbit`, `small_orbit_fp_cb`, `factor_sym_fp_cb`, `semi_factor_sym_fp_cb`, `projected_view_fp_cb`, `projected_orbit_fp_cb` | passes `s.as_ptr()`, local out-param pointers (`&mut failed_action`, `&mut status`), and the offset-0 `ProbeCtx` (`tlx_probe_ctx`) with pre-reserved direct slab pointers (`out_words`, `out_fps`, `out_filtered_before`, `out_actions`), optional flat `OrbitCtx` (`tlx_orbit_ctx`), and optional non-unwinding `fp_fn` / `fp_ctx` to C/JIT, which reads `words` words, canonicalizes/hashes inline or via `fp_fn`, performs bounded read-only atomic loads on `table_ptr`, and writes `0..slot < slab_cap` emitted states directly into `Vec` spare capacity | `s.len() == words`, enforced by `check_len` with an `assert!` in release builds too (one compare next to an FFI call); out-parameters live on the caller's stack for the entire call; `RawProbe<'a>` borrows a live `FpProbeView<'_>` whose active unspilled `Table` cannot grow or rotate during the non-parking C/JIT call, plus (for symmetry/projected views) `&'a SmallOrbitTable` / `&'a FactorFpCtx<'a>` / `&'a SemiFactorFpCtx<'a>` / `&'a ProjectedViewFpCtx<'a>` / `&'a ProjectedOrbit` borrowed from `&EncModel` or the caller's stack for `'a`; `OrbitCtx` is stored by value inside `RawProbe<'a>` and bound to `probe_ctx.orbit` only while `probe` is stationary for the synchronous native call; `small_orbit_fp_cb`, `factor_sym_fp_cb`, `semi_factor_sym_fp_cb`, `projected_view_fp_cb`, and `projected_orbit_fp_cb` are thread-safe, infallible `extern "C"` functions over non-`Ref`/non-`Dyn` encoded states that abort rather than unwinding across FFI; `arm_slab` derives raw spare-capacity pointers after `CallCtx` is pinned and `commit_slab` verifies `n <= slab_cap` before `Vec::set_len` and clears all raw pointers; `const` / C `_Static_assert` checks pin `ProbeCtx`, `OrbitCtx`, `WordPerm`/*Op, and `Compact48` line layouts across `tlx-layout`, `tlx-runtime`, `tlx-native`, `tlx_abi.h`, and JIT `emit_slab.rs` | assert; `const` / `_Static_assert` ABI checks; tests `short_state_is_refused`, `abi_header_matches_the_rust_descriptor`, `fused_next_all_and_inv_all_partial_bailout_and_prio`, `dedup_prefilter`, `orbit_prefilter`, `projected_view_orbit`, `semi_factorized_sym` |
| 19 | `callbacks.rs`: `CallCtx::{arm_slab, commit_slab}`, `ActionScratch::fold_into_runs`, `commit_words`, `commit_dedup_meta`, `words_spare_ptr`, `u64_spare_ptr`, `push_state_words`, `emit_cb`, `error_cb`, `miss_cb`, `eval_cb`, `elems_cb`, `mark_cb`, `release_cb`, `ref_op_cb`, `ref_elems_cb`; `mixed.rs`: `unsafe fn Args::new`, `Args::get` | `*mut c_void` to `&mut CallCtx` (with `ProbeCtx` at offset 0); `Vec::set_len` / `MaybeUninit::assume_init` committing `n <= slab_cap` states written directly by C/JIT into pre-reserved `out_*` spare capacity; `slice::from_raw_parts(state, words)` (when `words > 0`); reads of `tlx_arg` slots and encodings of the sizes in the region signature; result written to `out` | `cx` is the `CallCtx` of the current call (`offset_of!(CallCtx, probe) == 0`); `arm_slab` reserves at least `slab_cap` spare slots (`words == 0` leaves `out_words` null) and publishes pointers only after `CallCtx` is pinned; `commit_slab` runs before any `Vec` mutation (both in `emit_cb` and on FFI exit), asserts `emitted_count - slab_base <= slab_cap`, commits only the initialized prefix `0..n`, and clears `out_*`/`slab_cap` before Rust borrows or reallocates the `Vec`s; `state` has `words` words (or is ignored when `words == 0`, or NULL where allowed); `EmitSink::{Flat, FlatTagged}` append directly without `Box<[u64]>` or per-transition `catch_unwind` (allocator OOM aborts); `EmitSink::{DedupFlat, DedupFlatTagged}` consume C/JIT's precomputed `candidate_fp` on cold slab overflow without `catch_unwind`; `EmitSink::Slice` borrows `&[u64]` under `catch_unwind`; the library was generated for the region table whose `(n_regions, regions_hash)` it reports (checked at load and on every call), so `args`/`out` match the signatures; mixed-mode handles carry an epoch checked against their arena slot (stale, released or forged handle: panic) | doc; assert before `set_len`; a panic in a user/region callback is caught (`catch_unwind`), the C/JIT call is stopped, and the panic is resumed after return; tests `panic_in_emit_propagates`, `flat_slabs_early_stop_and_zero_word_states`, `fused_next_all_and_inv_all_partial_bailout_and_prio`, `dedup_prefilter`, `orbit_prefilter`, and `tlx-native/tests/mixed.rs` |
| 20 | `native.rs`: `NativeLib::from_entry_points` (`unsafe fn`) | builds a library from in-memory entry points (the JIT) | the entry points implement the ABI for these sizes and live as long as the keep-alive object | `# Safety` |
| 21 | `tlx-compile/src/jit/rt.rs`: all out-of-line helpers (`words`, `words_mut`, `memmove`, `memzero`, `eq_words`, `fp_words`, `divn`, `pow`, `gcd`, `sorted_member`, `sorted_insert`, `sorted_add`, `sorted_op`, `sorted_map`, `sorted_map_find`, `sorted_map_insert`, `sorted_map_del`, `sorted_map_add`, `sorted_map_merge`, `sorted_map_dom`, `subsets_init`, `subsets_next`, `order_indices`, `order_strided_indices`, `order_bit_indices`) | `unsafe fn`s and blocks dereferencing `i64` pointer arguments from Cranelift-generated code | same contract as the C `runtime.h` helpers: called only by JIT code, with pointers and sizes matching the encodings (states of `words` words, `tlx_arg` slots as the call site's signature describes them, `it` a `SubsetsIter` slot, `out` valid for the result) | module/per-helper span, initialization, alias and panic contracts; fresh-output and overlapping-input regression tests |
| 22 | `tlx-compile/src/jit/mod.rs`: `Keep` (`unsafe impl Send/Sync`, `Drop` with `free_memory`), entry-point `transmute`s, `fingerprint_fn`, the `from_entry_points` call | owns the JIT module and casts finalized function addresses to the ABI types | after `finalize_definitions` the module is used only to free its memory on drop (together with the library that holds the pointers); each finalized function has the signature of its ABI entry point; constants (`Statics`) are immutable | doc on each; JIT tests (`TLX_JIT=1 TLX_JIT_VERIFY=1`) |

`tlx-compile/src/encoded_order.rs` shares insertion sorting between initialized
host buffers and fresh JIT buffers. Its `indices_uninit` / `bit_indices_uninit`
accept `MaybeUninit<u64>` output: each iteration reads only the prefix written
by earlier iterations, and shifts copy initialized words. Initialized wrappers
preserve the exclusive borrow and equal `u64` / `MaybeUninit<u64>` layouts;
every write is initialized, including when malformed input causes a panic.
JIT adapters provide a disjoint output allocation of cardinality / universe
slots, without forming a `u64` reference before initialization. Fresh-output
ordering tests cover these paths under targeted Miri.

Trusted host decoding is additionally audited in `tlx-compile/src/exec/fast/`,
`enc/{model,mixed}.rs`,
`enc/model/{checks,exec,fingerprint,tier,view,symmetry}.rs`,
`enc/model/symmetry/{order,branch,branch_words,semi,tests}.rs`, and `tlx-testkit/src/diff.rs`:
unsafe calls use the matching layout/program and encoder-produced state,
constant or region words, synchronized when crossing threads. Generated projection orbits
use a tuple layout with exactly the VIEW encoding's component shapes and offsets; the
existing permutation routine receives only words produced by that matching VIEW encoder.
Public raw
closure-executor entry points carry this obligation in their Safety contracts.
Runtime `queue/reader.rs` and `explore/order/store.rs` call trusted codec methods only for
encoder-produced records (or validated recovered records), as described above.

### tlx-front, tlx-cli, tlx-base

| # | Location | What | Invariant relied on | Status |
|---|---|---|---|---|
| 23 | `tlx-front/src/parse.rs`: `unsafe fn set_allocator`; call and `ts_{malloc,calloc,realloc,free}` hooks in `tlx-cli/src/process.rs` | installs mimalloc wrapped with `mi_usable_size` heap accounting as tree-sitter's allocator | the four hooks delegate to one allocator's `mi_malloc`/`mi_calloc`/`mi_realloc`/`mi_free`, never return null for non-zero sizes, align as `malloc`, and read `mi_usable_size` only on live non-null pointers strictly before realloc/free; installed once before any parse and before the threads that parse exist | `# Safety`; SAFETY at every hook and call; `tree_sitter_allocator_hooks_cancel_to_zero` test |
| 24 | `tlx-cli/src/process.rs`: production mimalloc FFI `extern "C"` block (`mi_collect`, `mi_option_set`, `mi_malloc`, `mi_calloc`, `mi_realloc`, `mi_free`, `mi_usable_size`), test-only `process::tests` mimalloc FFI assertions (`mi_version`, `mi_option_get`, `mi_reserve_os_memory_ex`, `mi_arena_contains`, `mi_heap_new_in_arena`, `mi_heap_malloc`, `mi_heap_delete`), `prctl(PR_SET_THP_DISABLE)`, `signal(SIGPIPE, SIG_DFL)`; `tlx-base/src/heap.rs`: `unsafe impl GlobalAlloc for CountingAlloc<A>` (and `tlx-base/tests/counting_alloc.rs` raw `alloc_zeroed`/`realloc`/`dealloc` test calls) | mimalloc FFI, process flags, and generic counting `GlobalAlloc` delegation | `mi_option_set`/`prctl`/`signal` and `mi_version`/`mi_option_get` have no preconditions; test-only reservations use valid out-parameters, live exclusive arena ids and live allocation pointers, with uncommitted 16/24 GiB arenas isolated in a short-lived child; `CountingAlloc<A>` delegates every `GlobalAlloc` method unconditionally to `self.0` with the caller's original pointer and layout arguments and records live bytes only after non-null allocation/reallocation (never returning null for soft limits) | doc on each; `tlx-base/tests/counting_alloc.rs` single-thread, cross-thread TLS teardown, and anon-`mmap` tests; `mimalloc_supports_16gib_arenas_and_purge_delay_option` test |
| 25 | `tlx-cli/src/process.rs`: `block_termination_signals`, `spawn_signal_thread` (`pthread_sigmask`, `sigwait`, `signal`, `_exit`) | block SIGINT/SIGTERM, then wait for them on a dedicated thread, report partial stats, clean up and `_exit(128 + sig)` | the signals are blocked before any other thread exists, so every thread inherits the mask and they are delivered only to the `sigwait`; reporting uses ordinary thread synchronization, not async-signal-handler operations; atomic exit ownership makes normal completion wait for a claimed signal; the exiting evaluation thread blocks SIGPIPE; after claiming shutdown the signal thread ignores SIGPIPE process-wide until `_exit`, protecting process-directed pipe signals on Darwin as well as thread-directed signals; fallible output runs on helpers with one-second waits so writer locks and full pipes cannot skip cleanup; `_exit` is called after reporting and cleanup | doc |
| 26 | `tlx-cli/src/out.rs`: `now`; `tlx-cli/src/stats.rs`: `peak_rss`; `tlx-base/src/time.rs`: `process_cpu` | `localtime_r` on a zeroed `tm`; `getrusage`; `clock_gettime` | zeroed `tm`/`rusage`/`timespec` are valid; each call writes only its own live struct; `localtime_r` is thread-safe | doc |
| 27 | `tlx-base/src/stack.rs`: `bounds` | `pthread_self` with `pthread_get_stackaddr_np`/`pthread_get_stacksize_np` (macOS) or `pthread_getattr_np`/`pthread_attr_getstack`/`pthread_attr_destroy` (Linux) | plain queries about the calling thread; the zeroed `pthread_attr_t` is initialized by `pthread_getattr_np`, read only after success, and destroyed afterwards | doc on both platforms |
| 28 | tests: `tlx-cli/tests/signals.rs`, `tlx-cli/tests/checkpoint.rs`; `tlx-runtime/src/fpset/tests.rs`, `tlx-runtime/tests/fpset_probe.rs`; `tlx-base/src/bytes.rs` unit test; `tlx-compile/src/jit/mod.rs` tests | `Command::pre_exec` restoring default signal dispositions, `libc::kill` to the child; calls of exclusive-access `FpSet` operations single-threaded; `MaybeUninit::assume_init` after full initialization; calls of JIT functions | async-signal-safe calls between fork and exec; the child is alive when signalled; no concurrent access in the test; the array is fully initialized first | doc |

### Additional OS, evaluator and store boundaries

| # | Location | What | Invariant relied on | Status |
|---|---|---|---|---|
| 29 | `tlx-base/src/stack/overflow.rs`; `tlx-base/tests/stack_overflow.rs` | alternate-stack mapping, signal registration, siginfo reads, fatal reporting | registration owns the mapping on its creating thread; teardown queries the active `sigaltstack` first, restores `old` only on scoped uninstall while our stack is still active, disables (`SS_DISABLE`) on TLS exit teardown, never re-enables `old` when already `SS_DISABLE`, and retains memory/slot on `SS_ONSTACK`, foreign superseding stack, or `sigaltstack` failure; Release/Acquire publishes permanent atomic records; kernel siginfo is live for the handler; only async-signal-safe syscalls run there | local contracts; registration reuse, scoped/TLS teardown unit tests, and nine isolated child modes (eight fatal plus the `SA_ONSTACK` thread-exit signal regression); the unrelated-fault fixture intentionally violates writable-address requirements in its child and is not Miri-safe |
| 30 | `tlx-eval/src/code.rs`: `try_arc_slice` | `MaybeUninit<Value>` tuple arguments | only the initialized prefix is dropped on evaluation error; successful construction reads each of the initialized `n` slots once; remaining storage is `MaybeUninit` | local contracts; tuple-key evaluation tests |
| 31 | `tlx-eval/src/builtins.rs`: named-register enumeration | raw symbol id to `Sym` | replaced with checked `Sym::try_from_id` + `s:` prefix validation at checkpoint recovery (`read_registers`) and lookup (`named_register_sym`) | removed |
| 32 | `tlx-compile/src/exec/refops.rs`: `RefOpTable::run`, `FromEnc`; `tlx-native/src/callbacks.rs`: `ref_op_cb`, `ref_elems_cb` | argument/encoding slices and mutable output, store element pointers | verified-program table fixes arity, encoding shape and output span; inputs stay readable, aligned and initialized for the call; mutable output does not alias input and is initialized before borrowing; scalar results use raw writes; store elements stay live with the store; native callbacks catch panic before crossing C | local span/alias contracts; refop/mixed tests; checked store boundary below |
| 33 | `tlx-testkit/src/cli.rs`; `tlx-native/src/build.rs` (`terminate`, tests); `tlx-cli/tests/output.rs`, `tlx-cli/tests/signals.rs` | process-group cancellation (`kill(-pgid, SIGKILL)`, liveness probe `kill(pid, 0)`), pipe flags/ownership, waitpid, closed stdout | only fixture-owned children/groups/descriptors are touched: `build.rs` spawns the compiler shell with `process_group(0)`, signals `-pgid` only while its own leader is unreaped (the group ID cannot be reused meanwhile), and probes only PIDs recorded by its own fixture; pre-exec calls are async-signal-safe; two fresh pipe descriptors each acquire exactly one owner | local contracts; process cancellation/reaping and broken-pipe tests; `a_cancelled_build_kills_the_compiler_group_and_removes_its_files` |

The value-store implementation under `tlx-layout/src/store/` now forbids unsafe code;
it needs no unsafe-file row. Its checked API and symbol publication obligations
remain part of the [raw handle boundary](#raw-encoded-handle-boundary) review.

### Not `unsafe`, but audited for the same hazard (address-keyed state)

| Location | What | Why it is sound |
|---|---|---|
| `tlx-eval/src/interp/mod.rs`: `REGISTERS` thread-local; `tlx-eval/src/interp/local.rs`: `LOCAL` thread-local; `tlx-eval/src/memo.rs`: `TABLE` thread-local | per-thread `TLCSet` registers, per-thread constant copies and constant-level operator memo | keyed by `Interp::uid` (monotonic, never reused), not by the interpreter's address, so a later `Interp` allocated at a dropped one's address cannot inherit stale state |
| `tlx-eval/src/interp/local.rs`: `SymTable` | cache keyed by `Arc<str>` address | the keys are strings owned by the program, which the interpreter owns: no other live allocation can share the address |
| `tlx-compile/src/lower/analysis.rs`: `const_cache` | cache keyed by `Arc<ExprKind>` address | the value holds a clone of the `Arc`, so the address is not reused while it is a key |
| `tlx-eval/src/model/mod.rs`: `MEMOS` thread-local | state-definition memo keyed by (interpreter uid, state `Arc<[Value]>`) | the state `Arc` is kept in the entry, so its address cannot be reused while cached |
| `tlx-eval/src/model/liveness.rs`: `STEPS` thread-local | enumerated `<<A>>_v` action-atom steps from one source state | keyed by `(Arc<()>, Arc<()>)` generation tokens cloned from `LiveSpec` (mutations and clones allocate fresh tokens), a `Weak<Interp>` whose live `Arc` allocation prevents `Interp` address reuse without keeping a finished model alive, `level` and full `src` values |
| `tlx-eval/src/model/symmetry/mod.rs`: `BagCache` (in `LEAST_BUF` thread-local) | candidate symmetry permutations for record-keyed function bags | keyed by monotonic `Group::id` and `Arc::ptr_eq` on `Arc<[(Value, Value)]>`; `BagEntry` retains a clone of the bag `Arc`, so the slice address is not reused while cached |
| `tlx-compile/src/exec/mod.rs`: `DEF_MEMOS` thread-local | state-definition memos for encoded current and next states | keyed by `Interp::uid`, `Arc::ptr_eq` on `Arc<Layout>` (cloned into `DefMemo` so the layout address cannot be reused) and the state's exact words |
| `tlx-compile/src/exec/memo.rs`: `MEMO` thread-local | pure `Interp` fallback and mixed-mode host-region memo keyed by IR node address and exact encoded inputs | scoped to `MemoScope::id` (monotonic `SCOPE_IDS`, owned by the model that owns the IR); `Memo::enter` clears `nodes` and `slots` whenever the scope id changes |
| `tlx-compile/src/native_plan.rs`: `site`, `NativePlan::sites`, `RegionCursor` | host-region call-site keys packing `convert` into bit 0 of `&ir::Expr` address | compile-time `const` assertion pins `align_of::<Expr>() >= 2` (so bit 0 is always 0 on every `&Expr`); `sites` is consumed only while the lowered `verify::Program` stays owned and pinned across `build_plan` → `cgen`/`jit`, and `NativePlan::verify_for` rejects any mismatched `ProgramIdentity` before a backend reads `sites` |
| `Binding::Name(ExprId, Env)` (`tlx-sema` arena, `tlx-eval`) | name bindings referencing HIR | no `unsafe`: see section 2 |
| other thread-locals (`tlx-value/src/fmt.rs` `EXPANDING`, `tlx-value/src/intern.rs` `Sym::new` `CACHE` verified against the append-only interner, `tlx-layout/src/store/mod.rs` `SYMBOLS`/`THAWED`/`ROOTS` keyed by `Sym` id or monotonic `Store::uid`, `tlx-layout/src/store/symmetry.rs` `ORBIT_CACHE` keyed by monotonic `Store::uid`, `gc_gen`, monotonic `group_id` and handle, `tlx-layout/src/permute/explicit.rs` `DYN_MEMO` keyed by monotonic plan id, `enc/model/symmetry.rs` `ORBIT_BUF`, `enc/model/symmetry/semi.rs` `SEMI_BUF`, `enc/model/view.rs` `VIEW_BUF`, `enc/model/sym_view.rs` `PERM_BUF`/`DYN_ORBIT_CACHE` keyed by monotonic `group_id` and process-global `Dyn` handle, `enc/model/words.rs` `BATCH_POOL`, `live.rs` `ACTION`/`GENERATE`/`HAS_STATES`) | plain `Cell`/`RefCell` scratch buffers or monotonic-id caches | no reusable raw addresses |

### Checking the inventory

The marked table is the machine-readable file register. Each path is explicit,
relative to the repository root, and must contain a Rust `unsafe` keyword token.
The checker scans **all** `crates/**/*.rs`, including tests, build scripts,
untracked new files and inactive platform/feature branches. It rejects missing,
duplicate and stale entries, wildcard paths and missing review/exclusion reasons.
Run `python3 scripts/unsafe_inventory.py`; `python3 scripts/doccheck.py` includes
that check. The summary counts scanned files, unsafe-containing files, reviewed
entries and excluded entries separately (not unsafe blocks or executed tests).

The lexer skips nested comments, ordinary/raw/byte/C strings, character literals
and raw identifiers. Macro-body tokens count even if a macro is not expanded.
This is source-file coverage, not Rust expansion, type checking, a local-comment
linter or a proof that a safety argument is correct. Generated C, generated
OUT_DIR files and third-party dependencies are outside this Rust-source register.
The native trust-boundary review above covers generated C separately.

`reviewed` identifies a file whose contracts are covered by the indicated audit
area. `excluded` requires an exact file and a concrete reviewed reason; it stays
visible in the counts and becomes stale when its unsafe tokens disappear. There
are currently no exclusions. A new boundary within an already registered file
still requires local contract and audit-row review; file equality cannot detect it.

<!-- unsafe-inventory:start -->
| File | Disposition | Review / exclusion reason |
|---|---|---|
| `crates/tlx-base/src/bytes.rs` | reviewed | Initialized byte arrays or calling-thread stack queries (rows 27-28). |
| `crates/tlx-base/src/heap.rs` | reviewed | Generic `CountingAlloc<A>` `GlobalAlloc` delegation preserving inner allocator contracts (row 24). |
| `crates/tlx-base/src/stack/overflow.rs` | reviewed | Alternate-stack and fatal-signal contracts (row 29). |
| `crates/tlx-base/src/stack.rs` | reviewed | Initialized byte arrays or calling-thread stack queries (rows 27-28). |
| `crates/tlx-base/src/time.rs` | reviewed | Process clock output struct (row 26). |
| `crates/tlx-base/tests/counting_alloc.rs` | reviewed | Direct `alloc_zeroed`/`realloc`/`dealloc` calls on valid non-zero layouts verifying `CountingAlloc` accounting (row 24). |
| `crates/tlx-base/tests/stack_overflow.rs` | reviewed | Alternate-stack and fatal-signal contracts (row 29). |
| `crates/tlx-cli/src/out.rs` | reviewed | Allocator, OS structs or isolated child signal operations (rows 23-28). |
| `crates/tlx-cli/src/process.rs` | reviewed | Allocator, OS structs or isolated child signal operations (rows 23-28). |
| `crates/tlx-cli/src/stats.rs` | reviewed | Allocator, OS structs or isolated child signal operations (rows 23-28). |
| `crates/tlx-cli/tests/checkpoint.rs` | reviewed | Allocator, OS structs or isolated child signal operations (rows 23-28). |
| `crates/tlx-cli/tests/output.rs` | reviewed | Pipe descriptor output span and unique ownership (row 33). |
| `crates/tlx-cli/tests/signals.rs` | reviewed | Allocator, OS structs or isolated child signal operations (rows 23-28); owned CLOEXEC pipe descriptors and temporary nonblocking flags in the idle-reader fixture (row 33). |
| `crates/tlx-native/src/build.rs` | reviewed | Fixture-owned child wait/reaping, and the process-group signal of a cancelled build that `start` spawned with `process_group(0)` (row 33). |
| `crates/tlx-native/src/callbacks.rs` | reviewed | Native host callbacks, `ProbeCtx` direct-slab `arm_slab`/`commit_slab` (`Vec::set_len`, `MaybeUninit::assume_init`), and panic boundary (rows 18-19, 32). |
| `crates/tlx-native/src/mixed.rs` | reviewed | Native ABI, callback spans, lifetime and panic boundary (rows 17-20). |
| `crates/tlx-native/src/native.rs` | reviewed | Native ABI, callback spans, lifetime and panic boundary (rows 17-20). |
| `crates/tlx-native/src/probe.rs` | reviewed | Explicit `unsafe fn RawProbe::{from_raw_parts, with_fp_fn, with_orbit}` trust boundary tying C-ABI `ProbeCtx` table, `OrbitCtx`, and `fp_fn`/`fp_ctx` lifetimes to borrowed views (row 18). |
| `crates/tlx-native/tests/bench_native.rs` | reviewed | Native ABI, callback spans, lifetime and panic boundary (rows 17-20). |
| `crates/tlx-native/tests/mixed.rs` | reviewed | Native ABI, callback spans, lifetime and panic boundary (rows 17-20). |
| `crates/tlx-native/tests/native.rs` | reviewed | Native ABI, callback spans, lifetime and panic boundary (rows 17-20). |
| `crates/tlx-compile/src/enc/mixed.rs` | reviewed | Trusted encoded state, native/JIT entry points and reviewed fixtures (rows 17-22). |
| `crates/tlx-compile/src/enc/model/checks.rs` | reviewed | Paranoid decoding of encoder-produced states, preserving published Dyn handle and matching layout contracts. |
| `crates/tlx-compile/src/enc/model/codec.rs` | reviewed | Trusted encoded state decoding, widening transcode and validated queue codec boundaries (encoded-state contract below). |
| `crates/tlx-compile/src/enc/model/exec.rs` | reviewed | Trusted encoded state, native/JIT entry points and reviewed fixtures (rows 17-22). |
| `crates/tlx-compile/src/enc/model/fp_paranoid.rs` | reviewed | Paranoid decoding and permutation of encoder-produced states for VIEW, SYMMETRY and SymView checks (rows 17-22). |
| `crates/tlx-compile/src/enc/model/sym_view.rs` | reviewed | Trusted decoding, Dyn lookup and permutation of encoded states for SymView and orbit-comparability checks (rows 17-22). |
| `crates/tlx-compile/src/enc/model/symmetry.rs` | reviewed | Trusted encoded state, native/JIT entry points and reviewed fixtures (rows 17-22). |
| `crates/tlx-compile/src/enc/model/symmetry/branch.rs` | reviewed | Trusted encoded state, native/JIT entry points and reviewed fixtures (rows 17-22). |
| `crates/tlx-compile/src/enc/model/symmetry/branch_words.rs` | reviewed | Trusted encoded state, native/JIT entry points and reviewed fixtures (rows 17-22). |
| `crates/tlx-compile/src/enc/model/symmetry/order.rs` | reviewed | Trusted encoded state, native/JIT entry points and reviewed fixtures (rows 17-22). |
| `crates/tlx-compile/src/enc/model/symmetry/semi.rs` | reviewed | Trusted encoded state, native/JIT entry points and reviewed fixtures (rows 17-22). |
| `crates/tlx-compile/src/enc/model/symmetry/tests.rs` | reviewed | Trusted encoded state, native/JIT entry points and reviewed fixtures (rows 17-22). |
| `crates/tlx-compile/src/enc/model/tier.rs` | reviewed | Trusted encoded state, native/JIT entry points and reviewed fixtures (rows 17-22). |
| `crates/tlx-compile/src/enc/model/view.rs` | reviewed | Trusted encoded state, native/JIT entry points and reviewed fixtures (rows 17-22). |
| `crates/tlx-compile/src/enc/model.rs` | reviewed | Trusted encoded state, native/JIT entry points and reviewed fixtures (rows 17-22). |
| `crates/tlx-compile/src/enc/native.rs` | reviewed | Trusted encoded state, native/JIT entry points and reviewed fixtures (rows 17-22). |
| `crates/tlx-compile/src/encoded_order.rs` | reviewed | MaybeUninit insertion sorting reads only its initialized prefix; equal-layout initialized wrappers preserve exclusivity (generated-code audit). |
| `crates/tlx-compile/src/exec/fast/expr/interp.rs` | reviewed | Trusted encoded state, native/JIT entry points and reviewed fixtures (rows 17-22). |
| `crates/tlx-compile/src/exec/fast/expr/interp_tests.rs` | reviewed | Trusted encoded state, native/JIT entry points and reviewed fixtures (rows 17-22). |
| `crates/tlx-compile/src/exec/fast/expr/mod.rs` | reviewed | Trusted encoded state, native/JIT entry points and reviewed fixtures (rows 17-22). |
| `crates/tlx-compile/src/exec/fast/mod.rs` | reviewed | Trusted encoded state, native/JIT entry points and reviewed fixtures (rows 17-22). |
| `crates/tlx-compile/src/exec/fast/stmt.rs` | reviewed | Trusted encoded state, native/JIT entry points and reviewed fixtures (rows 17-22). |
| `crates/tlx-compile/src/exec/refops.rs` | reviewed | Verified refop argument/result spans and alias rules (row 32). |
| `crates/tlx-compile/src/jit/mod.rs` | reviewed | Trusted encoded state, native/JIT entry points and reviewed fixtures (rows 17-22). |
| `crates/tlx-compile/src/jit/rt.rs` | reviewed | JIT pointer spans, fresh-output initialization, alias rules and iterator initialization (row 21). |
| `crates/tlx-compile/tests/exec_errors.rs` | reviewed | Trusted encoded state, native/JIT entry points and reviewed fixtures (rows 17-22). |
| `crates/tlx-compile/tests/exec_memo.rs` | reviewed | Trusted encoded state, native/JIT entry points and reviewed fixtures (rows 17-22). |
| `crates/tlx-compile/tests/exec_region.rs` | reviewed | Trusted encoded state, native/JIT entry points and reviewed fixtures (rows 17-22). |
| `crates/tlx-compile/tests/fused_and_lut.rs` | reviewed | Trusted encoded state, native/JIT entry points and reviewed fixtures (rows 17-22). |
| `crates/tlx-compile/tests/interp_capture.rs` | reviewed | Trusted encoded state, native/JIT entry points and reviewed fixtures (rows 17-22). |
| `crates/tlx-compile/tests/jit_mixed.rs` | reviewed | Trusted encoded state, native/JIT entry points and reviewed fixtures (rows 17-22). |
| `crates/tlx-compile/tests/mixed_cgen.rs` | reviewed | Trusted encoded state, native/JIT entry points and reviewed fixtures (rows 17-22). |
| `crates/tlx-compile/tests/mixed_regions.rs` | reviewed | Trusted encoded state, native/JIT entry points and reviewed fixtures (rows 17-22). |
| `crates/tlx-compile/tests/packed_top_level.rs` | reviewed | Trusted encoded state, native/JIT entry points and reviewed fixtures (rows 17-22). |
| `crates/tlx-compile/tests/regions.rs` | reviewed | Trusted encoded state, native/JIT entry points and reviewed fixtures (rows 17-22). |
| `crates/tlx-eval/src/code.rs` | reviewed | Initialized tuple prefix (row 30). |
| `crates/tlx-front/src/parse.rs` | reviewed | One compatible allocator installed before parsing (row 23). |
| `crates/tlx-layout/src/dynval.rs` | reviewed | Trusted active-handle provenance and checked alternatives (row 2). |
| `crates/tlx-layout/src/layout.rs` | reviewed | Trusted active-handle provenance and checked alternatives (row 2). |
| `crates/tlx-layout/src/layout_tree/mod.rs` | reviewed | Trusted active-handle provenance and checked alternatives (row 2). |
| `crates/tlx-layout/src/layout_tree/transcode.rs` | reviewed | Trusted active-handle provenance and checked alternatives (row 2). |
| `crates/tlx-layout/src/permute/explicit.rs` | reviewed | Trusted active-handle provenance and checked alternatives (row 2). |
| `crates/tlx-layout/src/permute/factor/mod.rs` | reviewed | Trusted active-handle provenance and checked alternatives (row 2). |
| `crates/tlx-layout/src/permute/tests.rs` | reviewed | Trusted active-handle provenance and checked alternatives (row 2). |
| `crates/tlx-layout/tests/layout_tree.rs` | reviewed | Trusted `LayoutTranscoder::transcode_unchecked` round-trip over freshly encoded state words (row 2). |
| `crates/tlx-live/tests/direct_memory.rs` | reviewed | Test-only `GlobalAlloc` wrapper around `std::alloc::System` recording the live-heap high-water mark in atomics synchronously; every method delegates with the caller's pointer and layout and the accounting allocates nothing (isolated liveness memory fixture). |
| `crates/tlx-runtime/src/explore/checkpoint/recover.rs` | reviewed | Exclusive fpset access, scoped callbacks, mapped I/O and codecs (rows 3-16). |
| `crates/tlx-runtime/src/explore/checkpoint/write.rs` | reviewed | Exclusive fpset access, scoped callbacks, mapped I/O and codecs (rows 3-16). |
| `crates/tlx-runtime/src/explore/mod.rs` | reviewed | Exclusive fpset access, scoped callbacks, mapped I/O and codecs (rows 3-16). |
| `crates/tlx-runtime/src/explore/relief.rs` | reviewed | Exclusive fpset access via `FpSet::install_merge`, `grow_to` and `rotate` under the parked-worker safepoint contract (rows 3-16). |
| `crates/tlx-runtime/src/explore/order/positions.rs` | reviewed | Zeroed `Box<[u32]>`/`Box<[u64]>` to `Box<[AtomicU32]>`/`Box<[AtomicU64]>` with compile-time layout assertions (row 15). |
| `crates/tlx-runtime/src/explore/order/store.rs` | reviewed | Trusted decoding of encoder-produced candidate records with checksum verification on spill (row 15). |
| `crates/tlx-runtime/src/explore/pipe.rs` | reviewed | Fixed-capacity `MaybeUninit` circular buffer (`PipeRing`) updating `head`/`len` before `assume_init_read`/`assume_init_drop` (row 8). |
| `crates/tlx-runtime/src/explore/safepoint.rs` | reviewed | Exclusive fpset access, scoped callbacks, mapped I/O and codecs (rows 3-16). |
| `crates/tlx-runtime/src/fpset/disk.rs` | reviewed | Exclusive fpset access, scoped callbacks, mapped I/O and codecs (rows 3-16). |
| `crates/tlx-runtime/src/fpset/mod.rs` | reviewed | Exclusive fpset access, scoped callbacks, mapped I/O and codecs (rows 3-16). |
| `crates/tlx-runtime/src/fpset/overflow.rs` | reviewed | Exclusive fpset access, scoped callbacks, mapped I/O and codecs (rows 3-16). |
| `crates/tlx-runtime/src/fpset/prefetch.rs` | reviewed | Non-faulting architectural L1 cache-line prefetch hints (`_mm_prefetch` / `prfm pldl1keep`) on in-bounds table pointers and single-threaded exclusive `grow_to` test (row 4). |
| `crates/tlx-runtime/src/fpset/raw_probe.rs` | reviewed | Lifetime-bounded read-only `FpProbeView<'a>` atomic loads (`Raw64` relaxed, `Compact48` acquire `hi` + relaxed `lo`) over active unspilled `Table` (row 4). |
| `crates/tlx-runtime/src/fpset/table.rs` | reviewed | Exclusive fpset access, scoped callbacks, mapped I/O and codecs (rows 3-16). |
| `crates/tlx-runtime/src/fpset/tests.rs` | reviewed | Exclusive fpset access, scoped callbacks, mapped I/O and codecs (rows 3-16). |
| `crates/tlx-runtime/src/io/durable.rs` | reviewed | Exclusive fpset access, scoped callbacks, mapped I/O and codecs (rows 3-16). |
| `crates/tlx-runtime/src/io/mapped.rs` | reviewed | Read-only `Plain` slice view over uniquely owned `mmap`-backed spill file (row 12). |
| `crates/tlx-runtime/src/io/mod.rs` | reviewed | Exclusive fpset access, scoped callbacks, mapped I/O and codecs (rows 3-16). |
| `crates/tlx-runtime/src/io/spillvec.rs` | reviewed | Exclusive fpset access, scoped callbacks, mapped I/O and codecs (rows 3-16). |
| `crates/tlx-runtime/src/io/store.rs` | reviewed | Exclusive fpset access, scoped callbacks, mapped I/O and codecs (rows 3-16). |
| `crates/tlx-runtime/src/live.rs` | reviewed | Exclusive fpset access, scoped callbacks, mapped I/O and codecs (rows 3-16). |
| `crates/tlx-runtime/src/mem.rs` | reviewed | Exclusive fpset access, scoped callbacks, mapped I/O and codecs (rows 3-16). |
| `crates/tlx-runtime/src/queue/codec.rs` | reviewed | Exclusive fpset access, scoped callbacks, mapped I/O and codecs (rows 3-16). |
| `crates/tlx-runtime/src/queue/mod.rs` | reviewed | Exclusive fpset access, scoped callbacks, mapped I/O and codecs (rows 3-16). |
| `crates/tlx-runtime/src/queue/reader.rs` | reviewed | Trusted decoding of encoder-produced queue records, checked against the checksums retained for spilled segments (encoded-state contract below; rows 3-16). |
| `crates/tlx-runtime/tests/fpset_probe.rs` | reviewed | Single-threaded exclusive `FpSet::rotate` call in spill-transition test after joining reader thread and dropping `FpProbeView` (row 28). |
| `crates/tlx-runtime/tests/liveness.rs` | reviewed | Test-only `GlobalAlloc` wrapper delegating directly to `std::alloc::System` to verify buffer deallocation and allocation byte bounds in liveness tests. |
| `crates/tlx-testkit/src/cli.rs` | reviewed | Owned process groups and descriptor flags (row 33). |
| `crates/tlx-testkit/src/diff.rs` | reviewed | Verified generated-code loader and trusted state fixture (rows 17-22). |
| `crates/tlx-value/src/intern.rs` | reviewed | Append-only symbol publication (row 1). |
<!-- unsafe-inventory:end -->

## 2. Notes on the larger designs

### Name bindings and the HIR arena (no `unsafe`)

An earlier design held `Binding::Name` as a raw pointer to a HIR expression; that type, its
`unsafe impl Send/Sync`, its constructor and dereference are gone. After name resolution, INSTANCE
substitution and level checking, `tlx-sema` gives each HIR expression an `ExprId` (`NonZeroU32`) in
the `Program`'s private arena (every `Apply`/`Builtin` and its arguments, LET definitions,
function bounds and bodies, ASSUME). Reading a `Name` binding requires `&Program` and uses checked
Rust indexing, so the result's lifetime is bounded by the `Program` and the binding. Creating or
copying a `Name` does not touch a shared reference count (avoiding cache-line contention between
workers); lazy values keep the program alive through their `Arc<Interp>`. `Expr::new` has no index:
expressions whose kind or span was rewritten after the copy, or that come from another `Program`,
fall back to an owning `Thunk` (`memo: None`, re-evaluating by name). `Program::expr_id` checks the
index range, `Arc` identity and span; the three creation paths (action parameters, plain deferred
errors, memoized-call deferred errors) all go through `bind_by_name`. Regression tests cover:
arguments adding no shared reference count, synthetic/rewritten/cross-program fallback, deferred
errors not being cached, using captured arguments after the synthesized `Apply` and the caller's
`Interp` are dropped, and complete indexing of nested HIR. The temporary de-duplication table used
while building the arena holds the old `Arc`s, so an address key cannot be confused by allocator
reuse; it plays no part in evaluation.

### Fingerprint set

Lock-free open addressing with linear probing over `AtomicU64` (`< 2^20` slots) and quotiented
64-byte cache-line `Line<AtomicU16, 10>` / `Line<AtomicU8, 12>` slots (`>= 2^20` / `>= 2^28` slots,
with a lock-free segmented `Overflow` store for displacements exceeding inline tag bits). The home
slot is `fp * n >> 64` (no wrap-around; `OVERFLOW` slots follow the `n` home slots), so slot and
line indexing is unchecked on the hot path (row 4). Inserts are refused at 90% load, so probe loops
terminate. During parallel growth, completed page-aligned chunks of the old `mmap` are reclaimed via
`madvise` once read (row 3). Replacing the table (growth, rotation to the disk tier, checkpoint) is
the exclusive-access contract of row 5; the explorer meets it by parking every worker at a safepoint
(rows 7 and 8). The load limits, quotienting and probing are described in `tlx-runtime/src/fpset/mod.rs`
and `tlx-runtime/src/fpset/table.rs`.

### Statistics source

`TLCGet("stats")` reads a `&dyn Source` from a thread-local whose lifetime is erased with
`transmute`. The scoped API `with_source(src, f)` installs the pointer only for the dynamic extent
of `f` and restores the previous one on return or unwind; safe code cannot leak or reorder it.

### Generated C libraries

The generated code is called with state pointers of `words` words; the length check is an
`assert!` in all builds. A panic in the host's emit closure cannot unwind through the C frames: the
callback catches it, returns `STOP`, and the caller resumes the panic after C returns. The
`unsafe impl Send/Sync for NativeLib` were redundant (all fields are already `Send + Sync`) and
were removed; the thread-safety contract is documented on the module.

### String interner

An append-only id-to-text table in power-of-two segments, read without locks. Writes happen under
the map's write lock, once per id, in id order, before the id is published. A reader holding a
`Sym` therefore always sees an initialized entry (happens-before through the map lock, or through
whatever synchronization carried the `Sym`, or its id inside a state word, to the reader's thread).
`dynval::lookup_unchecked` and the interpreter's named-register lookup call
`Sym::from_id`. The latter obtains ids from mutex-protected registers. Safe raw
symbol construction uses `Sym::try_from_id`; merely checking NEXT is insufficient
because an id is reserved before its entry is written.

### Raw encoded handle boundary

Safe `dynval::try_lookup` returns `None` for an invalid raw handle, including an
unpublished symbol id, unknown tag or noncanonical Boolean payload. `lookup`
panics on the same inputs. Safe shape/tree/state decoding validates active Dyn
slots first; sequence/set padding and absent map slots are not handles. The
Shape-based decoder and the precomputed tree decoder remain independent value
decoders. Safe permutation and transcode paths use checked lookup whenever they
materialize a Dyn value. Merely copying an invalid raw word does not create a
symbol, and subsequent safe decoding rejects it.

The value store applies the same checked boundary to `thaw`, `thaw_slot`,
`digest`, selection and comparisons. `try_thaw` returns `None`, infallible value
readers panic, and fallible operations reject invalid words. Only `thaw_slot`
accepts zero as the unassigned-slot sentinel. Node lookup checks the store id,
index and publication; store ids are never reused and exhaustion panics before
their 16-bit encoding wraps. Every node constructor validates child handles
before publication, so recursive readers cannot encounter a hidden forged child.
Store symbol conversion contains no `unsafe`: a thread-local cache retains only
`Sym` values obtained through `try_from_id`, keyed by the full, width-checked id.
The entire store module forbids unsafe code, including its child modules.
Its fast path therefore uses a validated type instead of an unchecked raw-symbol
contract. `raw_handles` covers malformed words only through checked APIs,
including publication races, foreign stores and valid scalar/composite round trips.

Trusted variants are explicitly unsafe and retain the original symbol decoding
path: no additional per-word checks or symbol-table locks. Their callers must
prove that active handles were produced by the encoder/generated code or a
restored table and reached the reader through synchronization. The closure
executor's public raw-state/region functions are unsafe for the same reason.
`EState.words` is inaccessible outside the crate; immutable inspection is safe,
while constructing from raw words requires `unsafe EState::from_words`.

`StateCodec::decode`/`decode_into` on `EncModel` (in
`tlx-compile/src/enc/model/codec.rs`) validate external handles.
The runtime uses unsafe `decode_trusted`/`decode_into_trusted` for in-memory
queue/candidate records produced by that codec's encoder. Spilled segments are
checked against the checksums retained with the original in-memory `BlockRef`
before trusted decoding (`corrupt_segment_fails_its_claim` tests refusal).
Checkpoint queue/archive words undergo the codec's `validate` at recovery before
entering a trusted queue/archive, after the symbol and Dyn tables are restored.
Resume archive decoding retains the safe codec path. A checksum stored alongside
external checkpoint content is not a substitute for handle validation.

**Residual model provenance assumption.** An `EState` must be used only with the
`EncModel` whose layout produced it. Mixing states across models is a logic error
that safe Rust types do not fully exclude: a valid scalar word in one layout can
be interpreted as an invalid Dyn handle in another. Debug builds attach a model
id and check safe model/codec entry points. Release builds omit both that field
and those checks, by design, to retain state size and hot-path instruction cost.
The checked raw boundary therefore closes arbitrary input for the intended
model, but does not establish a fully sound public cross-model state abstraction.
A future generative brand/lifetime shared by model and state could encode model
identity without release fields or comparisons; it would require restructuring
the runtime's generic state ownership and public model construction APIs.

## Miri

Miri (nightly, with the `miri` and `rust-src` components) runs over the pure-Rust crates that
contain `unsafe`; [`.github/workflows/sanitizers.yml`](../.github/workflows/sanitizers.yml) runs
every command below nightly, on pushes to `main`, on manual dispatch, and on pull requests that
can change Rust `unsafe` code, and fails a filtered invocation that executes no tests (so a
renamed test cannot pass silently as `running 0 tests`). The five invocations run as separate
parallel jobs (a 45-minute timeout each), so the workflow's wall time is the slowest invocation
instead of their sum. Commands (default isolation, no `MIRIFLAGS`):

```sh
cargo +nightly miri test -p tlx-value -- --skip fresh_process_reproduces_fingerprints_only_after_restoring_the_order
cargo +nightly miri test -p tlx-live
cargo +nightly miri test -p tlx-layout --test raw_handles
cargo +nightly miri test -p tlx-compile --lib encoded_order:: -- --skip c_declarations_match_schema
cargo +nightly miri test -p tlx-runtime --lib -- --skip <the tests listed below>
```

`raw_handles` exercises the unchecked layout entry points (inventory row 2) and `encoded_order::`
the encoded-word ordering of `tlx-compile`.

The runs that established the skip list covered `tlx-value`, `tlx-live` and `tlx-runtime` and
reported no undefined behavior; the only diagnostic was a benign "integer-to-pointer cast" warning
inside the `parking_lot_core` dependency, not tlx code. Miri runs roughly 1000 times slower
than native and cannot emulate `mmap`, `flock`, `proc_pid_rusage`, a panic crossing a pthread, or
platform pthread stack queries and alternate signal stacks, so the `tlx-runtime` run skips (`--skip`)
the tests below (the stack-guard module `stack.rs` and its `deep_recursion_reports_low_stack` test
moved from `tlx-runtime` to `tlx-base/src/stack.rs`, where native `cargo test -p tlx-base --lib`
runs them and Miri requires `--skip deep_recursion_reports_low_stack --skip borrowed_work_and_panics_cross_the_stack_thread`);
a skip is a limit of Miri, not a verdict about the code. Under Miri, `crates/tlx-base/src/stack.rs`
reports unknown stack bounds and `stack/overflow.rs` skips installing the fatal fallback
(`cfg(miri)`), so the pool-based runtime tests still run; the signal handler itself remains covered
by the native tests only.

- tests using files, disk or FFI: `mem::tests` (this substring also filters `cache_mem::tests`,
  which has no `unsafe`), the `io::tests`, `io::durable`, `io::spillvec` and `explore::checkpoint`
  modules (file-backed stores, directory commits, checkpoint sorting), `explore::sweepline::tests`
  (disk-backed stratum spills and multi-thousand-state sweeps over mapped fingerprint tables; the
  module has no `unsafe`, so Miri adds no coverage there), `a_corrupt_page_of_a_run_is_detected`,
  `pressure_drains_idle_queue_segments`, `first_rotation_at_slot_limit_drains_idle_queue_segments`,
  `relieve_requests_drop_old_while_frontier_spills`, `encoded_candidates_roundtrip`,
  `pending_and_failed_writes_track_in_flight_and_preserve_data`, `drained_non_aligned_queue_levels_reclaim_quota`,
  `overlapping_levels_reuse_quota_across_rotations`, `rotating_to_disk_matches_a_hash_set`,
  `sections_rebuild_the_set`, `rotating_without_the_old_table`, `a_large_table_written_in_ranges`,
  `a_failed_rotation_leaves_the_set_full`, `concurrent_inserts_while_rotating`,
  `concurrent_inserts_while_growing`, `compact_tiers_round_trip_boundaries_collisions_and_overflow`,
  `concurrent_overflow_displacements_across_segments`, `spilled_records_give_the_same_graph`,
  `spilled_levels_read_back_in_order`, `concurrent_claims_of_spilled_segments`,
  `failed_writes_keep_segments`, `corrupt_segment_fails_its_claim`;
- a test that queries host memory (`size::tests::memory_fraction`, Miri's
  `sysconf(_SC_PHYS_PAGES)` is unimplemented; the native suite keeps it);
- a test that spawns a child process and writes a file in `tlx-value`:
  `fresh_process_reproduces_fingerprints_only_after_restoring_the_order` (`--skip`, the child reader
  itself is `#[ignore]`d);
- `tlx-value`'s `malformed_input_is_rejected` (`--skip`): it spawns a thread with a 64 MiB native
  stack and decodes deliberately deep nesting at `MAX_DEPTH`, which Miri does not model; it is the
  longest Miri test, and the hosted Miri job was terminated while running it. The test keeps its
  ordinary `cargo test` coverage;
- `explore::safepoint::tests` (`--skip`): the current Miri rejects
  `parking_lot_core` 0.9.12's `syscall(SYS_futex, ...)` call as a c-variadic
  argument-type mismatch (it passes `&AtomicI32` where the kernel ABI is
  `*mut u32`; 0.10 passes the cast, but parking_lot 0.13 requires Rust 1.95).
  Every safepoint test parks a worker on that condvar, so the module's park
  protocol stays covered by the native tests and by hand audit; the rest of
  the runtime suite still runs under Miri;
- tests too slow in memory (large fills, quadratic under Miri): `write_install_read_in_order`,
  `concurrent_claims`, `xor_blocks_compress`, `claims_take_parts_of_blocks` (16 configurations of
  40,000 queued `Vec<u64>` states; `install_keeps_unclaimed`, `auto_switches_kinds_in_order` and the
  `queue::block`/`queue::codec` tests still exercise the queue under Miri), the `explore::frontier`
  tests (batch staging over tens of MiB of states; the module has no `unsafe`, so Miri adds nothing
  there) and `cleared_candidates_keep_capacity_charged_until_pressure_reclaims_it` (5000 pushes
  with per-state allocations).

Heavy loops are reduced under `cfg!(miri)` (same code paths, smaller scale) in `tlx-value`
(`intern`, `arith_fp_fmt`, `order`, `ser`, and the `set_bound` union family), `tlx-live`
(`normal`, `random`, `scale`, and `tlc`, whose 100,000-entry disjunction runs at 100 under Miri), `tlx-runtime` (`explore::levels` spin rounds,
`explore::safepoint` task iterations, and `explore::por`'s shard count, initial capacity and
fill counts), `explore::edges`, `fpset::bloom` and the `fpset` table tests.
The workflow also passes `--test-threads=1`: Miri emulates one CPU, so serializing the tests costs
no wall time and bounds the peak memory of the guest threads (the deep-tableau regression held
several GiB with the default thread count). Each Miri job has a 45-minute timeout, with the five
parallel jobs expected to finish in roughly six to twenty-five minutes (the slowest, `tlx-live`,
is load-sensitive). `tlx-layout`'s store also keeps a tiny
radix grid under Miri (`DIR_BITS`/`ROOT_BITS` = 4, so `MAX_NODES` = 65,536 and `Store::new`
initializes 16 inline `OnceLock`s instead of 4,096): handle packing uses `INDEX_SHIFT`, so the same
paths run without the interpreter spending minutes initializing the production-sized table. Where reducing the scale would defeat the test, it is
`#[cfg_attr(miri, ignore)]` with a comment: `random::agrees_with_brute_force` (exponential brute
force), `tlx-base::frame::frame_round_trip_and_checks` and
`tlx-base::frame::frame_refuses_other_build` (`frame::build_id` hashes the executable; the tests
moved with the framing code out of `tlx-value`'s `ser` into `tlx-base`, alongside
`tlx-base/src/stack.rs`, which the three-crate run above does not cover),
`fpset::tests::watermarks` (filling to the 90% watermark takes thousands of probe-heavy inserts),
`tlx-live::search::automaton::sparse_keys_spread_past_two_to_the_26_buckets` (a pure `FxHasher`
spread over 2^20 entries; shrinking the sample would defeat testing bucket bits 26-27, while
`node_map_keys_by_state_and_slot` still covers `sparse_key` and `NodeMap::Sparse` under Miri).
`grow_serially_up_to_the_limit` and `grow_with_helper_threads` still exercise the rehash-and-swap
path and the helper threads, growing explicitly at low load.

Not covered by Miri (it cannot run them; audited by hand above): `io/` (`mmap`, files, `flock`),
`mem.rs`, `explore/checkpoint/` (files), `tlx-base/src/stack.rs` and `tlx-base/src/stack/overflow.rs`
(pthread stack-bounds queries, evaluation-stack threads and alternate-stack signal handling), and the
queue's disk and spill paths. `tlx-value` and `tlx-live` are covered in full. Miri did exercise the string
interner's append-only table (single-threaded and concurrent), the fingerprint table's
insert/probe/grow paths including concurrent inserts, the explore level barriers' spin/park protocol, and the
`transmute` plus raw-pointer deref in `live.rs`; the `parking_lot`-based park
protocol in `explore/safepoint.rs` is native-only until parking_lot moves to
`parking_lot_core` 0.10 (see the skip above).

## Tools

- **Miri**: automated by [`.github/workflows/sanitizers.yml`](../.github/workflows/sanitizers.yml);
  see above.
- **Rust-side ASan** (`-Zsanitizer=address`): not run; Miri covers the pure-Rust crates and the
  generated C is covered by the build below.
- **ASan + UBSan on generated C**: `TLX_CC_SANITIZE=1` with `-compile`, the native code built
  synchronously (`TLX_NATIVE_SYNC=1`) and the runtime preloaded into the host; the commands and
  the required `ASAN_OPTIONS`/`UBSAN_OPTIONS` are in [testing.md](testing.md) section 11.
  `.github/workflows/sanitizers.yml` runs the `tests/specs` suite this way, single-worker with
  `TLX_PARANOID=1` and with eight workers, after a negative self-test proves both sanitizers halt
  on an injected defect. The historical manual runs also covered corpus models with records as
  unlike each other as Bakery, Paxos, MultiPaxos, Disruptor and the sliding puzzles: no
  sanitizer report, and state counts equal to `corpus/out/tlx-compile.json` (except runs that stop
  at a violation, which depend on worker timing, and MCDieHardest, whose ASSUME requires one
  worker).
