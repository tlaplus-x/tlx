//! End-to-end: hand-written C model -> build (cached) -> dlopen -> explore.

mod common;

use common::{NativeModel, COUNTERS};
use tlx_native::build::{build, BuildOptions};
use tlx_native::native::NativeLib;
use tlx_runtime::{explore, Options, Outcome};

fn model(bad: bool) -> NativeModel {
    let dir = std::env::temp_dir().join(format!("tlx-native-test-{}", std::process::id()));
    let opts = BuildOptions { cache_dir: dir, ..Default::default() };
    let src = COUNTERS.replace("BAD", if bad { "1" } else { "0" });
    let lib = build(&src, &opts).expect("build");
    // SAFETY: COUNTERS has static metadata, two-word buffers and ABI entry points;
    // no host regions/refops or mutable globals. The test compiler/cache are trusted.
    NativeModel { lib: unsafe { NativeLib::load(&lib) }.expect("load") }
}

#[test]
fn native_counters() {
    for workers in [1, 4] {
        let m = model(false);
        let r = explore(&m, &Options { workers, check_deadlock: false, ..Default::default() });
        assert_eq!(r.outcome, Outcome::Ok);
        assert_eq!(r.stats.distinct, 31 * 31);
        assert_eq!(r.stats.generated, 1 + 2 * 30 * 31);
    }
    let m = model(true);
    let r = explore(&m, &Options { check_deadlock: false, ..Default::default() });
    assert_eq!(r.outcome, Outcome::InvariantViolated("NotBad".into()));
    assert_eq!(r.trace.len(), 8);
    assert_eq!(&*r.trace.last().unwrap().state, &[3, 4]);
}

/// A state of the wrong length is refused before generated code could read
/// past its end (also in release builds).
#[test]
#[should_panic(expected = "native library of 2-word states")]
fn short_state_is_refused() {
    let m = model(false);
    m.lib.invariant_raw(&[1], 0);
}

/// A panic in the host's emit callback does not unwind through the C frames
/// (which would abort the process): it is caught, the generated function
/// is stopped, and the panic resumes in the caller.
#[test]
fn panic_in_emit_propagates() {
    use tlx_runtime::Model;
    let m = model(false);
    let r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
        let _ = m.successors(&vec![0u64, 0].into_boxed_slice(), &mut |_, _| panic!("emit failed"));
    }));
    let msg = r.expect_err("the panic must propagate");
    assert_eq!(msg.downcast_ref::<&str>(), Some(&"emit failed"));
    // The library is still usable afterwards.
    let mut n = 0;
    m.successors(&vec![0u64, 0].into_boxed_slice(), &mut |_, _| {
        n += 1;
        true
    })
    .unwrap();
    assert_eq!(n, 2);
}

/// Mismatched tables are refused using well-formed, inert metadata only.
#[test]
fn refop_table_mismatch_is_refused() {
    use std::sync::Arc;
    use tlx_native::mixed::{RefOps, RefOpsScope};

    struct Table(u32, u64);
    impl RefOps for Table {
        fn len(&self) -> u32 {
            self.0
        }
        fn hash(&self) -> u64 {
            self.1
        }
        fn with_scope(&self, _: &mut dyn FnMut(&dyn RefOpsScope)) {
            panic!("the loader must not invoke refops")
        }
    }
    let src = COUNTERS.replace("BAD", "0");
    let path = build(&src, &BuildOptions::default()).expect("build");
    for table in [Table(1, 0), Table(0, 1)] {
        // SAFETY: reviewed COUNTERS has valid immutable ABI metadata and no
        // refops. The mismatched host tables are rejected before model calls.
        // The test compiler/cache are trusted.
        let err = unsafe { NativeLib::load_with(&path, None, Some(Arc::new(table))) }.err().expect("refop count/hash mismatch");
        assert!(err.contains("value store operation table mismatch"), "{err}");
    }
    // A library declaring refops cannot be loaded without its table, either.
    let src = src.replace("1, errs};", "1, errs, 0, 0, 1, 7};");
    let path = build(&src, &BuildOptions::default()).expect("build");
    // SAFETY: only the reviewed fixture's refop metadata differs; missing
    // refops are rejected before entry points are called. Compiler/cache trusted.
    let err = unsafe { NativeLib::load(&path) }.err().expect("missing refop table");
    assert!(err.contains("value store operation table mismatch"), "{err}");
}

#[test]
fn loaded_library_keeps_code_and_metadata_alive() {
    let dir = std::env::temp_dir().join(format!("tlx-native-keepalive-{}", std::process::id()));
    let opts = BuildOptions { cache_dir: dir.clone(), ..Default::default() };
    let src = COUNTERS.replace("BAD", "0");
    let path = build(&src, &opts).expect("build");
    // SAFETY: reviewed COUNTERS implements the ABI with static metadata and
    // two-word state buffers, without regions/refops; compiler/cache trusted.
    let lib = unsafe { NativeLib::load(&path) }.expect("load");
    std::fs::remove_dir_all(&dir).expect("remove backing files while loaded");
    drop((path, src, opts));
    // Move the sole owner to another thread after all build inputs are gone.
    std::thread::spawn(move || {
        assert_eq!(lib.action_names(), &["IncX", "IncY"]);
        assert_eq!(lib.invariant_names(), &["NotBad"]);
        let mut states = Vec::new();
        let init_res = lib.init_flat(&mut states);
        assert_eq!(init_res, tlx_native::native::FlatResult { rc: tlx_native::native::OK, states: 1 });
        assert_eq!(states.as_slice(), &[0, 0]);
        let mut next = Vec::new();
        let next_res = lib.next_flat(&states, 0, &mut next);
        assert_eq!(next_res, tlx_native::native::FlatResult { rc: tlx_native::native::OK, states: 1 });
        assert_eq!(next.as_slice(), &[1, 0]);
        assert_eq!(lib.invariant_raw(&next, 0), 1);
    })
    .join()
    .expect("loaded code remains callable");
}

/// `tlx_abi.h` declares the same host table the Rust descriptor
/// (`native::HostFn`) reports. The probe below is generated from the
/// descriptor and compiled with the same C compiler the generated code is
/// built with, so an offset, a signature, the size or the alignment that
/// either side changes alone fails this test.
#[test]
fn abi_header_matches_the_rust_descriptor() {
    use std::collections::BTreeMap;
    use tlx_native::native::{
        HostArg, HostFn, ProbeCtx, COMPACT_LINE_LO_OFFSET, COMPACT_LINE_SIZE, COMPACT_PUBLISHED_BASE, COMPACT_SLOTS_PER_LINE, HOST_ALIGN,
        HOST_SIZE, PROBE_CAP, PROBE_COMPACT48, PROBE_CTX_ALIGN, PROBE_CTX_SIZE, PROBE_NONE, PROBE_RAW64,
    };

    /// The descriptor's `HostArg` as `tlx_abi.h` spells it.
    fn c_type(a: HostArg) -> &'static str {
        match a {
            HostArg::Ctx => "tlx_ctx *",
            HostArg::State => "const uint64_t *",
            HostArg::WordOut => "uint64_t *",
            HostArg::Args => "const tlx_arg *",
            HostArg::ElemsOut => "const uint64_t **",
            HostArg::U64 => "uint64_t",
            HostArg::U32 => "uint32_t",
            HostArg::I32 => "int",
        }
    }

    /// The callback's field in `tlx_host`.
    fn c_field(f: HostFn) -> &'static str {
        match f {
            HostFn::Emit => "emit",
            HostFn::Error => "error",
            HostFn::Miss => "miss",
            HostFn::Eval => "eval",
            HostFn::Elems => "elems",
            HostFn::Mark => "mark",
            HostFn::Release => "release",
            HostFn::RefOp => "ref_op",
            HostFn::RefElems => "ref_elems",
        }
    }

    let opts = BuildOptions::default();
    assert!(tlx_native::build::compiler_available(&opts.cc), "the ABI cross-check needs the C compiler {}", opts.cc);
    let dir = std::env::temp_dir().join(format!("tlx-native-abi-{}", std::process::id()));
    std::fs::create_dir_all(&dir).expect("create the probe directory");
    std::fs::write(dir.join("tlx_abi.h"), tlx_native::ABI_HEADER).expect("write the header");

    let mut probe = String::from(
        "/* generated by tests/native.rs from native::HostFn */\n#include \"tlx_abi.h\"\n#include <limits.h>\n#include <stddef.h>\n",
    );
    probe.push_str(&format!("_Static_assert(TLX_ABI_VERSION == {}, \"the ABI version\");\n", tlx_native::ABI_VERSION));
    probe.push_str(&format!("_Static_assert(sizeof(tlx_host) == {HOST_SIZE}, \"sizeof(tlx_host)\");\n"));
    probe.push_str(&format!("_Static_assert(_Alignof(tlx_host) == {HOST_ALIGN}, \"_Alignof(tlx_host)\");\n"));
    let mut widths: BTreeMap<&str, u32> = BTreeMap::new();
    for f in HostFn::ALL {
        let sig = f.abi();
        for a in sig.params.iter().chain(sig.ret.iter()) {
            widths.insert(c_type(*a), a.bits());
        }
        let params: Vec<&str> = sig.params.iter().map(|a| c_type(*a)).collect();
        let proto = format!("{} (*)({})", sig.ret.map_or("void", c_type), params.join(", "));
        let field = c_field(f);
        probe.push_str(&format!("_Static_assert(offsetof(tlx_host, {field}) == {}, \"offset of {field}\");\n", f.offset()));
        probe.push_str(&format!("_Static_assert(_Generic(((tlx_host *)0)->{field}, {proto}: 1, default: 0), \"prototype of {field}\");\n"));
    }
    for (t, bits) in widths {
        probe.push_str(&format!("_Static_assert(sizeof({t}) * CHAR_BIT == {bits}, \"width of {t}\");\n"));
    }
    for (sym, proto) in [
        ("tlx_init", "int (*)(const tlx_host *, tlx_ctx *)"),
        ("tlx_next", "int (*)(const tlx_host *, tlx_ctx *, const uint64_t *, uint32_t)"),
        ("tlx_invariant", "int (*)(const tlx_host *, tlx_ctx *, const uint64_t *, uint32_t)"),
        ("tlx_action_property", "int (*)(const tlx_host *, tlx_ctx *, const uint64_t *, const uint64_t *, uint32_t)"),
        ("tlx_next_all", "int (*)(const tlx_host *, tlx_ctx *, const uint64_t *, uint32_t, uint32_t *)"),
        ("tlx_inv_all", "int (*)(const tlx_host *, tlx_ctx *, const uint64_t *, uint32_t, uint32_t, int *)"),
    ] {
        probe.push_str(&format!("_Static_assert(_Generic(&{sym}, {proto}: 1, default: 0), \"prototype of {sym}\");\n"));
    }
    probe.push_str(&format!("_Static_assert(TLXC_PROBE_NONE == {PROBE_NONE}u, \"TLXC_PROBE_NONE\");\n"));
    probe.push_str(&format!("_Static_assert(TLXC_PROBE_RAW64 == {PROBE_RAW64}u, \"TLXC_PROBE_RAW64\");\n"));
    probe.push_str(&format!("_Static_assert(TLXC_PROBE_COMPACT48 == {PROBE_COMPACT48}u, \"TLXC_PROBE_COMPACT48\");\n"));
    probe.push_str(&format!("_Static_assert(TLXC_PROBE_CAP == {PROBE_CAP}u, \"TLXC_PROBE_CAP\");\n"));
    probe
        .push_str(&format!("_Static_assert(TLXC_COMPACT_SLOTS_PER_LINE == {COMPACT_SLOTS_PER_LINE}u, \"TLXC_COMPACT_SLOTS_PER_LINE\");\n"));
    probe
        .push_str(&format!("_Static_assert(TLXC_COMPACT_PUBLISHED_BASE == {COMPACT_PUBLISHED_BASE}u, \"TLXC_COMPACT_PUBLISHED_BASE\");\n"));
    probe.push_str(&format!("_Static_assert(sizeof(tlx_compact_line) == {COMPACT_LINE_SIZE}, \"sizeof(tlx_compact_line)\");\n"));
    probe.push_str(&format!(
        "_Static_assert(offsetof(tlx_compact_line, lo) == {COMPACT_LINE_LO_OFFSET}, \"offsetof(tlx_compact_line, lo)\");\n"
    ));
    probe.push_str(&format!("_Static_assert(sizeof(tlx_probe_ctx) == {PROBE_CTX_SIZE}, \"sizeof(tlx_probe_ctx)\");\n"));
    probe.push_str(&format!("_Static_assert(_Alignof(tlx_probe_ctx) == {PROBE_CTX_ALIGN}, \"_Alignof(tlx_probe_ctx)\");\n"));
    probe.push_str("_Static_assert(offsetof(tlx_ctx_hdr, probe) == 0, \"offsetof(tlx_ctx_hdr, probe)\");\n");
    for (field, off) in [
        ("table_ptr", std::mem::offset_of!(ProbeCtx, table_ptr)),
        ("n", std::mem::offset_of!(ProbeCtx, n)),
        ("len", std::mem::offset_of!(ProbeCtx, len)),
        ("low_mask", std::mem::offset_of!(ProbeCtx, low_mask)),
        ("saved_pending_filtered", std::mem::offset_of!(ProbeCtx, saved_pending_filtered)),
        ("saved_emitted_len", std::mem::offset_of!(ProbeCtx, saved_emitted_len)),
        ("emitted_count", std::mem::offset_of!(ProbeCtx, emitted_count)),
        ("pending_filtered", std::mem::offset_of!(ProbeCtx, pending_filtered)),
        ("candidate_fp", std::mem::offset_of!(ProbeCtx, candidate_fp)),
        ("q_hi_bits", std::mem::offset_of!(ProbeCtx, q_hi_bits)),
        ("last_action", std::mem::offset_of!(ProbeCtx, last_action)),
        ("q_hi_mask", std::mem::offset_of!(ProbeCtx, q_hi_mask)),
        ("mode", std::mem::offset_of!(ProbeCtx, mode)),
        ("has_candidate_fp", std::mem::offset_of!(ProbeCtx, has_candidate_fp)),
    ] {
        probe.push_str(&format!("_Static_assert(offsetof(tlx_probe_ctx, {field}) == {off}, \"offset of tlx_probe_ctx.{field}\");\n"));
    }
    let probe_path = dir.join("probe.c");
    std::fs::write(&probe_path, probe).expect("write the probe");
    let out = std::process::Command::new(&opts.cc)
        .args(["-std=c11", "-fsyntax-only", "-I"])
        .arg(&dir)
        .arg(&probe_path)
        .output()
        .expect("run the C compiler");
    assert!(out.status.success(), "tlx_abi.h and native::HostFn disagree:\n{}", String::from_utf8_lossy(&out.stderr));
    std::fs::remove_dir_all(&dir).expect("remove the probe directory");
}

#[test]
fn flat_slabs_early_stop_and_zero_word_states() {
    use tlx_native::native::{FlatResult, OK};

    let m = model(false);
    // Flat slab appends contiguously into a reused buffer without clearing prior entries.
    let mut slab = Vec::new();
    assert_eq!(m.lib.init_flat(&mut slab), FlatResult { rc: OK, states: 1 });
    assert_eq!(slab, vec![0, 0]);
    assert_eq!(m.lib.next_flat(&[0, 0], 0, &mut slab), FlatResult { rc: OK, states: 1 });
    assert_eq!(m.lib.next_flat(&[0, 0], 1, &mut slab), FlatResult { rc: OK, states: 1 });
    assert_eq!(slab, vec![0, 0, 1, 0, 0, 1]);

    // Early STOP via borrowed slice callback stops after the first emitted successor.
    let mut seen = Vec::new();
    m.lib
        .successors(&[0, 0], &mut |w, act| {
            seen.push((w.to_vec(), act));
            false
        })
        .unwrap();
    assert_eq!(seen, vec![(vec![1, 0], 0)]);

    // Callback panic in init_states unwinds safely across FFI and leaves library usable.
    let r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
        let _ = m.lib.init_states(&mut |_, _| panic!("init slice panic"));
    }));
    assert_eq!(r.expect_err("panic must propagate").downcast_ref::<&str>(), Some(&"init slice panic"));
    slab.clear();
    assert_eq!(m.lib.init_flat(&mut slab), FlatResult { rc: OK, states: 1 });
    assert_eq!(slab, vec![0, 0]);

    // 0-word library: flat slab reports exact emitted count even though 0 u64s are pushed,
    // and slice callback receives empty `&[]` without UB even when C passes NULL.
    const ZERO_WORD: &str = r#"
#include "tlx_abi.h"
static const char *acts[] = {"Step"};
static const char *invs[] = {"Ok"};
static const char *errs[] = {"boom"};
static const tlx_spec_info info = {TLX_ABI_VERSION, 0, 1, 1, acts, invs, 1, errs};
const tlx_spec_info *tlx_info(void) { return &info; }
int tlx_init(const tlx_host *h, tlx_ctx *cx) {
  if (h->emit(cx, 0, 0)) return TLX_STOP;
  if (h->emit(cx, 0, 0)) return TLX_STOP;
  return TLX_OK;
}
int tlx_next(const tlx_host *h, tlx_ctx *cx, const uint64_t *s, uint32_t a) {
  (void)s;
  for (int k = 0; k < 3; k++) {
    if (h->emit(cx, 0, a)) return TLX_STOP;
  }
  return TLX_OK;
}
int tlx_invariant(const tlx_host *h, tlx_ctx *cx, const uint64_t *s, uint32_t i) {
  (void)h; (void)cx; (void)s; (void)i;
  return 1;
}
"#;
    let path = build(ZERO_WORD, &BuildOptions::default()).expect("build zero-word");
    // SAFETY: ZERO_WORD has static metadata, 0-word states, and valid ABI entry points;
    // compiler/cache are trusted.
    let z = unsafe { NativeLib::load(&path) }.expect("load zero-word");
    let mut zslab = Vec::new();
    assert_eq!(z.init_flat(&mut zslab), FlatResult { rc: OK, states: 2 });
    assert!(zslab.is_empty());
    assert_eq!(z.next_flat(&[], 0, &mut zslab), FlatResult { rc: OK, states: 3 });
    assert!(zslab.is_empty());
    let mut count = 0usize;
    z.successors(&[], &mut |w, act| {
        assert!(w.is_empty());
        assert_eq!(act, 0);
        count += 1;
        count < 2
    })
    .unwrap();
    assert_eq!(count, 2, "early STOP in 0-word slice callback must halt remaining emissions");
}

#[test]
fn fused_next_all_and_inv_all_partial_bailout_and_prio() {
    use tlx_native::native::{InvAllResult, NextAllResult, ERR, MISS, OK, STOP, UNSUPPORTED};

    const FUSED: &str = r#"
#include "tlx_abi.h"
static const char *acts[] = {"A0", "A1", "A2"};
static const char *invs[] = {"I0", "I1", "I2"};
static const char *errs[] = {"boom"};
static const tlx_spec_info info = {TLX_ABI_VERSION, 1, 3, 3, acts, invs, 1, errs};
const tlx_spec_info *tlx_info(void) { return &info; }
int tlx_init(const tlx_host *h, tlx_ctx *cx) {
  uint64_t s = 0;
  return h->emit(cx, &s, 0) ? TLX_STOP : TLX_OK;
}
int tlx_next(const tlx_host *h, tlx_ctx *cx, const uint64_t *s, uint32_t a) {
  uint64_t t = s[0] + a + 1;
  if (h->emit(cx, &t, a)) return TLX_STOP;
  return TLX_OK;
}
int tlx_next_all(const tlx_host *h, tlx_ctx *cx, const uint64_t *s, uint32_t prio, uint32_t *failed_out) {
  uint64_t mode = s[0];
  /* Action 0: emits 2 states when mode != 10 */
  if (mode != 10) {
    uint64_t t1 = 100, t2 = 101;
    if (h->emit(cx, &t1, 0)) return TLX_STOP;
    if (h->emit(cx, &t2, 0)) return TLX_STOP;
    if (0u < prio) return TLX_OK;
  }
  /* Action 1: emits 1 partial state and fails on mode == 2 (MISS) or mode == 3 (ERR) or returns UNSUPPORTED on mode == 4 */
  if (mode == 2 || mode == 3) {
    uint64_t partial = 999;
    if (h->emit(cx, &partial, 1)) return TLX_STOP;
    if (failed_out) *failed_out = 1;
    if (mode == 2) { h->miss(cx, 0); return TLX_MISS; }
    h->error(cx, 0);
    return TLX_ERR;
  }
  if (mode == 4) {
    if (failed_out) *failed_out = 1;
    return -3;
  }
  {
    uint64_t t3 = 200;
    if (h->emit(cx, &t3, 1)) return TLX_STOP;
    if (1u < prio) return TLX_OK;
  }
  /* Action 2 */
  {
    uint64_t t4 = 300;
    if (h->emit(cx, &t4, 2)) return TLX_STOP;
  }
  return TLX_OK;
}
int tlx_invariant(const tlx_host *h, tlx_ctx *cx, const uint64_t *s, uint32_t i) {
  (void)h; (void)cx;
  if (s[0] == 1 && i == 1) return 0;
  if (s[0] == 2 && i == 1) return -3;
  if (s[0] == 2 && i == 2) return 0;
  return 1;
}
int tlx_inv_all(const tlx_host *h, tlx_ctx *cx, const uint64_t *s, uint32_t start, uint32_t count, int *status_out) {
  for (uint32_t k = 0; k < count; k++) {
    uint32_t i = start + k;
    int r = tlx_invariant(h, cx, s, i);
    if (r != 1) {
      if (status_out) *status_out = r;
      return (int)i;
    }
  }
  return -1;
}
"#;
    let path = build(FUSED, &BuildOptions::default()).expect("build fused");
    // SAFETY: FUSED has static metadata, 1-word states, and valid ABI entry points;
    // compiler/cache are trusted.
    let lib = unsafe { NativeLib::load(&path) }.expect("load fused");
    assert!(lib.has_next_all());
    assert!(lib.has_inv_all());

    // Normal full multi-action batch (prio = 0).
    let (mut slab, mut runs) = (Vec::new(), Vec::new());
    let r = lib.next_all_flat(&[0], 0, &mut slab, &mut runs);
    assert_eq!(r, NextAllResult { rc: OK, states: 4, raw_emitted: 4, failed_action: None, paused_action: None });
    assert_eq!(slab, vec![100, 101, 200, 300]);
    assert_eq!(runs, vec![(0, 2), (1, 3), (2, 4)]);

    // Action-boundary live word budget:
    // - Budget 2 words: A0 commits 2 states (2 words >= 2), A1 pauses cleanly at its first emit!
    slab.clear();
    runs.clear();
    let r = lib.next_all_flat_bounded(&[0], 0, 2, &mut slab, &mut runs);
    assert_eq!(r, NextAllResult { rc: STOP, states: 2, raw_emitted: 2, failed_action: None, paused_action: Some(1) });
    assert_eq!(slab, vec![100, 101]);
    assert_eq!(runs, vec![(0, 2)]);

    // - Budget 3 words: A0 (2) + A1 (1) commit 3 states (3 words >= 3), A2 pauses at its first emit!
    slab.clear();
    runs.clear();
    let r = lib.next_all_flat_bounded(&[0], 0, 3, &mut slab, &mut runs);
    assert_eq!(r, NextAllResult { rc: STOP, states: 3, raw_emitted: 3, failed_action: None, paused_action: Some(2) });
    assert_eq!(slab, vec![100, 101, 200]);
    assert_eq!(runs, vec![(0, 2), (1, 3)]);

    // - Budget 0 words: A0 still finishes completely (single-action peak), then A1 pauses.
    slab.clear();
    runs.clear();
    let r = lib.next_all_flat_bounded(&[0], 0, 0, &mut slab, &mut runs);
    assert_eq!(r, NextAllResult { rc: STOP, states: 2, raw_emitted: 2, failed_action: None, paused_action: Some(1) });
    assert_eq!(slab, vec![100, 101]);
    assert_eq!(runs, vec![(0, 2)]);

    // Tau-prioritized short-circuit on action 0 (prio = 1).
    slab.clear();
    runs.clear();
    let r = lib.next_all_flat(&[0], 1, &mut slab, &mut runs);
    assert_eq!(r, NextAllResult { rc: OK, states: 2, raw_emitted: 2, failed_action: None, paused_action: None });
    assert_eq!(slab, vec![100, 101]);
    assert_eq!(runs, vec![(0, 2)]);

    // Tau-prioritized action 0 emits nothing (mode = 10) -> action 1 emits and short-circuits (prio = 2).
    slab.clear();
    runs.clear();
    let r = lib.next_all_flat(&[10], 2, &mut slab, &mut runs);
    assert_eq!(r, NextAllResult { rc: OK, states: 1, raw_emitted: 1, failed_action: None, paused_action: None });
    assert_eq!(slab, vec![200]);
    assert_eq!(runs, vec![(1, 1)]);

    // Partial bailout on MISS (mode = 2): action 0's 2 states kept, action 1's partial state discarded.
    slab.clear();
    runs.clear();
    let r = lib.next_all_flat(&[2], 0, &mut slab, &mut runs);
    assert_eq!(r, NextAllResult { rc: MISS, states: 2, raw_emitted: 3, failed_action: Some(1), paused_action: None });
    assert_eq!(slab, vec![100, 101]);
    assert_eq!(runs, vec![(0, 2)]);

    // Partial bailout on ERR (mode = 3) and UNSUPPORTED (mode = 4).
    slab.clear();
    runs.clear();
    let r = lib.next_all_flat(&[3], 0, &mut slab, &mut runs);
    assert_eq!(r, NextAllResult { rc: ERR, states: 2, raw_emitted: 3, failed_action: Some(1), paused_action: None });
    assert_eq!(slab, vec![100, 101]);
    assert_eq!(runs, vec![(0, 2)]);

    slab.clear();
    runs.clear();
    let r = lib.next_all_flat(&[4], 0, &mut slab, &mut runs);
    assert_eq!(r, NextAllResult { rc: UNSUPPORTED, states: 2, raw_emitted: 2, failed_action: Some(1), paused_action: None });
    assert_eq!(slab, vec![100, 101]);
    assert_eq!(runs, vec![(0, 2)]);

    // Mid-action live word budget pause on a large second action:
    // A0 emits 1 state (1 word); A1 attempts 100,000 emits; with word_budget = 5,
    // A1 pauses on its 5th emit (after 4 speculative emits), discards all 4, and
    // keeps A0's 1 state intact!
    const BIG_A1: &str = r#"
#include "tlx_abi.h"
static const char *acts[] = {"A0", "A1"};
static const char *invs[] = {"I0"};
static const char *errs[] = {"boom"};
static const tlx_spec_info info = {TLX_ABI_VERSION, 1, 2, 1, acts, invs, 1, errs};
const tlx_spec_info *tlx_info(void) { return &info; }
int tlx_init(const tlx_host *h, tlx_ctx *cx) {
  uint64_t s = 0;
  return h->emit(cx, &s, 0) ? TLX_STOP : TLX_OK;
}
int tlx_next(const tlx_host *h, tlx_ctx *cx, const uint64_t *s, uint32_t a) {
  (void)s;
  if (a == 0) {
    uint64_t t = 100;
    return h->emit(cx, &t, 0) ? TLX_STOP : TLX_OK;
  }
  for (uint64_t k = 0; k < 100000; k++) {
    uint64_t t = 1000 + k;
    if (h->emit(cx, &t, 1)) return TLX_STOP;
  }
  return TLX_OK;
}
int tlx_next_all(const tlx_host *h, tlx_ctx *cx, const uint64_t *s, uint32_t prio, uint32_t *failed_out) {
  (void)prio; (void)failed_out;
  int r = tlx_next(h, cx, s, 0);
  if (r != TLX_OK) return r;
  return tlx_next(h, cx, s, 1);
}
int tlx_invariant(const tlx_host *h, tlx_ctx *cx, const uint64_t *s, uint32_t i) {
  (void)h; (void)cx; (void)s; (void)i;
  return 1;
}
"#;
    let big_path = build(BIG_A1, &BuildOptions::default()).expect("build big_a1");
    // SAFETY: BIG_A1 has static metadata, 1-word states, and valid ABI entry points.
    let big = unsafe { NativeLib::load(&big_path) }.expect("load big_a1");
    slab.clear();
    runs.clear();
    let r = big.next_all_flat_bounded(&[0], 0, 5, &mut slab, &mut runs);
    assert_eq!(r, NextAllResult { rc: STOP, states: 1, raw_emitted: 5, failed_action: None, paused_action: Some(1) });
    assert_eq!(slab, vec![100]);
    assert_eq!(runs, vec![(0, 1)]);

    // Fused invariants: all hold, violation at 1, unsupported at 1 with violation at 2.
    assert_eq!(lib.invariants_all_raw(&[0], 0, 3), InvAllResult::AllHold);
    assert_eq!(lib.invariants_all_raw(&[1], 0, 3), InvAllResult::Stopped { idx: 1, status: 0 });
    assert_eq!(lib.invariants_all_raw(&[2], 0, 3), InvAllResult::Stopped { idx: 1, status: UNSUPPORTED });
    assert_eq!(lib.invariants_all_raw(&[2], 2, 1), InvAllResult::Stopped { idx: 2, status: 0 });
}
