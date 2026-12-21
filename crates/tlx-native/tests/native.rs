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

/// Append C `_Static_assert` checks for `tlx_orbit_ctx` and its `WordPerm`/*Op
/// structs against Rust `tlx_native::native::Orbit*` (`ARCH-07`).
fn append_orbit_abi_asserts(probe: &mut String) {
    use std::mem::{align_of, offset_of, size_of};
    use tlx_native::native::{
        OrbitByteLutOp, OrbitCtx, OrbitShiftOp, OrbitWideAtomOp, OrbitWordPerm, ORBIT_CTX_ALIGN, ORBIT_CTX_SIZE, ORBIT_MAX_WORDS,
    };
    probe.push_str(&format!("_Static_assert(TLXC_ORBIT_MAX_WORDS == {ORBIT_MAX_WORDS}u, \"TLXC_ORBIT_MAX_WORDS\");\n"));
    probe.push_str(&format!(
        "_Static_assert(sizeof(tlx_shift_op) == {} && _Alignof(tlx_shift_op) == {}, \"tlx_shift_op\");\n",
        size_of::<OrbitShiftOp>(),
        align_of::<OrbitShiftOp>()
    ));
    for (field, off) in [("src_mask", offset_of!(OrbitShiftOp, src_mask)), ("shift", offset_of!(OrbitShiftOp, shift))] {
        probe.push_str(&format!("_Static_assert(offsetof(tlx_shift_op, {field}) == {off}, \"offset of tlx_shift_op.{field}\");\n"));
    }
    probe.push_str(&format!(
        "_Static_assert(sizeof(tlx_byte_lut_op) == {} && _Alignof(tlx_byte_lut_op) == {}, \"tlx_byte_lut_op\");\n",
        size_of::<OrbitByteLutOp>(),
        align_of::<OrbitByteLutOp>()
    ));
    for (field, off) in [
        ("lut_idx", offset_of!(OrbitByteLutOp, lut_idx)),
        ("src_shift", offset_of!(OrbitByteLutOp, src_shift)),
        ("mask", offset_of!(OrbitByteLutOp, mask)),
        ("dst_shift", offset_of!(OrbitByteLutOp, dst_shift)),
    ] {
        probe.push_str(&format!("_Static_assert(offsetof(tlx_byte_lut_op, {field}) == {off}, \"offset of tlx_byte_lut_op.{field}\");\n"));
    }
    probe.push_str(&format!(
        "_Static_assert(sizeof(tlx_wide_atom_op) == {} && _Alignof(tlx_wide_atom_op) == {}, \"tlx_wide_atom_op\");\n",
        size_of::<OrbitWideAtomOp>(),
        align_of::<OrbitWideAtomOp>()
    ));
    for (field, off) in [
        ("mask", offset_of!(OrbitWideAtomOp, mask)),
        ("data_offset", offset_of!(OrbitWideAtomOp, data_offset)),
        ("data_len", offset_of!(OrbitWideAtomOp, data_len)),
        ("src_shift", offset_of!(OrbitWideAtomOp, src_shift)),
        ("dst_shift", offset_of!(OrbitWideAtomOp, dst_shift)),
    ] {
        probe.push_str(&format!("_Static_assert(offsetof(tlx_wide_atom_op, {field}) == {off}, \"offset of tlx_wide_atom_op.{field}\");\n"));
    }
    probe.push_str(&format!(
        "_Static_assert(sizeof(tlx_word_perm) == {} && _Alignof(tlx_word_perm) == {}, \"tlx_word_perm\");\n",
        size_of::<OrbitWordPerm>(),
        align_of::<OrbitWordPerm>()
    ));
    for (field, off) in [
        ("fixed_mask", offset_of!(OrbitWordPerm, fixed_mask)),
        ("shifts_off", offset_of!(OrbitWordPerm, shifts_off)),
        ("lut8s_off", offset_of!(OrbitWordPerm, lut8s_off)),
        ("wide_off", offset_of!(OrbitWordPerm, wide_off)),
        ("shifts_len", offset_of!(OrbitWordPerm, shifts_len)),
        ("lut8s_len", offset_of!(OrbitWordPerm, lut8s_len)),
        ("wide_len", offset_of!(OrbitWordPerm, wide_len)),
    ] {
        probe.push_str(&format!("_Static_assert(offsetof(tlx_word_perm, {field}) == {off}, \"offset of tlx_word_perm.{field}\");\n"));
    }
    probe.push_str(&format!(
        "_Static_assert(sizeof(tlx_orbit_ctx) == {ORBIT_CTX_SIZE} && _Alignof(tlx_orbit_ctx) == {ORBIT_CTX_ALIGN}, \"tlx_orbit_ctx\");\n"
    ));
    for (field, off) in [
        ("word_offsets", offset_of!(OrbitCtx, word_offsets)),
        ("word_perms", offset_of!(OrbitCtx, word_perms)),
        ("shifts", offset_of!(OrbitCtx, shifts)),
        ("lut8s", offset_of!(OrbitCtx, lut8s)),
        ("lut8_data", offset_of!(OrbitCtx, lut8_data)),
        ("wide_ops", offset_of!(OrbitCtx, wide_ops)),
        ("wide_data", offset_of!(OrbitCtx, wide_data)),
        ("num_perms", offset_of!(OrbitCtx, num_perms)),
        ("num_word_groups", offset_of!(OrbitCtx, num_word_groups)),
    ] {
        probe.push_str(&format!("_Static_assert(offsetof(tlx_orbit_ctx, {field}) == {off}, \"offset of tlx_orbit_ctx.{field}\");\n"));
    }
    probe.push_str(
        "_Static_assert(_Generic(((tlx_probe_ctx *)0)->fp_fn, uint64_t (*)(const void *, const uint64_t *, uint32_t): 1, default: 0), \"prototype of tlx_probe_ctx.fp_fn\");\n",
    );
    probe.push_str(
        "_Static_assert(_Generic(((tlx_probe_ctx *)0)->orbit, const tlx_orbit_ctx *: 1, default: 0), \"type of tlx_probe_ctx.orbit\");\n",
    );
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
        HostArg, HostFn, ProbeCtx, COMPACT_LINE_LO_OFFSET, COMPACT_LINE_SIZE, COMPACT_PUBLISHED_BASE, COMPACT_SLOTS_PER_LINE, ERR,
        HOST_ALIGN, HOST_SIZE, MISS, OK, OK_EMITTED, PROBE_CAP, PROBE_COMPACT48, PROBE_CTX_ALIGN, PROBE_CTX_SIZE, PROBE_NONE, PROBE_RAW64,
        STOP, UNSUPPORTED,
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
    for (c_name, rust_val) in [("TLX_OK", OK), ("TLX_STOP", STOP), ("TLX_OK_EMITTED", OK_EMITTED), ("TLX_ERR", ERR), ("TLX_MISS", MISS)] {
        probe.push_str(&format!("_Static_assert({c_name} == ({rust_val}), \"{c_name} matches Rust ABI constant\");\n"));
        probe.push_str(&format!("_Static_assert({c_name} != ({UNSUPPORTED}), \"{c_name} does not collide with UNSUPPORTED\");\n"));
    }
    let abi_codes = [OK, STOP, OK_EMITTED, ERR, MISS, UNSUPPORTED];
    for (i, a) in abi_codes.iter().enumerate() {
        for b in &abi_codes[i + 1..] {
            assert_ne!(a, b, "ABI status codes must be pairwise distinct");
        }
    }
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
    append_orbit_abi_asserts(&mut probe);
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
        ("out_words", std::mem::offset_of!(ProbeCtx, out_words)),
        ("out_fps", std::mem::offset_of!(ProbeCtx, out_fps)),
        ("out_filtered_before", std::mem::offset_of!(ProbeCtx, out_filtered_before)),
        ("out_actions", std::mem::offset_of!(ProbeCtx, out_actions)),
        ("slab_base", std::mem::offset_of!(ProbeCtx, slab_base)),
        ("slab_cap", std::mem::offset_of!(ProbeCtx, slab_cap)),
        ("budget_cap", std::mem::offset_of!(ProbeCtx, budget_cap)),
        ("orbit", std::mem::offset_of!(ProbeCtx, orbit)),
        ("fp_fn", std::mem::offset_of!(ProbeCtx, fp_fn)),
        ("fp_ctx", std::mem::offset_of!(ProbeCtx, fp_ctx)),
        ("q_hi_bits", std::mem::offset_of!(ProbeCtx, q_hi_bits)),
        ("last_action", std::mem::offset_of!(ProbeCtx, last_action)),
        ("paused_action", std::mem::offset_of!(ProbeCtx, paused_action)),
        ("q_hi_mask", std::mem::offset_of!(ProbeCtx, q_hi_mask)),
        ("mode", std::mem::offset_of!(ProbeCtx, mode)),
        ("has_candidate_fp", std::mem::offset_of!(ProbeCtx, has_candidate_fp)),
        ("has_paused", std::mem::offset_of!(ProbeCtx, has_paused)),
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

const DIRECT_SLAB_C: &str = r#"
#include "tlx_abi.h"
#include <string.h>

static const char *acts[] = {"A0", "A1", "A2"};
static const char *invs[] = {"Ok"};
static const char *errs[] = {"boom"};
static const tlx_spec_info info = {TLX_ABI_VERSION, 1, 3, 1, acts, invs, 1, errs};
const tlx_spec_info *tlx_info(void) { return &info; }

static inline void note_act(tlx_probe_ctx *p, uint32_t act) {
  if (act != p->last_action) {
    p->last_action = act;
    p->saved_pending_filtered = p->pending_filtered;
    p->saved_emitted_len = p->emitted_count;
  }
}

static inline int probe_hit(const tlx_probe_ctx *p, uint8_t mode, uint64_t nfp) {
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
    if (++k == TLXC_COMPACT_SLOTS_PER_LINE) { k = 0; g++; }
  }
  return 0;
}

static inline int emit_direct(const tlx_host *h, tlx_ctx *cx, const uint64_t *s1, uint32_t act) {
  tlx_probe_ctx *p = ((const tlx_ctx_hdr *)cx)->probe;
  if (p != NULL && p->slab_cap > 0) {
    uint8_t mode = p->mode;
    uint64_t fp = 0;
    if (mode != TLXC_PROBE_NONE) {
      fp = p->fp_fn != NULL ? p->fp_fn(p->fp_ctx, s1, 1u) : tlx_fp_words(s1, 1u);
      uint64_t nfp = fp == 0 ? 1ULL : fp;
      if (probe_hit(p, mode, nfp)) {
        note_act(p, act);
        p->pending_filtered += 1;
        return TLX_OK;
      }
    }
    note_act(p, act);
    if (p->emitted_count >= p->budget_cap && p->saved_emitted_len > 0) {
      p->paused_action = act;
      p->has_paused = 1;
      return TLX_STOP;
    }
    uint64_t slot = p->emitted_count - p->slab_base;
    if (slot < p->slab_cap) {
      p->out_words[slot] = s1[0];
      if (p->out_fps != NULL) {
        p->out_fps[slot] = fp;
        p->out_filtered_before[slot] = p->pending_filtered;
        p->pending_filtered = 0;
      }
      if (p->out_actions != NULL) {
        p->out_actions[slot] = act;
      }
      p->emitted_count += 1;
      return TLX_OK;
    }
    if (mode != TLXC_PROBE_NONE) {
      p->candidate_fp = fp;
      p->has_candidate_fp = 1;
    }
  }
  return h->emit(cx, s1, act);
}

int tlx_init(const tlx_host *h, tlx_ctx *cx) {
  for (uint64_t i = 0; i < 64; i++) {
    if (emit_direct(h, cx, &i, 0u)) return TLX_STOP;
  }
  return TLX_OK;
}

int tlx_next(const tlx_host *h, tlx_ctx *cx, const uint64_t *s, uint32_t a) {
  uint64_t n = s[0];
  for (uint64_t i = 0; i < n; i++) {
    uint64_t v = i + (uint64_t)a * 100000ULL;
    if (emit_direct(h, cx, &v, a)) return TLX_STOP;
  }
  return TLX_OK;
}

int tlx_next_all(const tlx_host *h, tlx_ctx *cx, const uint64_t *s, uint32_t prio, uint32_t *failed_out) {
  (void)prio;
  uint64_t mode = s[0];
  uint64_t a0_vals[3] = {10, 0, 11};
  for (int i = 0; i < 3; i++) {
    if (emit_direct(h, cx, &a0_vals[i], 0u)) return TLX_STOP;
  }
  if (mode == 1 || mode == 2) {
    uint64_t seen_v = 0, partial_v = 777;
    if (emit_direct(h, cx, &seen_v, 1u)) return TLX_STOP;
    if (emit_direct(h, cx, &partial_v, 1u)) return TLX_STOP;
    if (emit_direct(h, cx, &seen_v, 1u)) return TLX_STOP;
    if (failed_out) *failed_out = 1u;
    if (mode == 1) { h->error(cx, 0u); return TLX_ERR; }
    h->miss(cx, 0u);
    return TLX_MISS;
  }
  if (mode == 3) {
    for (uint64_t i = 0; i < 5000; i++) {
      uint64_t v = 1000 + i;
      if (emit_direct(h, cx, &v, 1u)) return TLX_STOP;
    }
    return TLX_OK;
  }
  uint64_t a1_vals[4] = {0, 20, 0, 21};
  for (int i = 0; i < 4; i++) {
    if (emit_direct(h, cx, &a1_vals[i], 1u)) return TLX_STOP;
  }
  uint64_t a2_vals[2] = {30, 31};
  for (int i = 0; i < 2; i++) {
    if (emit_direct(h, cx, &a2_vals[i], 2u)) return TLX_STOP;
  }
  return TLX_OK;
}

int tlx_invariant(const tlx_host *h, tlx_ctx *cx, const uint64_t *s, uint32_t i) {
  (void)h; (void)cx; (void)s; (void)i;
  return 1;
}
"#;

const ZERO_WORD_DIRECT_C: &str = r#"
#include "tlx_abi.h"
static const char *acts[] = {"Burst"};
static const char *invs[] = {"Ok"};
static const char *errs[] = {"boom"};
static const tlx_spec_info info = {TLX_ABI_VERSION, 0, 1, 1, acts, invs, 1, errs};
const tlx_spec_info *tlx_info(void) { return &info; }
static inline int emit0(const tlx_host *h, tlx_ctx *cx, uint32_t act) {
  tlx_probe_ctx *p = ((const tlx_ctx_hdr *)cx)->probe;
  if (p != NULL && p->slab_cap > 0) {
    uint64_t slot = p->emitted_count - p->slab_base;
    if (slot < p->slab_cap) {
      p->emitted_count += 1;
      return TLX_OK;
    }
  }
  return h->emit(cx, NULL, act);
}
int tlx_init(const tlx_host *h, tlx_ctx *cx) {
  for (int i = 0; i < 5000; i++) if (emit0(h, cx, 0u)) return TLX_STOP;
  return TLX_OK;
}
int tlx_next(const tlx_host *h, tlx_ctx *cx, const uint64_t *s, uint32_t a) {
  (void)s;
  for (int i = 0; i < 5000; i++) if (emit0(h, cx, a)) return TLX_STOP;
  return TLX_OK;
}
int tlx_invariant(const tlx_host *h, tlx_ctx *cx, const uint64_t *s, uint32_t i) {
  (void)h; (void)cx; (void)s; (void)i;
  return 1;
}
"#;

/// Zero-callback proof and fused budget/error/miss rollback at the `tlx-native`
/// ABI boundary across `Raw64` and `Compact48`.
#[test]
fn direct_slab_zero_callbacks_and_fused_rollback() {
    use tlx_native::native::{DedupBuffers, FlatResult, RawProbe, ERR, MISS, OK, STOP};
    use tlx_runtime::fpset::{FpConfig, FpSet, MIN_SLOTS};

    let path = build(DIRECT_SLAB_C, &BuildOptions::default()).expect("build direct slab fixture");
    // SAFETY: DIRECT_SLAB_C has static metadata, 1-word states, and valid ABI entry points.
    let lib = unsafe { NativeLib::load(&path) }.expect("load direct slab fixture");

    let mut out = Vec::new();
    assert_eq!(lib.init_flat(&mut out), FlatResult { rc: OK, states: 64 });
    assert_eq!(out, (0..64u64).collect::<Vec<_>>());
    assert_eq!(lib.emit_cb_calls(), 0, "init_flat within slab_cap must make 0 emit_cb calls");

    out.clear();
    assert_eq!(lib.next_flat(&[100], 0, &mut out), FlatResult { rc: OK, states: 100 });
    assert_eq!(out, (0..100u64).collect::<Vec<_>>());
    assert_eq!(lib.emit_cb_calls(), 0, "next_flat within slab_cap must make 0 emit_cb calls");

    for (tier, cfg) in [("Raw64", FpConfig::fixed(MIN_SLOTS)), ("Compact48", FpConfig::fixed(1 << 21))] {
        let set = FpSet::with_config(cfg);
        assert!(set.try_insert(tlx_native::fp_words(&[0])).unwrap());
        let view = set.probe_view().expect("unspilled FpSet");
        let p = view.raw_parts();
        // SAFETY: `view` borrows the live unspilled `FpSet` for this block.
        let raw = unsafe { RawProbe::from_raw_parts(p.table_ptr, p.n, p.len, p.low_mask, p.q_hi_bits, p.q_hi_mask, p.mode) };

        let before = lib.emit_cb_calls();
        let (mut words, mut fps, mut fb) = (Vec::new(), Vec::new(), Vec::new());
        let dr = lib.next_dedup(&[50], 0, &raw, DedupBuffers { words: &mut words, fps: &mut fps, filtered_before: &mut fb });
        assert_eq!(dr.rc, OK, "{tier}");
        assert_eq!(dr.states, 49, "{tier}: state 0 filtered, 1..50 kept");
        assert_eq!(dr.trailing_filtered, 0, "{tier}");
        assert_eq!(words, (1..50u64).collect::<Vec<_>>(), "{tier}");
        assert_eq!(fb[0], 1, "{tier}: 1 filtered duplicate before state 1");
        assert_eq!(lib.emit_cb_calls() - before, 0, "{tier}: next_dedup must make 0 emit_cb calls");

        // Direct `fp_fn` hook (`fp(x) = fp_words(&[x ^ salt])`) filters matching
        // orbit equivalents inline with 0 `emit_cb` calls.
        unsafe extern "C" fn xor_fp(fp_ctx: *const std::ffi::c_void, state: *const u64, words: u32) -> u64 {
            // SAFETY: `fp_ctx` points to `&u64` salt and `state` has `words == 1` readable `u64`.
            let salt = unsafe { *(fp_ctx as *const u64) };
            let w = unsafe { std::slice::from_raw_parts(state, words as usize) };
            tlx_native::fp_words(&[w[0] ^ salt])
        }
        let salt: u64 = 7;
        // `7 ^ 7 == 0`, whose fingerprint was inserted above, so state `7` is filtered out.
        // SAFETY: `salt` outlives `raw_cb` for this call, and `xor_fp` is non-unwinding.
        let raw_cb = unsafe { raw.with_fp_fn(xor_fp, (&salt as *const u64).cast()) };
        let (mut cb_words, mut cb_fps, mut cb_fb) = (Vec::new(), Vec::new(), Vec::new());
        let cdr = lib.next_dedup(&[10], 0, &raw_cb, DedupBuffers { words: &mut cb_words, fps: &mut cb_fps, filtered_before: &mut cb_fb });
        assert_eq!(cdr.rc, OK, "{tier} fp_fn");
        assert_eq!(cdr.states, 9, "{tier} fp_fn: state 7 filtered via xor_fp");
        assert_eq!(cb_words, vec![0, 1, 2, 3, 4, 5, 6, 8, 9], "{tier} fp_fn");
        assert_eq!(cb_fb[7], 1, "{tier} fp_fn: state 7 filtered before state 8");
        assert_eq!(lib.emit_cb_calls() - before, 0, "{tier} fp_fn: 0 emit_cb calls");

        let (mut words, mut fps, mut fb, mut runs) = (Vec::new(), Vec::new(), Vec::new(), Vec::new());
        let nr = lib.next_all_dedup_bounded(
            &[0],
            0,
            64,
            &raw,
            DedupBuffers { words: &mut words, fps: &mut fps, filtered_before: &mut fb },
            &mut runs,
        );
        assert_eq!(nr.rc, OK, "{tier}");
        assert_eq!(nr.states, 6, "{tier}");
        assert_eq!(words, vec![10, 11, 20, 21, 30, 31], "{tier}");
        assert_eq!(fb, vec![0, 1, 1, 1, 0, 0], "{tier}");
        assert_eq!(runs, vec![(0, 2), (1, 4), (2, 6)], "{tier}");
        assert_eq!(lib.emit_cb_calls() - before, 0, "{tier}: next_all_dedup normal must make 0 emit_cb calls");

        let (mut words, mut fps, mut fb, mut runs) = (Vec::new(), Vec::new(), Vec::new(), Vec::new());
        let pr = lib.next_all_dedup_bounded(
            &[0],
            0,
            3,
            &raw,
            DedupBuffers { words: &mut words, fps: &mut fps, filtered_before: &mut fb },
            &mut runs,
        );
        assert_eq!(pr.rc, STOP, "{tier}");
        assert_eq!(pr.paused_action, Some(1), "{tier}");
        assert_eq!(pr.states, 2, "{tier}: A0 committed, A1 rolled back");
        assert_eq!(pr.raw_emitted, 3, "{tier}");
        assert_eq!(pr.trailing_filtered, 0, "{tier}: A1 filtered duplicates rolled back");
        assert_eq!(words, vec![10, 11], "{tier}");
        assert_eq!(fb, vec![0, 1], "{tier}");
        assert_eq!(runs, vec![(0, 2)], "{tier}");
        assert_eq!(lib.emit_cb_calls() - before, 0, "{tier}: fused budget pause must make 0 emit_cb calls");

        for (mode_val, want_rc) in [(1u64, ERR), (2u64, MISS)] {
            let (mut words, mut fps, mut fb, mut runs) = (Vec::new(), Vec::new(), Vec::new(), Vec::new());
            let fr = lib.next_all_dedup_bounded(
                &[mode_val],
                0,
                64,
                &raw,
                DedupBuffers { words: &mut words, fps: &mut fps, filtered_before: &mut fb },
                &mut runs,
            );
            assert_eq!(fr.rc, want_rc, "{tier} mode={mode_val}");
            assert_eq!(fr.failed_action, Some(1), "{tier} mode={mode_val}");
            assert_eq!(fr.states, 2, "{tier} mode={mode_val}");
            assert_eq!(fr.raw_emitted, 3, "{tier} mode={mode_val}");
            assert_eq!(fr.trailing_filtered, 0, "{tier} mode={mode_val}: A1 pending_filtered rolled back");
            assert_eq!(words, vec![10, 11], "{tier} mode={mode_val}");
            assert_eq!(fps.len(), 2, "{tier} mode={mode_val}");
            assert_eq!(fb, vec![0, 1], "{tier} mode={mode_val}");
            assert_eq!(runs, vec![(0, 2)], "{tier} mode={mode_val}");
            assert_eq!(lib.emit_cb_calls() - before, 0, "{tier}: rollback within slab_cap must make 0 emit_cb calls");
        }
    }
}

/// Cold slab-grow stress at the `tlx-native` ABI boundary: `5,000` unseen states
/// in single-action `next_flat`, fused `next_all_flat_bounded`, and `0`-word
/// `Init`/`Next` make `O(log N)` callbacks while preserving exact order and values.
#[test]
fn direct_slab_cold_grow_5000_states_and_zero_word() {
    use tlx_native::native::{FlatResult, OK};

    let path = build(DIRECT_SLAB_C, &BuildOptions::default()).expect("build direct slab fixture");
    // SAFETY: DIRECT_SLAB_C has static metadata, 1-word states, and valid ABI entry points.
    let lib = unsafe { NativeLib::load(&path) }.expect("load direct slab fixture");

    let mut out = Vec::new();
    let before_grow = lib.emit_cb_calls();
    assert_eq!(lib.next_flat(&[5000], 0, &mut out), FlatResult { rc: OK, states: 5000 });
    let grow_cbs = lib.emit_cb_calls() - before_grow;
    assert!((1..=8).contains(&grow_cbs), "expected O(log N) cold grow callbacks for 5,000 states, got {grow_cbs}");
    assert_eq!(out, (0..5000u64).collect::<Vec<_>>());

    let (mut words, mut runs) = (Vec::new(), Vec::new());
    let before_fused_grow = lib.emit_cb_calls();
    let fg = lib.next_all_flat_bounded(&[3], 0, 10_000, &mut words, &mut runs);
    let fused_cbs = lib.emit_cb_calls() - before_fused_grow;
    assert_eq!(fg.rc, OK);
    assert_eq!(fg.states, 5003);
    assert!((1..=8).contains(&fused_cbs), "expected O(log N) cold grow callbacks for fused 5,003 states, got {fused_cbs}");
    assert_eq!(runs, vec![(0, 3), (1, 5003)]);
    assert_eq!(&words[..3], &[10, 0, 11]);
    assert_eq!(&words[3..], &(1000..6000u64).collect::<Vec<_>>()[..]);

    let zpath = build(ZERO_WORD_DIRECT_C, &BuildOptions::default()).expect("build 0w direct");
    // SAFETY: ZERO_WORD_DIRECT_C has static metadata, 0-word states, and valid ABI entry points.
    let zlib = unsafe { NativeLib::load(&zpath) }.expect("load 0w direct");
    let mut zout = Vec::new();
    assert_eq!(zlib.init_flat(&mut zout), FlatResult { rc: OK, states: 5000 });
    assert!(zout.is_empty());
    let zcbs = zlib.emit_cb_calls();
    assert!((1..=8).contains(&zcbs), "expected O(log N) cold grow callbacks for 0-word 5,000-state Init, got {zcbs}");
    let zbefore = zlib.emit_cb_calls();
    assert_eq!(zlib.next_flat(&[], 0, &mut zout), FlatResult { rc: OK, states: 5000 });
    assert!(zout.is_empty());
    let znext_cbs = zlib.emit_cb_calls() - zbefore;
    assert!((1..=8).contains(&znext_cbs), "expected O(log N) cold grow callbacks for 0-word 5,000-state Next, got {znext_cbs}");
}
