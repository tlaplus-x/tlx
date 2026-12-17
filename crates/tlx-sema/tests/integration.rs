//! Consolidated integration test binary for `tlx-sema`.

mod age_projection;
mod call_semantics;
mod cfg_overrides;
mod choose_symmetry;
mod constrained_certificates;
mod def_scoped_int_symmetry;
mod equiv_symmetry;
mod erased_symmetry;
mod erasure_record_fields;
mod fresh_alloc_symmetry;
mod keyed_fd_choose_symmetry;
mod keyed_symmetry;
mod live_versions;
mod modules;
mod nested_allocation;
mod optimization;
mod partial_equiv_symmetry;
mod phase_projection;
mod projection;
mod rec_symmetry;
mod resolve;
mod sany;
mod sequence_projection;
mod sym_norm;
mod temporal_symmetry;

#[test]
fn all_test_files_registered() {
    const REGISTERED: &[&str] = &[
        "age_projection",
        "call_semantics",
        "cfg_overrides",
        "choose_symmetry",
        "constrained_certificates",
        "def_scoped_int_symmetry",
        "equiv_symmetry",
        "erased_symmetry",
        "erasure_record_fields",
        "fresh_alloc_symmetry",
        "integration",
        "keyed_fd_choose_symmetry",
        "keyed_symmetry",
        "live_versions",
        "modules",
        "nested_allocation",
        "optimization",
        "partial_equiv_symmetry",
        "phase_projection",
        "projection",
        "rec_symmetry",
        "resolve",
        "sany",
        "sequence_projection",
        "sym_norm",
        "temporal_symmetry",
    ];
    let dir = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("tests");
    let mut found: Vec<String> = std::fs::read_dir(&dir)
        .unwrap()
        .filter_map(|e| {
            let path = e.ok()?.path();
            (path.extension()?.to_str()? == "rs").then(|| path.file_stem()?.to_str().map(String::from)).flatten()
        })
        .collect();
    found.sort();
    let expected: Vec<String> = REGISTERED.iter().map(|s| (*s).to_string()).collect();
    assert_eq!(found, expected, "every crates/tlx-sema/tests/*.rs file must be registered in tests/integration.rs");
}
