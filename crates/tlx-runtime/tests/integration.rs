//! Consolidated integration test binary for `tlx-runtime`.

mod cand_spill;
mod checkpoint;
mod coarse_order;
mod dump;
mod explore;
mod fpset_disk;
mod fpset_probe;
mod liveness;
mod observer;
mod ordered_edges;
mod pipeline;
mod por;
mod queue;
mod quotient_liveness;
mod safepoint;
mod spill;
mod sweepline;
mod view_trace;

#[test]
fn all_test_files_registered() {
    const REGISTERED: &[&str] = &[
        "cand_spill",
        "checkpoint",
        "coarse_order",
        "dump",
        "explore",
        "fpset_disk",
        "fpset_probe",
        "integration",
        "liveness",
        "observer",
        "ordered_edges",
        "pipeline",
        "por",
        "queue",
        "quotient_liveness",
        "safepoint",
        "spill",
        "sweepline",
        "view_trace",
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
    assert_eq!(found, expected, "every crates/tlx-runtime/tests/*.rs file must be registered in tests/integration.rs");
}
