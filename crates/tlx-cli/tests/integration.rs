//! Consolidated integration test binary for `tlx-cli`.
//!
//! `Cargo.toml` sets `autotests = false` so the CLI test modules compile and
//! link into one binary instead of one executable per file. `optimization.rs`
//! remains its own `[[test]]` target so `cargo test -p tlx-cli --test
//! optimization` keeps working.

mod common;

mod action_split_fuel;
mod age_projection;
mod angle_action_order;
mod archive_elision;
mod atom_type_widening;
mod autosym;
mod autosym_augment;
mod bitset_card;
mod call_semantics;
mod cardinality_stream;
mod cc_at_exit;
mod cfg_overrides;
mod cfg_value_reductions;
#[cfg(unix)]
mod checkpoint;
mod choose_soundness;
mod cli_formulas;
mod compile_point_bugs;
mod concat_constant;
mod config;
mod confluence_symmetry;
mod constrained_reductions;
mod continue_opt;
mod coverage;
mod default_projections;
mod diagnostics;
mod dump_trace;
mod enabled_eval;
mod equiv_bags;
mod equiv_folds;
mod equiv_soundness;
mod erasure_record_fields;
mod escape;
mod exists_elision;
mod fairness_property_order;
mod fold_lowering_budget;
mod fpset_full;
mod fresh_alloc_sym;
mod fuzztla_regressions;
mod history_projection;
mod identity_view_pipeline;
mod init_let;
mod int_scalarset_composition;
mod java_only;
mod keyed_fd_choose_sym;
mod labelled_property;
mod lazy_fcn_application;
mod let_chain;
mod live_edges;
mod live_mem;
mod live_miss;
mod liveness_const_operand;
mod max_set_size;
mod maxmem;
mod module_resolution;
mod msg_count_projection;
mod next_fn_fingerprint_exit;
mod optimization_composition;
mod optimization_confluence;
mod optimization_lean;
mod optimization_live_versions;
mod optimization_nested;
mod optimization_ordered;
mod output;
mod paranoid;
mod partial_equiv_sym;
mod per_solution_livecheck;
mod phase_projection;
mod prerun;
mod property_classify;
mod repr_litmus;
mod representative_order;
mod resume_effects;
mod sema_value_fixes;
mod sequence_projection;
mod sequential_reductions;
#[cfg(unix)]
mod signals;
mod sim_liveness;
mod stubborn_por;
mod subset_bound_stream;
mod sweepline_progress;
mod symcheck;
mod tableau_short_circuit;
mod temporal_probes;
mod temporal_symmetry;
mod threshold_counter_projection;
mod tiers;
mod tlc_equality;
mod union_enumerability;
mod value_store;
mod view_difftrace;
mod view_symmetry;
mod view_trace;
mod widening;

#[test]
fn all_test_files_registered() {
    const REGISTERED: &[&str] = &[
        "action_split_fuel",
        "age_projection",
        "angle_action_order",
        "archive_elision",
        "atom_type_widening",
        "autosym",
        "autosym_augment",
        "bitset_card",
        "call_semantics",
        "cardinality_stream",
        "cc_at_exit",
        "cfg_overrides",
        "cfg_value_reductions",
        "checkpoint",
        "choose_soundness",
        "cli_formulas",
        "compile_point_bugs",
        "concat_constant",
        "config",
        "confluence_symmetry",
        "constrained_reductions",
        "continue_opt",
        "coverage",
        "default_projections",
        "diagnostics",
        "dump_trace",
        "enabled_eval",
        "equiv_bags",
        "equiv_folds",
        "equiv_soundness",
        "erasure_record_fields",
        "escape",
        "exists_elision",
        "fairness_property_order",
        "fold_lowering_budget",
        "fpset_full",
        "fresh_alloc_sym",
        "fuzztla_regressions",
        "history_projection",
        "identity_view_pipeline",
        "init_let",
        "int_scalarset_composition",
        "integration",
        "java_only",
        "keyed_fd_choose_sym",
        "labelled_property",
        "lazy_fcn_application",
        "let_chain",
        "live_edges",
        "live_mem",
        "live_miss",
        "liveness_const_operand",
        "max_set_size",
        "maxmem",
        "module_resolution",
        "msg_count_projection",
        "next_fn_fingerprint_exit",
        "optimization",
        "optimization_composition",
        "optimization_confluence",
        "optimization_lean",
        "optimization_live_versions",
        "optimization_nested",
        "optimization_ordered",
        "output",
        "paranoid",
        "partial_equiv_sym",
        "per_solution_livecheck",
        "phase_projection",
        "prerun",
        "property_classify",
        "repr_litmus",
        "representative_order",
        "resume_effects",
        "sema_value_fixes",
        "sequence_projection",
        "sequential_reductions",
        "signals",
        "sim_liveness",
        "stubborn_por",
        "subset_bound_stream",
        "sweepline_progress",
        "symcheck",
        "tableau_short_circuit",
        "temporal_probes",
        "temporal_symmetry",
        "threshold_counter_projection",
        "tiers",
        "tlc_equality",
        "union_enumerability",
        "value_store",
        "view_difftrace",
        "view_symmetry",
        "view_trace",
        "widening",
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
    assert_eq!(found, expected, "every crates/tlx-cli/tests/*.rs file must be registered in tests/integration.rs or Cargo.toml");
}
