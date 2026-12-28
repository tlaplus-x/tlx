//! Consolidated integration test binary for `tlx-compile`.
//!
//! `Cargo.toml` sets `autotests = false` so the 33 stateless test modules
//! compile and link into one binary. `value_store_runs.rs` and
//! `value_store_switch.rs` stay in their own binaries because they mutate
//! process-wide environment variables.

mod action_let_setmode;
mod action_templates;
mod atom_equality;
mod bags;
mod cgen_i64_bounds;
mod composition;
mod const_op_peel_and_multi_union;
mod const_product_lowering;
mod const_proj_and_quant_opt;
mod const_set_shapes;
mod dedup_and_reuse;
mod dedup_prefilter;
mod defer_strict_sharing;
mod encoded_order;
mod except_primed_seq_intervals;
mod except_union;
mod exec_errors;
mod exec_fast;
mod exec_memo;
mod exec_region;
mod exec_vs_native;
mod exec_vs_native_random;
mod exists_witness_narrow;
mod field_comparability;
mod fused_and_lut;
mod higher_order_let_hoisting;
mod industrial_lowering;
mod interp_capture;
mod interval_set_witness;
#[cfg(feature = "jit")]
mod jit_mixed;
mod map_extensional_domain;
mod map_family;
mod materialized_def_lazy;
mod mixed_cgen;
mod mixed_regions;
mod native_plan;
mod native_set_lowering;
mod operation_matrix;
mod orbit_prefilter;
mod ordered_function_sets;
mod packed_top_level;
mod projected_view_orbit;
mod raw_state;
mod read_only_inputs;
mod record_set_space_member;
mod recursive_ops;
mod recursive_seq_coerce_extremum;
mod region_formation;
mod regions;
mod repr_native;
mod semi_factorized_sym;
mod seq_family;
mod set_family;
mod set_ranking_order_union;
mod set_seq_rec;
mod set_space_and_subset_fold;
mod structural_member;
mod subword_composites_and_small_sym;
mod support;
mod union_of_ranges;
mod union_record_except_lowering;
mod union_scalar_fields;
mod volatile;

#[test]
fn all_test_files_registered() {
    const REGISTERED: &[&str] = &[
        "action_let_setmode",
        "action_templates",
        "atom_equality",
        "bags",
        "cgen_i64_bounds",
        "composition",
        "const_op_peel_and_multi_union",
        "const_product_lowering",
        "const_proj_and_quant_opt",
        "const_set_shapes",
        "dedup_and_reuse",
        "dedup_prefilter",
        "defer_strict_sharing",
        "encoded_order",
        "except_primed_seq_intervals",
        "except_union",
        "exec_errors",
        "exec_fast",
        "exec_memo",
        "exec_region",
        "exec_vs_native",
        "exec_vs_native_random",
        "exists_witness_narrow",
        "field_comparability",
        "fold_max_set_size",
        "fused_and_lut",
        "higher_order_let_hoisting",
        "industrial_lowering",
        "integration",
        "interp_capture",
        "interval_set_witness",
        "jit_mixed",
        "map_extensional_domain",
        "map_family",
        "materialized_def_lazy",
        "mixed_cgen",
        "mixed_regions",
        "native_plan",
        "native_set_lowering",
        "operation_matrix",
        "orbit_prefilter",
        "ordered_function_sets",
        "packed_top_level",
        "projected_view_orbit",
        "raw_state",
        "read_only_inputs",
        "record_set_space_member",
        "recursive_ops",
        "recursive_seq_coerce_extremum",
        "region_formation",
        "regions",
        "repr_native",
        "semi_factorized_sym",
        "seq_family",
        "set_family",
        "set_ranking_order_union",
        "set_seq_rec",
        "set_space_and_subset_fold",
        "structural_member",
        "subword_composites_and_small_sym",
        "union_of_ranges",
        "union_record_except_lowering",
        "union_scalar_fields",
        "value_store_runs",
        "value_store_switch",
        "volatile",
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
    assert_eq!(found, expected, "every crates/tlx-compile/tests/*.rs file must be registered in tests/integration.rs or Cargo.toml");
}
