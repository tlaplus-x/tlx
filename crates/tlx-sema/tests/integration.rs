//! Consolidated integration test binary for `tlx-sema` and shared test helpers.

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
mod optimization;
mod partial_equiv_symmetry;
mod phase_projection;
mod rec_symmetry;
mod resolve;
mod sany;
mod sym_norm;
mod sym_totality_card_union;
mod sym_totality_demorgan_bounds;
mod temporal_symmetry;

use std::collections::BTreeSet;

use tlx_front::cfg::{parse_cfg, Config};
use tlx_sema::{
    hir::{Expr, ExprKind, OpRef, RootSymbol},
    optimize::{
        choose_symmetry_certificate_with_typed_groups, partial_equiv_symmetry_certificate_with_typed_groups_and_layout_with_oracle,
        phase_projection_with_spec_avoiding, symmetry_certificate_with_typed_groups_and_layout_with_oracle,
        symmetry_projection_certificate_with_typed_groups, temporal_subgroup_symmetry_certificate_with_spec_and_layout_with_oracle,
        temporal_symmetry_certificate_with_typed_groups_and_layout_with_oracle, unobserved_projection_with_spec_avoiding,
        CertifiedSymmetry, CheckSpec, FieldProjection, ProofCertKind, SymGroup, SymSubgroup, TemporalSpec,
    },
    Program,
};

pub(crate) const RULES_LEAN: &str = include_str!("../src/optimize/Rules.lean");

pub(crate) fn load_spec(files: &[(&str, &str)], root: &str) -> Program {
    let dir = tlx_testkit::TempDir::new("sema-test");
    for &(name, src) in files {
        dir.write(name, src);
    }
    let mut prog = Program::load(&dir.join(root), &[]).unwrap_or_else(|e| panic!("load {root} failed: {e:?}"));
    prog.resolve_all_root();
    let errs = prog.take_errors();
    assert!(errs.is_empty(), "sema errors for {root}: {errs:?}");
    prog
}

pub(crate) fn load_single(name: &str, tla: &str) -> Program {
    let file = if name.ends_with(".tla") { name.to_owned() } else { format!("{name}.tla") };
    load_spec(&[(&file, tla)], &file)
}

pub(crate) fn load_with_cfg(name: &str, tla: &str, cfg_src: &str) -> (Program, Config) {
    (load_single(name, tla), parse_cfg(cfg_src).unwrap())
}

pub(crate) fn root_call(prog: &Program, name: &str) -> Expr {
    let Some(RootSymbol::Def(id)) = prog.lookup_resolved_root(name) else {
        panic!("missing root def `{name}`");
    };
    Expr::new(ExprKind::Apply { op: OpRef::Def(id), args: vec![] }, prog.defs[id.idx()].span)
}

pub(crate) fn std_roots(prog: &Program) -> [Expr; 3] {
    ["Init", "Next", "Inv"].map(|n| root_call(prog, n))
}

pub(crate) fn with_cfg_spec<R>(
    name: &str,
    tla: &str,
    cfg_src: &str,
    f: impl FnOnce(&Program, &Config, &Expr, &Expr, CheckSpec<'_>) -> R,
) -> R {
    let (prog, cfg) = load_with_cfg(name, tla, cfg_src);
    let init = root_call(&prog, cfg.init.as_deref().expect("INIT"));
    let next = root_call(&prog, cfg.next.as_deref().expect("NEXT"));
    let invs: Vec<_> = cfg.invariants.iter().map(|n| root_call(&prog, n)).collect();
    let cons: Vec<_> = cfg.constraints.iter().map(|n| root_call(&prog, n)).collect();
    let acons: Vec<_> = cfg.action_constraints.iter().map(|n| root_call(&prog, n)).collect();
    let spec = CheckSpec { invariants: &invs, init_props: &[], constraints: &cons, action_constraints: &acons, action_props: &[] };
    f(&prog, &cfg, &init, &next, spec)
}

pub(crate) const SAFETY_THEOREMS: &[&str] =
    &["orbit_key_equivalent", "certificate", "optimization_correct", "specification_correct", "counterexample_lifts", "deadlock_preserved"];

pub(crate) const TEMPORAL_THEOREMS: &[&str] = &[
    "certificate",
    "optimization_correct",
    "specification_correct",
    "counterexample_lifts",
    "deadlock_preserved",
    "orbit_key_equivalent",
    "trace_projects",
    "quotient_trace_lifts",
    "temporal_optimization_correct",
    "quotient_lasso_lifts",
    "orbit_finite",
];

pub(crate) fn angle_action(action: Expr, sub: Expr) -> Expr {
    let span = action.span;
    Expr::new(ExprKind::AngleAction { action, sub }, span)
}

pub(crate) fn verify_lean(label: &str, cert: &str, expected_theorems: &[&str]) {
    tlx_testkit::lean::verify_standalone_if_available(label, &format!("{RULES_LEAN}\n{cert}"), expected_theorems);
}

pub(crate) fn verify_lean_rejects(label: &str, mutated_cert: &str) {
    tlx_testkit::lean::verify_mutation_rejected_if_available(label, &format!("{RULES_LEAN}\n{mutated_cert}"));
}

pub(crate) fn model_groups(raw: &[Vec<String>]) -> Vec<SymGroup> {
    raw.iter().map(|ks| SymGroup::model(ks.clone())).collect()
}

pub(crate) fn phase_projection_with_spec(p: &Program, c: &Config, i: &Expr, n: &Expr, s: CheckSpec<'_>) -> Option<FieldProjection> {
    phase_projection_with_spec_avoiding(p, c, i, n, s, &BTreeSet::new())
}

pub(crate) fn unobserved_projection_with_spec(p: &Program, c: &Config, i: &Expr, n: &Expr, s: CheckSpec<'_>) -> Option<FieldProjection> {
    unobserved_projection_with_spec_avoiding(p, c, i, n, s, &BTreeSet::new())
}

pub(crate) fn symmetry_certificate(p: &Program, c: &Config, i: &Expr, n: &Expr, obs: &[Expr], g: &[Vec<String>]) -> Option<String> {
    symmetry_certificate_with_spec(p, c, i, n, CheckSpec::invariants_only(obs), g)
}

pub(crate) fn symmetry_certificate_with_spec(
    p: &Program,
    c: &Config,
    i: &Expr,
    n: &Expr,
    s: CheckSpec<'_>,
    g: &[Vec<String>],
) -> Option<String> {
    symmetry_certificate_with_typed_groups_and_layout(p, c, i, n, s, &model_groups(g)).map(|c| c.certificate)
}

pub(crate) fn symmetry_certificate_with_typed_groups_and_layout(
    p: &Program,
    c: &Config,
    i: &Expr,
    n: &Expr,
    s: CheckSpec<'_>,
    g: &[SymGroup],
) -> Option<CertifiedSymmetry> {
    symmetry_certificate_with_typed_groups_and_layout_with_oracle(p, c, i, n, s, g, None)
}

pub(crate) fn equiv_symmetry_certificate_with_spec(
    p: &Program,
    c: &Config,
    i: &Expr,
    n: &Expr,
    s: CheckSpec<'_>,
    g: &[Vec<String>],
) -> Option<String> {
    symmetry_certificate_with_typed_groups_and_layout(p, c, i, n, s, &model_groups(g))
        .filter(|c| c.kind == ProofCertKind::EquivSymmetry)
        .map(|c| c.certificate)
}

pub(crate) fn symmetry_projection_certificate_with_spec(
    p: &Program,
    c: &Config,
    i: &Expr,
    n: &Expr,
    s: CheckSpec<'_>,
    g: &[Vec<String>],
    v: &Expr,
) -> Option<String> {
    symmetry_projection_certificate_with_typed_groups(p, c, i, n, s, &model_groups(g), v).map(|c| c.lean)
}

pub(crate) fn choose_symmetry_certificate_with_spec(
    p: &Program,
    c: &Config,
    i: &Expr,
    n: &Expr,
    s: CheckSpec<'_>,
    g: &[Vec<String>],
) -> Option<String> {
    choose_symmetry_certificate_with_typed_groups(p, c, i, n, s, &model_groups(g)).map(|c| c.lean)
}

pub(crate) fn partial_equiv_symmetry_certificate_with_spec(
    p: &Program,
    c: &Config,
    i: &Expr,
    n: &Expr,
    s: CheckSpec<'_>,
    g: &[Vec<String>],
) -> Option<String> {
    partial_equiv_symmetry_certificate_with_typed_groups_and_layout_with_oracle(p, c, i, n, s, &model_groups(g), None)
        .map(|c| c.certificate)
}

pub(crate) fn temporal_symmetry_certificate_with_typed_groups_and_layout(
    p: &Program,
    c: &Config,
    i: &Expr,
    n: &Expr,
    s: CheckSpec<'_>,
    t: TemporalSpec<'_>,
    g: &[SymGroup],
) -> Option<CertifiedSymmetry> {
    temporal_symmetry_certificate_with_typed_groups_and_layout_with_oracle(p, c, i, n, s, t, g, None)
}

pub(crate) fn temporal_subgroup_symmetry_certificate_with_spec_and_layout(
    p: &Program,
    c: &Config,
    i: &Expr,
    n: &Expr,
    s: CheckSpec<'_>,
    t: TemporalSpec<'_>,
    sg: &SymSubgroup,
) -> Option<CertifiedSymmetry> {
    temporal_subgroup_symmetry_certificate_with_spec_and_layout_with_oracle(p, c, i, n, s, t, sg, None)
}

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
        "optimization",
        "partial_equiv_symmetry",
        "phase_projection",
        "rec_symmetry",
        "resolve",
        "sany",
        "sym_norm",
        "sym_totality_card_union",
        "sym_totality_demorgan_bounds",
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
