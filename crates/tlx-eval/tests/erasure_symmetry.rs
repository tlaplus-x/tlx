//! Integration tests for composing `unobserved-state-projection` with
//! declared `.cfg` `SYMMETRY`, `needs_representative_order()`, `symcheck`
//! rollback on broken declared symmetry, and `Str`-atom key avoidance.

use tlx_eval::model::autosym::{self, ReductionKind, ReductionOptions};
use tlx_eval::{Interp, InterpModel};
use tlx_runtime::{explore, Options};
use tlx_sema::Program;

fn load_model(name: &str, tla: &str, cfg: &str) -> InterpModel {
    let dir = tlx_testkit::TempDir::with_spec("erasure-sym", tla, cfg);
    let prog = Program::load(&dir.join(format!("{name}.tla")), &[]).unwrap_or_else(|es| panic!("load failed: {es:?}"));
    let parsed_cfg = tlx_front::cfg::parse_cfg(cfg).expect("parse cfg");
    let ip = Interp::new(prog, parsed_cfg).expect("interp new");
    InterpModel::new(ip).expect("model new")
}

fn explore_distinct(model: &InterpModel) -> u64 {
    let opts = Options { workers: 1, check_deadlock: false, ..Options::default() };
    explore(model, &opts).stats.distinct
}

#[test]
fn uncertified_declared_symmetry_composes_and_enables_representative_order() {
    // `RECURSIVE` helper prevents automatic symmetry certification, so declared
    // `SYMMETRY Sym` composes with `GeneratedErasure` and must enable
    // `needs_representative_order()`.
    let tla = r#"---- MODULE UncertDecl ----
EXTENDS Naturals, FiniteSets, TLC
CONSTANT Server
VARIABLES active, rec
RECURSIVE CountCard(_)
CountCard(S) == IF S = {} THEN 0 ELSE 1 + CountCard(S \ {CHOOSE s \in S : TRUE})
Sym == Permutations(Server)
Init == active = {} /\ rec = [seen |-> {}, pc |-> "init"]
Next ==
    \/ \E s \in Server : active' = active \union {s} /\ rec' = ("pc" :> "add") @@ [rec EXCEPT !.seen = @ \union {s}]
    \/ (active' = {} /\ rec' = [seen |-> {}, pc |-> "reset"])
Inv == CountCard(active) <= Cardinality(Server) /\ rec.seen \subseteq Server
====
"#;
    let cfg = "CONSTANT Server = {s1, s2, s3}\nINIT Init\nNEXT Next\nINVARIANT Inv\nSYMMETRY Sym\nCHECK_DEADLOCK FALSE\n";
    let mut model = load_model("UncertDecl", tla, cfg);
    let base_distinct = explore_distinct(&model);
    let out = autosym::apply_reductions(&mut model, &ReductionOptions::default()).expect("apply_reductions");
    let ReductionKind::Applied { projection: Some(proj), .. } = out.kind else {
        panic!("expected composed projection, got {:?}", out.kind);
    };
    assert_eq!(proj.rule, "unobserved-state-projection");
    assert_eq!(proj.omitted, vec!["rec.pc"]);
    let cert = model.projection_certificate().expect("expected GeneratedErasure certificate");
    assert!(cert.contains("namespace TlxOptimization.GeneratedErasure"));
    assert!(model.has_projected_symmetry());
    assert!(model.needs_representative_order(), "uncertified declared SYMMETRY + VIEW must require representative order");
    let opt_distinct = explore_distinct(&model);
    assert!(opt_distinct < base_distinct, "expected reduction: {opt_distinct} < {base_distinct}");
}

#[test]
fn certified_declared_symmetry_composes_without_extra_representative_order() {
    let tla = include_str!("../../../proofs/symmetry/ErasedRecordFieldsSym.tla");
    let tla_with_sym = tla.replace("====", "Sym == Permutations(Server)\n====");
    let cfg = "CONSTANT Server = {s1, s2, s3}\nINIT Init\nNEXT Next\nINVARIANT Inv\nSYMMETRY Sym\nCHECK_DEADLOCK FALSE\n";
    let mut model = load_model("ErasedRecordFieldsSym", &tla_with_sym, cfg);
    let out = autosym::apply_reductions(&mut model, &ReductionOptions::default()).expect("apply_reductions");
    let ReductionKind::Applied { projection: Some(proj), .. } = out.kind else {
        panic!("expected composed projection, got {:?}", out.kind);
    };
    assert_eq!(proj.rule, "unobserved-state-projection");
    assert_eq!(proj.omitted, vec!["meta.pc", "meta.step"]);
    let cert = model.projection_certificate().expect("expected GeneratedErasedEquivSymmetry certificate");
    assert!(cert.contains("namespace TlxOptimization.GeneratedErasedEquivSymmetry"));
    assert!(!model.needs_representative_order(), "certified GeneratedErasedEquivSymmetry does not need representative order");
}

#[test]
fn broken_declared_symmetry_is_reverted_by_symcheck_probe() {
    // `Sym` exchanges `s1` and `s2`, but `Inv` asymmetrically mentions `s1` (`s1 \notin active`)
    // and `RECURSIVE` keeps `Sym` uncertified. The bounded `symcheck` probe must detect the
    // broken symmetry and revert the composed erasure.
    let tla = r#"---- MODULE BrokenDecl ----
EXTENDS Naturals, TLC
CONSTANT Server, s1
VARIABLES active, rec
RECURSIVE Id(_)
Id(n) == IF n = 0 THEN 0 ELSE 1 + Id(n - 1)
Sym == Permutations(Server)
Init == active = {} /\ rec = [live |-> 0, pc |-> "init"]
Next ==
    \/ \E s \in Server : active' = active \union {s} /\ rec' = ("pc" :> "add") @@ [rec EXCEPT !.live = Id(0)]
    \/ (active' = {} /\ rec' = [live |-> 0, pc |-> "reset"])
Inv == s1 \notin active /\ rec.live = 0
====
"#;
    let cfg = "CONSTANTS Server = {s1, s2, s3}\n  s1 = s1\nINIT Init\nNEXT Next\nINVARIANT Inv\nSYMMETRY Sym\nCHECK_DEADLOCK FALSE\n";
    let mut model = load_model("BrokenDecl", tla, cfg);
    let out = autosym::apply_reductions(&mut model, &ReductionOptions::default()).expect("apply_reductions");
    let ReductionKind::Applied { projection, .. } = out.kind else {
        panic!("expected Applied outcome, got {:?}", out.kind);
    };
    assert!(projection.is_none(), "broken declared SYMMETRY must revert composed erasure: {projection:?}");
    assert!(!model.has_projected_symmetry());
}

#[test]
fn string_symmetry_moving_record_field_key_blocks_field_erasure() {
    let tla = r#"---- MODULE StrKeyMove ----
EXTENDS Naturals, TLC
CONSTANT Keys
VARIABLES x, rec
Init == x \in Keys /\ rec = [live |-> 0, dead |-> "a"]
Next == x' \in Keys /\ rec' = ("dead" :> "b") @@ rec
Inv == x \in Keys /\ rec.live = 0
====
"#;
    let cfg = "CONSTANT Keys = {\"dead\", \"other\"}\nINIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";
    let mut model = load_model("StrKeyMove", tla, cfg);
    // Without moved string keys, `rec.dead` is erased; when `"dead"` is a moved
    // symmetry string key, field erasure on `rec` must be blocked.
    let moved = std::collections::BTreeSet::from([std::sync::Arc::<str>::from("dead"), std::sync::Arc::<str>::from("other")]);
    let blocked = model.project_state_with_sym_keys(&moved, tlx_eval::model::ProjectionMode::DefaultSafe);
    assert!(blocked.is_none(), "Str symmetry moving field key must block erasure: {blocked:?}");

    let allowed = model.project_state_with_sym_keys(&std::collections::BTreeSet::new(), tlx_eval::model::ProjectionMode::DefaultSafe);
    assert_eq!(allowed, Some(("unobserved-state-projection", vec!["rec.dead".to_owned()])));
}
