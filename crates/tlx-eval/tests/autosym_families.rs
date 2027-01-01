//! Family-navigation snapshots for the symmetry analyzer: one spec per
//! operation family (the helpers `model/autosym/analyze/{builtins,expr}.rs`
//! dispatch to) that must report that family's breaker reason at the exact
//! call location, and one per family that must stay proven. Splitting
//! `analyze.rs` into family modules must not change any of these strings.
//!
//! The families are the ones the dispatchers in `analyze::builtins` and
//! `analyze::expr` name: the fold helpers, the order/name dependent
//! helpers (`set_order`, `to_string`, `causal_order`, `chi_square`,
//! `set_to_seq`), the random helpers, the effect helpers (`print`,
//! `tlc_effect`, `io_effect`) and the expression binders.

use tlx_eval::model::autosym::{self, Analysis, Verdict};
use tlx_eval::{Interp, InterpModel};
use tlx_sema::Program;

/// Load module `src` (complete text) with configuration `cfg`.
fn try_load_with(src: &str, cfg: &str) -> Result<InterpModel, String> {
    let dir = tlx_testkit::TempDir::new("autosym-families");
    let path = dir.write("M.tla", src);
    let prog = Program::load(&path, &[]).map_err(|es| es.iter().map(|e| e.to_string()).collect::<Vec<_>>().join("\n"))?;
    let cfg = tlx_front::cfg::parse_cfg(cfg).map_err(|e| format!("cfg: {e:?}"))?;
    Interp::new(prog, cfg).and_then(InterpModel::new).map_err(|e| e.into_message())
}

/// Every standard and community module the family specs use.
const HEAD: &str = "EXTENDS Naturals, Integers, Sequences, FiniteSets, TLC, TLCExt, Bags, SequencesExt, FiniteSetsExt, Functions, Json, Folds, BagsExt, VectorClocks, Statistics, Randomization\nCONSTANTS Proc, Leader\n";
const CFG: &str = "CONSTANTS\n  Proc = {p1, p2, p3}\n  Leader = q\nINIT Init\nNEXT Next\n";
/// `q` is the scalar result of the operation under test, `s` keeps a `Proc`
/// element in the state so a proven candidate is used (not `Unused`).
const VARS: &str = "VARIABLE q, s\nInit == q = 0 /\\ s = {}\n";

fn body(expr: &str) -> String {
    format!("{VARS}Next == \\E p \\in Proc : s' = s \\cup {{p}} /\\ q' = {expr}\n")
}

fn analysis(b: &str) -> Analysis {
    let src = tlx_testkit::module("M", &format!("{HEAD}{b}"));
    let model = try_load_with(&src, CFG).unwrap_or_else(|e| panic!("{e}\n{src}"));
    autosym::analyze(&model)
}

fn verdict<'a>(an: &'a Analysis, name: &str) -> &'a Verdict {
    &an.sets.iter().find(|s| s.candidate.name == name).unwrap_or_else(|| panic!("no candidate {name}: {an:?}")).verdict
}

/// `file:line:col` of the first occurrence of `needle` in the module built
/// from `b`; the analyzer reports spans with the same coordinates.
fn location_of(b: &str, needle: &str) -> String {
    let src = tlx_testkit::module("M", &format!("{HEAD}{b}"));
    let line = src.lines().position(|l| l.contains(needle)).expect("needle");
    let col = src.lines().nth(line).unwrap().find(needle).expect("needle") + 1;
    format!("M.tla:{}:{col}", line + 1)
}

/// The call `expr` must be rejected with reason `what` at the location of its
/// own occurrence (the family dispatcher reported the right reason and span).
fn assert_reason(expr: &str, what: &str) {
    let b = body(expr);
    let an = analysis(&b);
    match verdict(&an, "Proc") {
        Verdict::Rejected { what: w, at } => {
            assert_eq!(w, what, "reason for {expr:?}\n{b}");
            assert_eq!(at.as_str(), location_of(&b, expr).as_str(), "location for {expr:?}\n{b}");
        }
        v => panic!("expected a breaker for {expr:?}, got {v:?}\n{b}"),
    }
    assert!(an.suggestion(Some(true)).is_none(), "a rejected analysis suggests nothing: {expr:?}");
    assert!(!an.incomplete, "the spec is small enough: {expr:?}");
}

/// The call `expr` must be proven symmetric (no breaker in its family).
fn assert_symmetric(expr: &str) {
    let b = body(expr);
    let an = analysis(&b);
    let s = an.sets.iter().find(|s| s.candidate.name == "Proc").expect("candidate Proc");
    assert!(s.full(), "expected {expr:?} to be proven: {:?}\n{b}", s.verdict);
    assert_eq!(an.group_text(), "Permutations(Proc)");
    assert!(an.suggestion(Some(true)).is_some());
}

// --- order and name dependent families ---

#[test]
fn set_order_family_reports_the_extreme_operation() {
    assert_reason("Max(Proc)", "Max");
    assert_reason("Min(Proc)", "Min");
}

#[test]
fn to_string_family_reports_the_writer_operation() {
    assert_reason("ToString(p)", "ToString");
    assert_reason("TLCFP(p)", "TLCFP");
    assert_reason("ToJson(p)", "ToJson");
    assert_reason("ToJsonArray(p)", "ToJsonArray");
    assert_reason("ToJsonObject([a |-> p])", "ToJsonObject");
}

#[test]
fn causal_order_family_reports_its_operation() {
    assert_reason("CausalOrder(<<p>>, LAMBDA e : 0, LAMBDA e : 0, LAMBDA e : 0)", "CausalOrder");
}

#[test]
fn chi_square_family_reports_its_operation() {
    assert_reason("ChiSquare(Proc, Proc, 1)", "ChiSquare");
}

#[test]
fn set_to_seq_family_reports_its_operation() {
    assert_reason("SetToSeq(Proc)", "SetToSeq");
}

// --- fold families ---

#[test]
fn fold_families_report_the_fold_and_its_operator() {
    let nca = "with an operator not known to be commutative and associative";
    let nc = "LAMBDA x, y : <<x>> \\o y";
    assert_reason(&format!("FoldSet({nc}, <<>>, Proc)"), &format!("FoldSet {nca}"));
    assert_reason(&format!("FoldFunction({nc}, <<>>, [p2 \\in Proc |-> p2])"), &format!("FoldFunction {nca}"));
    assert_reason(&format!("FoldFunctionOnSet({nc}, <<>>, [p2 \\in Proc |-> p2], Proc)"), &format!("FoldFunctionOnSet {nca}"));
    assert_reason(&format!("FoldBag({nc}, <<>>, SetToBag(Proc))"), &format!("FoldBag {nca}"));
}

#[test]
fn map_then_fold_set_family_reports_the_fold_and_its_operator() {
    // A `choose` operator that ignores its set keeps this a pure snapshot of
    // `map_then_fold_set`: the only breaker is the fold order itself.
    assert_reason(
        "MapThenFoldSet(LAMBDA x, y : <<x>> \\o y, <<>>, LAMBDA x : x, LAMBDA S : 0, Proc)",
        "MapThenFoldSet with an operator not known to be commutative and associative",
    );
}

#[test]
fn index_fold_families_do_not_break_on_model_value_order() {
    // FoldSeq/FoldLeft/FoldRight iterate by index: no order of model values.
    let nc = "LAMBDA x, y : <<x>> \\o y";
    assert_symmetric(&format!("FoldSeq({nc}, <<>>, <<p>>)"));
    assert_symmetric(&format!("FoldLeft({nc}, <<>>, <<p>>)"));
    assert_symmetric(&format!("FoldRight({nc}, <<p>>, <<>>)"));
}

// --- random and effect families ---

#[test]
fn random_families_report_the_operation() {
    assert_reason("RandomElement(Proc)", "RandomElement");
    assert_reason("RandomSubset(2, Proc)", "RandomSubset");
    assert_reason("RandomSetOfSubsets(1, 1, Proc)", "RandomSetOfSubsets");
    assert_reason("TLCModelValue(\"x\")", "TLCModelValue");
}

#[test]
fn print_families_are_effects_not_breakers() {
    for (expr, what) in [("Print(\"x\", p)", "Print"), ("PrintT(p)", "PrintT")] {
        let b = body(expr);
        let an = analysis(&b);
        let s = an.sets.iter().find(|s| s.candidate.name == "Proc").expect("candidate Proc");
        assert!(s.full(), "{expr:?} must be proven: {:?}", s.verdict);
        assert_eq!(an.effects, vec![format!("{what} at {}", location_of(&b, expr))], "{expr:?}");
    }
}

#[test]
fn register_and_io_families_are_effects() {
    // `TLCGet`/`TLCSet` and the IO writers add an effect (and the values they
    // print break the symmetry of what they see).
    for (expr, what) in
        [("TLCGet(1)", "TLCGet"), ("JsonSerialize(\"f\", p)", "JsonSerialize"), ("ndJsonSerialize(\"f\", p)", "ndJsonSerialize")]
    {
        let b = body(expr);
        let an = analysis(&b);
        let want = format!("{what} at {}", location_of(&b, expr));
        assert!(an.effects.contains(&want), "{expr:?}: {:?}, want {want:?}", an.effects);
    }
    // `TLCGet("level")` is the same in every state of an orbit: no effect.
    let b = format!("{VARS}Next == \\E p \\in Proc : s' = s \\cup {{p}} /\\ TLCGet(\"level\") < 5 /\\ q' = 1\n");
    let an = analysis(&b);
    assert!(an.effects.is_empty(), "{:?}", an.effects);
    assert!(an.sets[0].full(), "{:?}", an.sets[0].verdict);
}

// --- expression families ---

#[test]
fn choose_family_reports_the_choice_site() {
    assert_reason("CHOOSE x \\in Proc : TRUE", "CHOOSE");
    assert_reason("CHOOSE x \\in Proc : x # p", "CHOOSE");
}

#[test]
fn expression_binders_stay_symmetric() {
    assert_symmetric("IF p = p THEN 1 ELSE 2");
    assert_symmetric("CASE p = p -> 1 [] OTHER -> 2");
    assert_symmetric("Cardinality({x \\in Proc : x = p})");
    assert_symmetric("Len(SelectSeq(<<p>>, LAMBDA x : x = p))");
    assert_symmetric("([x \\in Proc |-> x])[p]");
    assert_symmetric("{x \\in Proc : TRUE}");
    assert_symmetric("Len(SortSeq(<<p>>, LAMBDA a, b : a = b))");
    assert_symmetric("[a |-> p].a");
    assert_symmetric("(<<p, p>>)[1]");
}

mod erasure_symmetry {
    // Integration tests for composing `unobserved-state-projection` with
    // declared `.cfg` `SYMMETRY`, `needs_representative_order()`, `symcheck`
    // rollback on broken declared symmetry, and `Str`-atom key avoidance.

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
        let ReductionKind::Applied { pipeline, .. } = out.kind else {
            panic!("expected composed projection, got {:?}", out.kind);
        };
        let proj = pipeline.primary_projection().expect("expected projection stage");
        assert_eq!(proj.rule, "unobserved-state-projection");
        assert_eq!(proj.details, vec!["rec.pc"]);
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
        let ReductionKind::Applied { pipeline, .. } = out.kind else {
            panic!("expected composed projection, got {:?}", out.kind);
        };
        let proj = pipeline.primary_projection().expect("expected projection stage");
        assert_eq!(proj.rule, "unobserved-state-projection");
        assert_eq!(proj.details, vec!["meta.pc", "meta.step"]);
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
        let ReductionKind::Applied { pipeline, .. } = out.kind else {
            panic!("expected Applied outcome, got {:?}", out.kind);
        };
        assert!(pipeline.primary_projection().is_none(), "broken declared SYMMETRY must revert composed erasure: {pipeline:?}");
        assert!(!model.has_projected_symmetry());
    }

    #[test]
    fn string_symmetry_moving_record_field_key_blocks_field_erasure() {
        let tla = r#"---- MODULE StrKeyMove ----
    EXTENDS Naturals, TLC
    CONSTANT Keys
    VARIABLES x, rec
    Init == x \in Keys /\ rec = [live |-> 0, dead |-> "a"]
    Next == x' \in Keys /\ rec' = ("dead" :> "b") @@ [rec EXCEPT !.live = 1 - @]
    Inv == x \in Keys /\ rec.live \in {0, 1}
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

        // When `rec.live` is also inductively constant (`0`), moving `"dead"` still
        // blocks the composed `DerivedState + Erasure` record projection, while empty
        // moved keys eliminate both `rec.live` and `rec`.
        let tla_const = r#"---- MODULE StrKeyMoveConst ----
    EXTENDS Naturals, TLC
    CONSTANT Keys
    VARIABLES x, rec
    Init == x \in Keys /\ rec = [live |-> 0, dead |-> "a"]
    Next == x' \in Keys /\ rec' = ("dead" :> "b") @@ rec
    Inv == x \in Keys /\ rec.live = 0
    ====
    "#;
        let mut model_const = load_model("StrKeyMoveConst", tla_const, cfg);
        assert!(model_const.project_state_with_sym_keys(&moved, tlx_eval::model::ProjectionMode::DefaultSafe).is_none());
        assert_eq!(
            model_const.project_state_with_sym_keys(&std::collections::BTreeSet::new(), tlx_eval::model::ProjectionMode::DefaultSafe),
            Some(("sequential-state-projection", vec!["rec.live".to_owned(), "rec".to_owned()])),
        );
    }
}

mod keyed_fd_choose_sym {
    // Integration tests for keyed functional-dependency `CHOOSE` automatic symmetry:
    // full-product group discovery, certificate emission, distinct-state reduction,
    // optional `PaxosCommit RM=2` check, and concrete counterexample trace replay.

    use std::path::PathBuf;

    use tlx_eval::model::autosym::{self, ReductionKind, ReductionOptions};
    use tlx_eval::{Interp, InterpModel};
    use tlx_front::cfg::parse_cfg;
    use tlx_runtime::{explore, Model, Options, Outcome};
    use tlx_sema::Program;

    fn repo_root() -> PathBuf {
        PathBuf::from(env!("CARGO_MANIFEST_DIR")).parent().unwrap().parent().unwrap().to_path_buf()
    }

    fn load_model(name: &str, tla: &str, cfg_src: &str) -> InterpModel {
        let dir = tlx_testkit::TempDir::with_spec(name, tla, cfg_src);
        let mod_name =
            tla.lines().find_map(|l| l.split("MODULE ").nth(1)).and_then(|r| r.split_whitespace().next()).expect("MODULE header");
        let path = dir.join(format!("{mod_name}.tla"));
        let prog = Program::load(&path, &[]).unwrap_or_else(|es| panic!("program load failed: {es:?}"));
        let cfg = parse_cfg(cfg_src).expect("cfg parse");
        let ip = Interp::new(prog, cfg).expect("interp init");
        InterpModel::new(ip).expect("model init")
    }

    fn load_fixture() -> (String, String) {
        let root = repo_root();
        let tla = std::fs::read_to_string(root.join("proofs/symmetry/KeyedFdChoose.tla")).unwrap();
        let cfg = std::fs::read_to_string(root.join("proofs/symmetry/KeyedFdChoose.cfg")).unwrap();
        (tla, cfg)
    }

    fn assert_symmetry_applied(outcome: &autosym::ReductionOutcome) -> String {
        match &outcome.kind {
            ReductionKind::Applied { symmetry: Some(sym), .. } => sym.group.clone(),
            other => panic!("expected automatic symmetry reduction to apply, got {other:?}"),
        }
    }

    #[test]
    fn keyed_fd_choose_autosym_proves_full_product_and_emits_certificate() {
        let (tla, cfg) = load_fixture();
        let mut model = load_model("KeyedFdChoose", &tla, &cfg);
        let applied = autosym::apply_reductions(&mut model, &ReductionOptions::default()).expect("autosym apply");
        let group = assert_symmetry_applied(&applied);
        assert_eq!(group, "Permutations(RM) x Permutations(Acceptor)");
        let cert = model.projection_certificate().expect("expected Lean certificate");
        assert!(cert.contains("namespace TlxOptimization.GeneratedKeyedChooseSymmetry"));
        assert!(!cert.contains("sorry"));
    }

    #[test]
    fn single_key_fd_reduces_state_space_and_matches_unreduced() {
        let tla = r#"---- MODULE SingleKeyFdEval ----
    EXTENDS Integers, FiniteSets
    CONSTANTS Acceptor
    Ballot == {0, 1}
    Majority == {Q \in SUBSET Acceptor : Cardinality(Q) * 2 > Cardinality(Acceptor)}
    RECURSIVE Maximum(_)
    Maximum(S) == IF S = {} THEN -1 ELSE LET x == CHOOSE y \in S : TRUE m == Maximum(S \ {x}) IN IF x >= m THEN x ELSE m
    VARIABLES accState, msgs
    Init ==
      /\ accState = [a \in Acceptor |-> [mbal |-> -1, mval |-> "none", bal |-> -1]]
      /\ msgs = {}
    Seed ==
      /\ ~ \E m \in msgs : m.type = "p2a" /\ m.bal = 0
      /\ msgs' = msgs \cup {[type |-> "p2a", bal |-> 0, val |-> "v0"]}
      /\ UNCHANGED accState
    P1a(b) ==
      /\ msgs' = msgs \cup {[type |-> "p1a", bal |-> b]}
      /\ UNCHANGED accState
    P1b(a) ==
      \E m \in msgs :
        /\ m.type = "p1a"
        /\ accState[a].bal < m.bal
        /\ accState' = [accState EXCEPT ![a].bal = m.bal]
        /\ msgs' = msgs \cup {[type |-> "p1b", bal |-> m.bal, mbal |-> accState[a].mbal, mval |-> accState[a].mval, acc |-> a]}
    P2a(b) ==
      /\ ~ \E m \in msgs : m.type = "p2a" /\ m.bal = b
      /\ \E Q \in Majority :
           LET mset == {m \in msgs : m.type = "p1b" /\ m.bal = b /\ m.acc \in Q}
               maxbal == Maximum({m.mbal : m \in mset})
               val == IF maxbal = -1 THEN "v1" ELSE (CHOOSE m \in mset : m.mbal = maxbal).mval
           IN /\ \A a \in Q : \E m \in mset : m.acc = a
              /\ msgs' = msgs \cup {[type |-> "p2a", bal |-> b, val |-> val]}
      /\ UNCHANGED accState
    P2b(a) ==
      \E m \in msgs :
        /\ m.type = "p2a"
        /\ accState[a].bal <= m.bal
        /\ accState' = [accState EXCEPT ![a].mbal = m.bal, ![a].mval = m.val, ![a].bal = m.bal]
        /\ msgs' = msgs \cup {[type |-> "p2b", bal |-> m.bal, val |-> m.val, acc |-> a]}
    Next == Seed \/ (\E b \in Ballot \ {0} : P1a(b) \/ P2a(b)) \/ (\E a \in Acceptor : P1b(a) \/ P2b(a))
    Inv == \A a \in Acceptor : accState[a].mbal \in {-1, 0, 1}
    ===="#;
        let cfg = "CONSTANTS\n  Acceptor = {a1, a2, a3}\nINIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";

        let unreduced = load_model("SingleKeyFdEval", tla, cfg);
        let mut reduced = load_model("SingleKeyFdEval", tla, cfg);
        let applied = autosym::apply_reductions(&mut reduced, &ReductionOptions::default()).expect("autosym apply");
        assert_symmetry_applied(&applied);

        let opts = Options { workers: 1, check_deadlock: false, ..Options::default() };
        let r_unred = explore(&unreduced, &opts);
        let r_red = explore(&reduced, &opts);
        assert_eq!(r_unred.outcome, Outcome::Ok);
        assert_eq!(r_red.outcome, Outcome::Ok);
        assert!(
            r_unred.stats.distinct >= r_red.stats.distinct * 3,
            "expected >= 3x reduction for 3 acceptors: unreduced={} reduced={}",
            r_unred.stats.distinct,
            r_red.stats.distinct
        );
    }

    #[test]
    fn concrete_counterexample_trace_replays_on_injected_violation() {
        let (mut tla, mut cfg) = load_fixture();
        // Violated only after RMPrepare -> Phase2b(bal=0) -> Phase1a(bal=1) -> Phase1b(bal=1)
        // -> Phase2a(bal=1) executes the keyed-FD projected CHOOSE!
        tla =
            tla.replace("====", "NoBal1Prepared == ~ \\E m \\in msgs : m.type = \"phase2a\" /\\ m.bal = 1 /\\ m.val = \"prepared\"\n====");
        cfg.push_str("INVARIANT NoBal1Prepared\n");

        let unreduced = load_model("KeyedFdChoose", &tla, &cfg);
        let mut reduced = load_model("KeyedFdChoose", &tla, &cfg);
        let applied = autosym::apply_reductions(&mut reduced, &ReductionOptions::default()).expect("autosym apply");
        assert_symmetry_applied(&applied);

        let opts = Options { workers: 1, check_deadlock: false, ..Options::default() };
        let r_red = explore(&reduced, &opts);
        assert_eq!(r_red.outcome, Outcome::InvariantViolated("NoBal1Prepared".into()));
        assert!(r_red.trace.len() >= 5, "expected non-trivial trace reaching Phase2a(bal=1), got len={}", r_red.trace.len());

        // Replay every concrete transition of the lifted counterexample trace on the UNREDUCED model.
        let mut inits = Vec::new();
        unreduced.init_states(&mut |s| inits.push(s.vals)).expect("init_states");
        assert!(inits.contains(&r_red.trace[0].state.vals), "trace[0] must be a concrete initial state of the unreduced model");

        for pair in r_red.trace.windows(2) {
            let mut found = false;
            unreduced
                .successors(&pair[0].state, &mut |next_s, _| {
                    if next_s.vals == pair[1].state.vals {
                        found = true;
                        return false;
                    }
                    true
                })
                .expect("successors");
            assert!(found, "every step in the symmetry-reduced counterexample trace must be a concrete unreduced transition");
        }

        let final_state = &r_red.trace.last().unwrap().state;
        let violated = unreduced.check_invariants(final_state).expect("check_invariants");
        assert!(violated.is_some(), "final state of replayed counterexample must violate NoBal1Prepared on unreduced model");
    }

    #[test]
    fn paxos_commit_rm2_certifies_and_achieves_reduction_if_present() {
        let tla_path = repo_root().join("third_party/Examples/specifications/transaction_commit/PaxosCommit.tla");
        let cfg_path = tla_path.with_extension("cfg");
        if !tla_path.is_file() || !cfg_path.is_file() {
            return;
        }
        let cfg_src = std::fs::read_to_string(&cfg_path).expect("read PaxosCommit.cfg");
        let prog = Program::load(&tla_path, &[]).expect("load PaxosCommit");
        let cfg = parse_cfg(&cfg_src).expect("parse cfg");
        let ip = Interp::new(prog, cfg).expect("interp");
        let mut model = InterpModel::new(ip).expect("model");
        let applied = autosym::apply_reductions(&mut model, &ReductionOptions::default()).expect("autosym apply");
        assert_eq!(assert_symmetry_applied(&applied), "Permutations(RM) x Permutations(Acceptor)");
        let cert = model.projection_certificate().expect("certificate");
        assert!(cert.contains("namespace TlxOptimization.GeneratedKeyedChooseSymmetry"));
    }
}

mod fresh_alloc_sym {
    // Integration tests for injective-memo fresh-slot allocator `CHOOSE` automatic
    // orbit symmetry and reconstructible `VIEW`s:
    // - joint `Aut(Node, PrivKey, PubKey) x Permutations(Hash)` discovery & emission,
    // - distinct-state reduction matching unreduced safety verdict across `-interp`,
    //   `-compile`, and `TLX_PARANOID=1`,
    // - concrete counterexample trace replay on an injected `Safety` violation,
    // - optional `MCNanoMedium.cfg` check when `third_party/Examples` is present.

    use std::path::PathBuf;

    use tlx_eval::model::autosym::{self, ReductionKind, ReductionOptions};
    use tlx_eval::{Interp, InterpModel};
    use tlx_front::cfg::parse_cfg;
    use tlx_runtime::{explore, Model, Options, Outcome};
    use tlx_sema::Program;

    fn repo_root() -> PathBuf {
        PathBuf::from(env!("CARGO_MANIFEST_DIR")).parent().unwrap().parent().unwrap().to_path_buf()
    }

    fn load_model(name: &str, tla: &str, cfg_src: &str) -> InterpModel {
        let dir = tlx_testkit::TempDir::with_spec(name, tla, cfg_src);
        let mod_name =
            tla.lines().find_map(|l| l.split("MODULE ").nth(1)).and_then(|r| r.split_whitespace().next()).expect("MODULE header");
        let path = dir.join(format!("{mod_name}.tla"));
        let prog = Program::load(&path, &[]).unwrap_or_else(|es| panic!("program load failed: {es:?}"));
        let cfg = parse_cfg(cfg_src).expect("cfg parse");
        let ip = Interp::new(prog, cfg).expect("interp init");
        InterpModel::new(ip).expect("model init")
    }

    fn load_fixture() -> (String, String) {
        let root = repo_root();
        let tla = std::fs::read_to_string(root.join("proofs/symmetry/FreshAllocChoose.tla")).unwrap();
        let cfg = std::fs::read_to_string(root.join("proofs/symmetry/FreshAllocChoose.cfg")).unwrap();
        (tla, cfg)
    }

    fn optimize_opts() -> ReductionOptions {
        ReductionOptions { optimize: true, ..ReductionOptions::default() }
    }

    fn assert_symmetry_applied(outcome: &autosym::ReductionOutcome) -> String {
        match &outcome.kind {
            ReductionKind::Applied { symmetry: Some(sym), .. } => sym.group.clone(),
            other => panic!("expected automatic symmetry reduction to apply, got {other:?}; stats={:?}", outcome.report.stats_lines),
        }
    }

    #[test]
    fn fresh_alloc_choose_autosym_proves_coupled_product_in_default_mode_and_emits_certificate() {
        let (tla, cfg) = load_fixture();
        // Default mode (without `-optimize`) activates SemiFactorized `Aut(2) x Permutations(Hash)`.
        let mut default_model = load_model("FreshAllocChoose", &tla, &cfg);
        let default_out = autosym::apply_reductions(&mut default_model, &ReductionOptions::default()).expect("default autosym");
        let group = assert_symmetry_applied(&default_out);
        assert!(group.contains("Permutations(Hash)"), "expected Permutations(Hash) in default mode, got {group}");
        assert!(
            group.contains("Aut(Node, PrivKey, PubKey; order 2)"),
            "expected coupled Aut(Node, PrivKey, PubKey; order 2) in default mode, got {group}"
        );
        assert!(default_model.semi_factorized_symmetry().is_some(), "Aut(2) x Permutations(Hash) must be represented as SemiFactorized");
        let cert = default_model.projection_certificate().expect("expected Lean certificate in default mode");
        assert!(cert.contains("namespace TlxOptimization.GeneratedFreshAllocSymmetry"));
        assert!(!cert.contains("sorry"));

        // `-noautosymmetry` keeps the model unreduced.
        let mut noauto_model = load_model("FreshAllocChoose", &tla, &cfg);
        let noauto_out = autosym::apply_reductions(&mut noauto_model, &ReductionOptions { noautosymmetry: true, ..Default::default() })
            .expect("noautosym");
        assert!(matches!(noauto_out.kind, ReductionKind::Applied { symmetry: None, .. }));
        assert!(noauto_model.projection_certificate().is_none());

        // `-optimize` also certifies and applies the same group.
        let mut opt_model = load_model("FreshAllocChoose", &tla, &cfg);
        let applied = autosym::apply_reductions(&mut opt_model, &optimize_opts()).expect("autosym apply");
        assert_eq!(assert_symmetry_applied(&applied), group);
    }

    #[test]
    fn fresh_alloc_choose_reduces_distinct_states_and_matches_unreduced() {
        let (tla, cfg) = load_fixture();
        let unreduced = load_model("FreshAllocChoose", &tla, &cfg);
        let mut reduced = load_model("FreshAllocChoose", &tla, &cfg);
        let applied = autosym::apply_reductions(&mut reduced, &ReductionOptions::default()).expect("default autosym apply");
        assert_symmetry_applied(&applied);

        let opts = Options { workers: 1, check_deadlock: false, ..Options::default() };
        let r_unred = explore(&unreduced, &opts);
        let r_red = explore(&reduced, &opts);
        assert_eq!(r_unred.outcome, Outcome::Ok);
        assert_eq!(r_red.outcome, Outcome::Ok);
        assert!(
            r_unred.stats.distinct >= r_red.stats.distinct * 2,
            "expected >= 2x reduction on FreshAllocChoose: unreduced={} reduced={}",
            r_unred.stats.distinct,
            r_red.stats.distinct
        );
    }

    #[test]
    fn fresh_alloc_choose_concrete_counterexample_trace_replays_on_injected_violation() {
        let (mut tla, mut cfg) = load_fixture();
        // Violated only after CreateGenesis -> ProcessBlock -> CreateTx allocates a child tx block
        // via HashOf and a node processes it into ledger!
        tla = tla.replace(
            "====",
            "NoTxCommitted == ~ \\E n \\in Node, h \\in Hash : ledger[n][h] /= NoBlock /\\ ledger[n][h].block.kind = \"tx\"\n====",
        );
        cfg.push_str("INVARIANT NoTxCommitted\n");

        let unreduced = load_model("FreshAllocChoose", &tla, &cfg);
        let mut reduced = load_model("FreshAllocChoose", &tla, &cfg);
        let applied = autosym::apply_reductions(&mut reduced, &ReductionOptions::default()).expect("default autosym apply");
        assert_symmetry_applied(&applied);

        let opts = Options { workers: 1, check_deadlock: false, ..Options::default() };
        let r_red = explore(&reduced, &opts);
        assert_eq!(r_red.outcome, Outcome::InvariantViolated("NoTxCommitted".into()));
        assert!(r_red.trace.len() >= 4, "expected non-trivial trace reaching CreateTx + ProcessBlock, got len={}", r_red.trace.len());

        // Replay every concrete transition of the lifted counterexample trace on the UNREDUCED model.
        let mut inits = Vec::new();
        unreduced.init_states(&mut |s| inits.push(s.vals)).expect("init_states");
        assert!(inits.contains(&r_red.trace[0].state.vals), "trace[0] must be a concrete initial state of the unreduced model");

        for pair in r_red.trace.windows(2) {
            let mut found = false;
            unreduced
                .successors(&pair[0].state, &mut |next_s, _| {
                    if next_s.vals == pair[1].state.vals {
                        found = true;
                        return false;
                    }
                    true
                })
                .expect("successors");
            assert!(found, "every step in the symmetry-reduced counterexample trace must be a concrete unreduced transition");
        }

        let final_state = &r_red.trace.last().unwrap().state;
        let violated = unreduced.check_invariants(final_state).expect("check_invariants");
        assert!(violated.is_some(), "final state of replayed counterexample must violate NoTxCommitted on unreduced model");
    }

    #[test]
    fn default_mode_profitability_guard_skips_large_coset_orbit_group_until_optimize() {
        // 4 coupled nodes/keys give `|Aut(Node, PrivKey, PubKey)| = 4! = 24 > 16`.
        // In default mode, the guard refuses `Aut(order 24) x Permutations(Hash)`
        // (recording a `-stats` note) and leaves the model unreduced, whereas
        // `-optimize` applies the full `SemiFactorized` `Aut(24) x Permutations(Hash)`.
        let (mut tla, _) = load_fixture();
        tla = tla.replace("n1, n2, sk1, sk2, pk1, pk2", "n1, n2, n3, n4, sk1, sk2, sk3, sk4, pk1, pk2, pk3, pk4");
        tla = tla.replace("PrivKeyOf == n1 :> sk1 @@ n2 :> sk2", "PrivKeyOf == n1 :> sk1 @@ n2 :> sk2 @@ n3 :> sk3 @@ n4 :> sk4");
        tla = tla.replace("PubKeyOf == n1 :> pk1 @@ n2 :> pk2", "PubKeyOf == n1 :> pk1 @@ n2 :> pk2 @@ n3 :> pk3 @@ n4 :> pk4");
        let cfg = r#"CONSTANTS
      Hash = {h1, h2, h3}
      Node = {n1, n2, n3, n4}
      PrivKey = {sk1, sk2, sk3, sk4}
      PubKey = {pk1, pk2, pk3, pk4}
      NoBlock = NoBlock
      NoHash = NoHash
      n1 = n1
      n2 = n2
      n3 = n3
      n4 = n4
      sk1 = sk1
      sk2 = sk2
      sk3 = sk3
      sk4 = sk4
      pk1 = pk1
      pk2 = pk2
      pk3 = pk3
      pk4 = pk4
    INIT Init
    NEXT Next
    INVARIANT Safety
    VIEW View
    CHECK_DEADLOCK FALSE
    "#;
        let mut def_model = load_model("FreshAllocGuard", &tla, cfg);
        let def_out = autosym::apply_reductions(&mut def_model, &ReductionOptions::default()).expect("default guard");
        assert!(
            matches!(def_out.kind, ReductionKind::Applied { symmetry: None, .. }),
            "default mode must skip >16-coset orbit group, got {:?}",
            def_out.kind
        );
        assert!(!def_model.has_symmetry(), "default mode must not install >16-coset orbit group");
        assert!(
            def_out.report.stats_lines.iter().any(|l| l.contains("not applied in default mode")),
            "expected default-mode profitability guard -stats note, got {:?}",
            def_out.report.stats_lines
        );

        let mut opt_model = load_model("FreshAllocGuard", &tla, cfg);
        let opt_out = autosym::apply_reductions(&mut opt_model, &optimize_opts()).expect("opt guard");
        let opt_group = assert_symmetry_applied(&opt_out);
        assert!(opt_group.contains("order 24"), "-optimize must apply Aut(order 24) x Permutations(Hash), got {opt_group}");
        assert!(opt_group.contains("Permutations(Hash)"), "got {opt_group}");
        assert!(opt_model.semi_factorized_symmetry().is_some(), "Aut(24) x Permutations(Hash) must use SemiFactorized");
    }

    #[test]
    fn nano_medium_certifies_and_reduces_if_present() {
        let dir = repo_root().join("third_party/Examples/specifications/NanoBlockchain");
        let tla_path = dir.join("MCNano.tla");
        let small_cfg_path = dir.join("MCNanoSmall.cfg");
        let med_cfg_path = dir.join("MCNanoMedium.cfg");
        if !tla_path.is_file() || !med_cfg_path.is_file() {
            return;
        }

        // End-to-end exploration check on MCNanoSmall (fast): verify default mode activates
        // SemiFactorized `Aut(2) x Permutations(Hash)` and matches the unreduced safety verdict.
        if small_cfg_path.is_file() {
            let small_cfg = std::fs::read_to_string(&small_cfg_path).expect("read MCNanoSmall.cfg");
            let prog_u = Program::load(&tla_path, &[]).unwrap_or_else(|es| panic!("load MCNano.tla: {es:?}"));
            let unred_model = InterpModel::new(Interp::new(prog_u, parse_cfg(&small_cfg).unwrap()).unwrap()).unwrap();
            let prog_r = Program::load(&tla_path, &[]).unwrap();
            let mut red_model = InterpModel::new(Interp::new(prog_r, parse_cfg(&small_cfg).unwrap()).unwrap()).unwrap();
            let applied_small = autosym::apply_reductions(&mut red_model, &ReductionOptions::default()).expect("default autosym small");
            let group_small = assert_symmetry_applied(&applied_small);
            assert!(group_small.contains("Permutations(Hash)"), "expected Permutations(Hash) on MCNanoSmall, got {group_small}");
            assert!(red_model.semi_factorized_symmetry().is_some(), "MCNanoSmall must use SemiFactorized");
            let opts = Options { workers: 1, check_deadlock: false, ..Options::default() };
            let r_unred = explore(&unred_model, &opts);
            let r_red = explore(&red_model, &opts);
            assert_eq!(r_unred.outcome, Outcome::Ok, "unreduced MCNanoSmall must pass");
            assert_eq!(r_red.outcome, Outcome::Ok, "reduced MCNanoSmall must pass");
            assert!(
                r_red.stats.distinct * 2 < r_unred.stats.distinct,
                "expected Hash symmetry to reduce strictly beyond Aut(2) on MCNanoSmall: unreduced={}, reduced={}",
                r_unred.stats.distinct,
                r_red.stats.distinct
            );
        }

        let cfg_src = std::fs::read_to_string(&med_cfg_path).expect("read MCNanoMedium.cfg");
        let prog_def = Program::load(&tla_path, &[]).unwrap_or_else(|es| panic!("load MCNano.tla: {es:?}"));
        let mut default_model = InterpModel::new(Interp::new(prog_def, parse_cfg(&cfg_src).unwrap()).unwrap()).unwrap();
        let default_out = autosym::apply_reductions(&mut default_model, &ReductionOptions::default()).expect("default autosym medium");
        let group = assert_symmetry_applied(&default_out);
        assert!(group.contains("Hash"), "expected Hash orbit symmetry in default mode on MCNanoMedium, got {group}");
        assert!(group.contains("Aut("), "expected coupled Aut subgroup in default mode on MCNanoMedium, got {group}");
        assert!(default_model.semi_factorized_symmetry().is_some(), "MCNanoMedium must use SemiFactorized");
        let cert = default_model.projection_certificate().expect("expected Lean certificate in default mode on MCNanoMedium");
        assert!(cert.contains("namespace TlxOptimization.GeneratedFreshAllocSymmetry"));
        assert!(cert.contains("certificate_with_overrides"), "expected override theorem on MCNanoMedium");
        assert!(!cert.contains("sorry"));
    }
}

mod def_scoped_int_sym {
    // End-to-end `autosym` + certification + BFS/liveness parity tests for
    // module-defined integer-interval/set domain scalarsets (`DefId`-scoped `Int`
    // symmetry) and `Value::Tuple`-backed `1..N` functions.

    use tlx_eval::model::autosym::{self, ReductionKind, ReductionOptions};
    use tlx_eval::{Interp, InterpModel};
    use tlx_front::cfg::parse_cfg;
    use tlx_runtime::liveness::{self, LiveResult};
    use tlx_runtime::{explore, Options, Outcome};
    use tlx_sema::Program;

    fn load_model(name: &str, tla: &str, cfg: &str) -> InterpModel {
        let dir = tlx_testkit::TempDir::with_spec(name, tla, cfg);
        let prog = Program::load(&dir.join(format!("{name}.tla")), &[]).unwrap();
        let cfg = parse_cfg(cfg).unwrap();
        InterpModel::new(Interp::new(prog, cfg).unwrap()).unwrap()
    }

    fn run_bfs(model: &InterpModel) -> (Outcome, usize, u64) {
        let opts = Options { workers: 1, check_deadlock: false, ..Options::default() };
        let rep = explore(model, &opts);
        (rep.outcome, rep.trace.len(), rep.stats.distinct)
    }

    fn run_with_liveness(model: &InterpModel) -> (bool, u64) {
        let opts = Options { workers: 1, check_deadlock: false, ..Options::default() };
        let rep = explore(model, &opts);
        assert!(matches!(rep.outcome, Outcome::Ok), "expected safety Ok, got {:?}", rep.outcome);
        let guard = tlx_runtime::mem::RssGuard::new(usize::MAX, 0);
        let live = liveness::check(model, &model.liveness_input(), model, 1, rep.stats.distinct as usize, rep.live_graph, guard, None);
        let violated = match live {
            LiveResult::Holds => false,
            LiveResult::Violated(_) => true,
            LiveResult::Error(e) => panic!("liveness check error: {e:?}"),
            LiveResult::OutOfMemory(m) => panic!("liveness OOM: {m}"),
        };
        (violated, rep.stats.distinct)
    }

    #[test]
    fn autosym_discovers_interval_and_set_defs_and_deduplicates_overlaps() {
        let variants = [
            ("OneBased", "Actors", "1..N", 3, vec![1, 2, 3]),
            ("ZeroBased", "Nodes", "0..(N - 1)", 3, vec![0, 1, 2]),
            ("Shifted", "Replicas", "10..(10 + N - 1)", 3, vec![10, 11, 12]),
            ("SetLit", "Workers", "{4, 5, 6}", 3, vec![4, 5, 6]),
        ];
        for (name, dom, rhs, n, expected) in variants {
            let tla = format!(
                "---- MODULE {name} ----\n\
                 EXTENDS Naturals\n\
                 CONSTANT N\n\
                 VARIABLES st, cnt\n\
                 {dom} == {rhs}\n\
                 Dup{dom} == {rhs}\n\
                 Init == st = [a \\in {dom} |-> 0] /\\ cnt = 0\n\
                 Next ==\n\
                   \\/ \\E a \\in {dom} : st[a] = 0 /\\ st' = [st EXCEPT ![a] = 1] /\\ UNCHANGED cnt\n\
                   \\/ cnt < N /\\ cnt' = cnt + 1 /\\ UNCHANGED st\n\
                   \\/ UNCHANGED <<st, cnt>>\n\
                 Inv == st \\in [{dom} -> 0..1] /\\ cnt \\in 0..N /\\ \\A a \\in Dup{dom} : a \\in Dup{dom}\n\
                 ====\n"
            );
            let cfg = format!("CONSTANT N = {n}\nINIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n");
            let mut model = load_model(name, &tla, &cfg);
            let an = autosym::analyze(&model);
            let found = an.sets.iter().find(|s| s.candidate.name == dom).expect("expected module-defined Int candidate");
            assert!(found.candidate.def_id.is_some());
            assert!(found.full(), "{name} should be proven full: {:?}", found.verdict);
            let elems: Vec<i32> = found
                .candidate
                .elems
                .iter()
                .map(|v| match v {
                    tlx_value::Value::Int(k) => *k as i32,
                    other => panic!("expected Int, got {other:?}"),
                })
                .collect();
            assert_eq!(elems, expected);
            // Overlapping duplicate `Dup*` must be skipped to preserve disjointness.
            assert!(!an.sets.iter().any(|s| s.candidate.name == format!("Dup{dom}")));

            let out = autosym::apply_reductions(&mut model, &ReductionOptions { noproject: true, ..ReductionOptions::default() }).unwrap();
            assert!(
                matches!(out.kind, ReductionKind::Applied { symmetry: Some(ref a), .. } if a.group == format!("Permutations({dom})")),
                "{name}: expected Permutations({dom}), got {:?} stats={:?}",
                out.kind,
                out.report.stats_lines
            );
            assert!(model.projection_certificate().unwrap().contains("GeneratedEquivSymmetry"));
        }

        // N = 1 (singleton) and N = 8 (> MAX_KEYS = 7) must not be discovered as candidates.
        let small_or_large = r#"---- MODULE Bounds ----
    EXTENDS Naturals
    CONSTANT N
    VARIABLE st
    Proc == 1..N
    Init == st = [p \in Proc |-> 0]
    Next == \E p \in Proc : st[p] = 0 /\ st' = [st EXCEPT ![p] = 1]
    ====
    "#;
        for bad_n in [1, 8] {
            let cfg = format!("CONSTANT N = {bad_n}\nINIT Init\nNEXT Next\n");
            let m = load_model("Bounds", small_or_large, &cfg);
            assert!(!autosym::analyze(&m).sets.iter().any(|s| s.candidate.name == "Proc"));
        }
    }

    #[test]
    fn coexistence_safety_reduces_states_matches_plain_and_lifts_counterexample() {
        let tla = r#"---- MODULE Coexist ----
    EXTENDS Naturals
    CONSTANT N
    VARIABLES st, cnt
    Actors == 1..N
    Init == st = [a \in Actors |-> "idle"] /\ cnt \in 1..N
    Next ==
      \/ \E a \in Actors : st[a] = "idle" /\ st' = [st EXCEPT ![a] = "done"] /\ UNCHANGED cnt
      \/ cnt < N /\ cnt' = cnt + 1 /\ UNCHANGED st
      \/ UNCHANGED <<st, cnt>>
    SafeInv == st \in [Actors -> {"idle", "done"}] /\ cnt \in 1..N
    BadInv == cnt \in 1..N /\ ~(\A a \in Actors : st[a] = "done")
    ====
    "#;
        let safe_cfg = "CONSTANT N = 3\nINIT Init\nNEXT Next\nINVARIANT SafeInv\nCHECK_DEADLOCK FALSE\n";
        let plain = load_model("Coexist", tla, safe_cfg);
        let (plain_out, _, plain_distinct) = run_bfs(&plain);
        assert!(matches!(plain_out, Outcome::Ok));

        let mut reduced = load_model("Coexist", tla, safe_cfg);
        let applied = autosym::apply_reductions(&mut reduced, &ReductionOptions::default()).unwrap();
        assert!(matches!(applied.kind, ReductionKind::Applied { symmetry: Some(ref a), .. } if a.group == "Permutations(Actors)"));
        let (red_out, _, red_distinct) = run_bfs(&reduced);
        assert!(matches!(red_out, Outcome::Ok));
        assert!(red_distinct < plain_distinct, "expected reduction: {red_distinct} < {plain_distinct}");

        // Violated invariant must still find and lift a valid concrete counterexample trace!
        let bad_cfg = "CONSTANT N = 3\nINIT Init\nNEXT Next\nINVARIANT BadInv\nCHECK_DEADLOCK FALSE\n";
        let mut bad_red = load_model("Coexist", tla, bad_cfg);
        let bad_applied = autosym::apply_reductions(&mut bad_red, &ReductionOptions::default()).unwrap();
        assert!(matches!(bad_applied.kind, ReductionKind::Applied { symmetry: Some(_), .. }));
        let (bad_out, trace_len, _) = run_bfs(&bad_red);
        match bad_out {
            Outcome::InvariantViolated(name) => {
                assert_eq!(name, "BadInv");
                assert!(trace_len >= 4, "expected 3 steps from all-idle to all-done, got {trace_len}");
            }
            other => panic!("expected lifted InvariantViolated, got {other:?}"),
        }
    }

    #[test]
    fn c1cs_shaped_temporal_liveness_certifies_reduces_and_lifts_lasso() {
        let tla = r#"---- MODULE MiniC1cs ----
    EXTENDS Integers, FiniteSets
    CONSTANTS N, T, Values, Bottom
    VARIABLES pc, v, dValue, bcastMsg, rcvdMsg
    vars == <<pc, v, dValue, bcastMsg, rcvdMsg>>
    Proc == 1..N
    PMsg == [type: {"Proposed"}, value: Values, sndr: Proc]
    DMsg == [type: {"Decision"}, value: Values, sndr: Proc]
    Msg == PMsg \cup DMsg
    Init ==
      /\ v \in [Proc -> Values]
      /\ pc = [i \in Proc |-> "PROPOSE"]
      /\ dValue = [i \in Proc |-> Bottom]
      /\ bcastMsg = {}
      /\ rcvdMsg = [i \in Proc |-> {}]
    Propose(i) ==
      /\ pc[i] = "PROPOSE"
      /\ pc' = [pc EXCEPT ![i] = "DECIDE"]
      /\ bcastMsg' = bcastMsg \cup {[type |-> "Proposed", value |-> v[i], sndr |-> i]}
      /\ UNCHANGED <<v, dValue, rcvdMsg>>
    Receive(i) ==
      /\ \E m \in Msg : m \in bcastMsg /\ m \notin rcvdMsg[i]
           /\ rcvdMsg' = [rcvdMsg EXCEPT ![i] = rcvdMsg[i] \cup {m}]
      /\ UNCHANGED <<pc, v, dValue, bcastMsg>>
    Core(i) ==
      /\ pc[i] = "DECIDE"
      /\ Cardinality({m \in rcvdMsg[i] : m.type = "Proposed"}) >= N - T
      /\ IF \E tv \in Values : \A m \in rcvdMsg[i] : m.type = "Proposed" => m.value = tv
         THEN /\ dValue' = [dValue EXCEPT ![i] = CHOOSE tv \in Values : Cardinality({m \in rcvdMsg[i] : m.type = "Proposed" /\ m.value = tv}) >= N - T]
              /\ pc' = [pc EXCEPT ![i] = "DONE"]
              /\ UNCHANGED v
         ELSE /\ IF \E tv \in Values : Cardinality({m \in rcvdMsg[i] : m.type = "Proposed" /\ m.value = tv}) >= N - 2 * T
                 THEN /\ v' = [v EXCEPT ![i] = CHOOSE tv \in Values : Cardinality({m \in rcvdMsg[i] : m.type = "Proposed" /\ m.value = tv}) >= N - 2 * T]
                      /\ UNCHANGED dValue
                 ELSE UNCHANGED <<v, dValue>>
              /\ pc' = [pc EXCEPT ![i] = "CALL"]
      /\ UNCHANGED <<bcastMsg, rcvdMsg>>
    Next == \E i \in Proc : Propose(i) \/ Receive(i) \/ Core(i) \/ UNCHANGED vars
    Spec == Init /\ [][Next]_vars /\ WF_vars(\E i \in Proc : Propose(i) \/ Receive(i) \/ Core(i))
    TypeOK ==
      /\ pc \in [Proc -> {"PROPOSE", "DECIDE", "DONE", "CALL"}]
      /\ v \in [Proc -> Values]
      /\ dValue \in [Proc -> {Bottom} \cup Values]
      /\ bcastMsg \in SUBSET Msg
      /\ rcvdMsg \in [Proc -> SUBSET Msg]
    Termination == <>(\A i \in Proc : pc[i] = "DONE" \/ pc[i] = "CALL")
    BadLive == <>(\A i \in Proc : pc[i] = "DONE")
    ====
    "#;
        let ok_cfg =
            "CONSTANTS\n  N = 2\n  T = 0\n  Values = {v1, v2}\n  Bottom = Bottom\nSPECIFICATION Spec\nINVARIANT TypeOK\nPROPERTY Termination\n";
        let plain = load_model("MiniC1cs", tla, ok_cfg);
        let (plain_viol, plain_distinct) = run_with_liveness(&plain);
        assert!(!plain_viol, "Termination should hold");

        let mut sym_only = load_model("MiniC1cs", tla, ok_cfg);
        let sym_applied = autosym::apply_reductions(&mut sym_only, &ReductionOptions { noproject: true, ..Default::default() }).unwrap();
        assert!(matches!(sym_applied.kind, ReductionKind::Applied { symmetry: Some(ref a), .. } if a.group == "Permutations(Proc)"));
        assert!(sym_only.has_certified_temporal_symmetry());
        assert!(sym_only.projection_certificate().unwrap().contains("GeneratedTemporalSymmetry"));
        let (sym_viol, sym_distinct) = run_with_liveness(&sym_only);
        assert!(!sym_viol);
        assert!(sym_distinct < plain_distinct, "expected temporal symmetry reduction: {sym_distinct} < {plain_distinct}");

        let mut reduced = load_model("MiniC1cs", tla, ok_cfg);
        let applied = autosym::apply_reductions(&mut reduced, &ReductionOptions::default()).unwrap();
        assert!(matches!(applied.kind, ReductionKind::Applied { symmetry: Some(ref a), .. } if a.group == "Permutations(Proc)"));
        assert!(reduced.has_certified_temporal_symmetry());
        assert!(reduced.projection_certificate().unwrap().contains("GeneratedMessageCountTemporalSymmetry"));
        let (red_viol, red_distinct) = run_with_liveness(&reduced);
        assert!(!red_viol);
        assert!(red_distinct < sym_distinct, "expected composed temporal reduction: {red_distinct} < {sym_distinct} < {plain_distinct}");

        // Violated liveness property (`BadLive` fails when processes propose v1 and v2 -> enter CALL).
        let bad_cfg =
            "CONSTANTS\n  N = 2\n  T = 0\n  Values = {v1, v2}\n  Bottom = Bottom\nSPECIFICATION Spec\nINVARIANT TypeOK\nPROPERTY BadLive\n";
        let mut bad_red = load_model("MiniC1cs", tla, bad_cfg);
        let bad_applied = autosym::apply_reductions(&mut bad_red, &ReductionOptions::default()).unwrap();
        assert!(matches!(bad_applied.kind, ReductionKind::Applied { symmetry: Some(_), .. }));
        assert!(bad_red.has_certified_temporal_symmetry());
        let (bad_viol, _) = run_with_liveness(&bad_red);
        assert!(bad_viol, "violated temporal property must still report a lasso under temporal symmetry");
    }

    #[test]
    fn cf1s_shaped_safety_and_negative_mutations() {
        let tla = r#"---- MODULE MiniCf1s ----
    EXTENDS Naturals
    CONSTANTS N, F
    VARIABLES nSnt0, nSnt0F, nSnt1F, nFaulty, pc, nRcvd0
    Proc == 1..N
    Init ==
      /\ pc \in [Proc -> {"V0", "V1"}]
      /\ nSnt0 = 0 /\ nSnt0F = 0 /\ nSnt1F = 0 /\ nFaulty = 0
      /\ nRcvd0 = [i \in Proc |-> 0]
    Faulty(i) ==
      /\ nFaulty < F
      /\ pc[i] # "BYZ"
      /\ pc' = [pc EXCEPT ![i] = "BYZ"]
      /\ nFaulty' = nFaulty + 1
      /\ IF pc[i] = "V0" THEN nSnt0F' = nSnt0F + 1 ELSE nSnt0F' = nSnt0F
      /\ IF pc[i] = "V1" THEN nSnt0F' = nSnt1F + 1 ELSE nSnt1F' = nSnt1F
      /\ UNCHANGED <<nSnt0, nRcvd0>>
    Propose(i) ==
      /\ pc[i] = "V0"
      /\ pc' = [pc EXCEPT ![i] = "S0"]
      /\ nSnt0' = nSnt0 + 1
      /\ UNCHANGED <<nSnt0F, nSnt1F, nFaulty, nRcvd0>>
    Receive(i) ==
      /\ nRcvd0[i] < nSnt0 + nSnt0F
      /\ nRcvd0' = [nRcvd0 EXCEPT ![i] = nRcvd0[i] + 1]
      /\ UNCHANGED <<nSnt0, nSnt0F, nSnt1F, nFaulty, pc>>
    Next == \E i \in Proc : Faulty(i) \/ Propose(i) \/ Receive(i) \/ UNCHANGED <<nSnt0, nSnt0F, nSnt1F, nFaulty, pc, nRcvd0>>
    Inv == pc \in [Proc -> {"V0", "V1", "S0", "BYZ"}] /\ nFaulty \in 0..F
    ====
    "#;
        let cfg_f1 = "CONSTANTS N = 3 F = 1\nINIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";
        let plain = load_model("MiniCf1s", tla, cfg_f1);
        let (plain_out, _, plain_distinct) = run_bfs(&plain);
        assert!(matches!(plain_out, Outcome::Ok));

        let mut red = load_model("MiniCf1s", tla, cfg_f1);
        let out = autosym::apply_reductions(&mut red, &ReductionOptions::default()).unwrap();
        assert!(matches!(out.kind, ReductionKind::Applied { symmetry: Some(ref a), .. } if a.group == "Permutations(Proc)"));
        let (red_out, _, red_distinct) = run_bfs(&red);
        assert!(matches!(red_out, Outcome::Ok));
        assert!(red_distinct < plain_distinct, "expected reduction: {red_distinct} < {plain_distinct}");

        // F = 2: unassigned primed variable branch is reachable -> certification MUST refuse.
        let cfg_f2 = "CONSTANTS N = 3 F = 2\nINIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";
        let mut m_f2 = load_model("MiniCf1s", tla, cfg_f2);
        let out_f2 = autosym::apply_reductions(&mut m_f2, &ReductionOptions::default()).unwrap();
        assert!(matches!(out_f2.kind, ReductionKind::Applied { symmetry: None, .. }));

        // Asymmetric mutations (`i < j`, `nSnt0 = i`, `(i % N) + 1`, `i - 1`) must NOT apply symmetry.
        let broken_specs = [
            r#"---- MODULE BadOrd ----
    EXTENDS Naturals
    CONSTANT N
    VARIABLE pc
    Proc == 1..N
    Init == pc = [i \in Proc |-> 0]
    Next == \E i, j \in Proc : i < j /\ pc[i] = 0 /\ pc' = [pc EXCEPT ![i] = 1]
    ====
    "#,
            r#"---- MODULE BadMix ----
    EXTENDS Naturals
    CONSTANT N
    VARIABLES pc, cnt
    Proc == 1..N
    Init == pc = [i \in Proc |-> 0] /\ cnt = 0
    Next == \E i \in Proc : pc[i] = 0 /\ cnt' = i /\ UNCHANGED pc
    ====
    "#,
            r#"---- MODULE BadArith ----
    EXTENDS Naturals
    CONSTANT N
    VARIABLE pc
    Proc == 1..N
    Init == pc = [i \in Proc |-> 0]
    Next == \E i \in Proc : pc[i] = 0 /\ pc' = [pc EXCEPT ![(i % N) + 1] = 1]
    ====
    "#,
        ];
        for (idx, bad) in broken_specs.iter().enumerate() {
            let mod_name = match idx {
                0 => "BadOrd",
                1 => "BadMix",
                _ => "BadArith",
            };
            let mut bm = load_model(mod_name, bad, "CONSTANT N = 3\nINIT Init\nNEXT Next\n");
            let bout = autosym::apply_reductions(&mut bm, &ReductionOptions::default()).unwrap();
            assert!(
                matches!(bout.kind, ReductionKind::Applied { symmetry: None, .. }),
                "asymmetric spec {mod_name} must not apply symmetry: {:?}",
                bout.kind
            );
        }
    }

    #[test]
    fn autosym_discovers_def_kind_fn_constant_over_int_domain() {
        let tla = r#"---- MODULE ConstFnIntDom ----
    EXTENDS Naturals
    CONSTANT N
    VARIABLES pc, msg
    Proc == 1..N
    InitPc[p \in Proc] == "idle"
    InitMsg[p \in Proc] == [sndr |-> p, step |-> 0]
    Init == pc = InitPc /\ msg = InitMsg
    Next ==
      \E p \in Proc :
        /\ pc[p] = "idle"
        /\ pc' = [pc EXCEPT ![p] = "done"]
        /\ msg' = [msg EXCEPT ![p] = [sndr |-> p, step |-> 1]]
    Inv == \A p \in Proc : msg[p].sndr = p /\ msg[p].step \in {0, 1}
    ====
    "#;
        let cfg = "CONSTANT N = 3\nINIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";
        let plain = load_model("ConstFnIntDom", tla, cfg);
        let analysis = autosym::analyze(&plain);
        assert_eq!(analysis.group_text(), "Permutations(Proc)", "DefKind::Fn constant defs over Proc must preserve IntKey shape");
        let (plain_out, _, plain_distinct) = run_bfs(&plain);
        assert!(matches!(plain_out, Outcome::Ok));
        assert_eq!(plain_distinct, 8);

        let mut red = load_model("ConstFnIntDom", tla, cfg);
        let out = autosym::apply_reductions(&mut red, &ReductionOptions::default()).unwrap();
        assert!(
            matches!(out.kind, ReductionKind::Applied { symmetry: Some(ref a), .. } if a.group == "Permutations(Proc)"),
            "expected certified Permutations(Proc), got {:?}",
            out.kind
        );
        let (red_out, _, red_distinct) = run_bfs(&red);
        assert!(matches!(red_out, Outcome::Ok));
        assert_eq!(red_distinct, 4, "2^3 states quotiented by S_3 must have 4 orbits");
    }
}
