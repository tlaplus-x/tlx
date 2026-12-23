//! Streaming `SUBSET S` and `kSubset(k, S)` quantifier bounds in actions
//! across `-interp`, default mode, `-tlc`, `-compile` (C, JIT, IR closure,
//! `TLX_PRERUN=0`, default prerun), and `TLX_PARANOID=1`.
//!
//! Covers eager power-set materialization in mixed-mode C/JIT (`h->elems`),
//! batch buffering in the IR closure executor, duplicate-transition spinning
//! in pre-run BFS, large powerset closure shapes, and empty-set cardinality
//! narrowing for typed powerset loops.

use std::time::{Duration, Instant};

use tlx_testkit::cli::counts;

const TIMEOUT: Duration = Duration::from_secs(30);

type Mode = (&'static str, bool, &'static [&'static str], &'static [(&'static str, &'static str)]);

/// Execution modes exercised for every streaming powerset variant:
/// `(label, default_tier, cli_args, env_vars)`.
const MODES: [Mode; 9] = [
    ("interp", true, &["-interp"], &[]),
    ("default", true, &[], &[]),
    ("tlc", false, &["-compile"], &[]),
    ("compile-prerun0", true, &["-compile"], &[("TLX_PRERUN", "0")]),
    ("compile-default-prerun", true, &["-compile"], &[("TLX_PRERUN_REUSE", "0")]),
    ("compile-c", true, &["-compile"], &[("TLX_PRERUN_REUSE", "0"), ("TLX_JIT", "0"), ("TLX_NATIVE_SYNC", "1")]),
    ("compile-jit", true, &["-compile"], &[("TLX_PRERUN_REUSE", "0"), ("TLX_JIT", "only"), ("TLX_JIT_VERIFY", "1")]),
    ("compile-ir", true, &["-compile"], &[("TLX_PRERUN_REUSE", "0"), ("TLX_NO_NATIVE", "1")]),
    ("compile-paranoid", true, &["-compile"], &[("TLX_PRERUN_REUSE", "0"), ("TLX_PARANOID", "1")]),
];

/// Run `spec` / `cfg` across execution modes, asserting expected exit code,
/// required output substring, and bounded wall time.
///
/// When `include_paranoid` is `false`, `TLX_PARANOID=1` modes are omitted:
/// paranoid mode disables `exists_subset` narrowing as an unpruned reference
/// oracle (`CODE-19`), so guarded `2^27` powersets intentionally fall back to
/// exhaustive `SUBSET` enumeration. Paranoid parity for guarded powerset
/// narrowing is covered by `variant3_subset_if_20_empty_guard_violates_inv`,
/// `PerturbMultiTupleErr`, and `small_inline_subset_matches_tlc_counts_across_all_modes`.
fn check_modes(name: &str, spec: &str, cfg: &str, expected_code: i32, expected_substr: &str, include_paranoid: bool) {
    let dir = tlx_testkit::TempDir::with_spec(name, spec, cfg);
    let tla = format!("{name}.tla");
    let cfg_file = format!("{name}.cfg");
    let extra_paranoid_ir: Mode =
        ("compile-paranoid-ir", true, &["-compile"], &[("TLX_PRERUN_REUSE", "0"), ("TLX_NO_NATIVE", "1"), ("TLX_PARANOID", "1")]);
    let modes = MODES
        .iter()
        .chain(include_paranoid.then_some(&extra_paranoid_ir))
        .filter(|&&(label, _, _, _)| include_paranoid || label != "compile-paranoid");
    for &(label, default_tier, args, envs) in modes {
        let mut cmd = if default_tier { tlx_testkit::tlx_default!() } else { tlx_testkit::tlx!() };
        cmd.check(&tla).cfg(&cfg_file).args(["-workers", "1"]).args(args).dir(&dir).envs(envs.iter().copied()).timeout(TIMEOUT);
        let t0 = Instant::now();
        let out = cmd.run();
        let elapsed = t0.elapsed();
        let text = out.text();
        assert_eq!(out.code, expected_code, "{name} ({label}, {elapsed:?}): unexpected exit code\n{text}");
        if !expected_substr.is_empty() {
            assert!(text.contains(expected_substr), "{name} ({label}, {elapsed:?}): missing {expected_substr:?}\n{text}");
        }
    }
}

/// Run `spec` / `cfg` across all `MODES` (plus paranoid IR).
fn check_all_modes(name: &str, spec: &str, cfg: &str, expected_code: i32, expected_substr: &str) {
    check_modes(name, spec, cfg, expected_code, expected_substr, true);
}

/// Run `spec` / `cfg` across all non-paranoid modes (for guarded `2^27`
/// powerset narrowing tests where unpruned paranoid reference enumeration is
/// intentionally exponential).
fn check_non_paranoid_modes(name: &str, spec: &str, cfg: &str, expected_code: i32, expected_substr: &str) {
    check_modes(name, spec, cfg, expected_code, expected_substr, false);
}

const CFG_INV: &str = "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";

#[test]
fn variant1_subset_if_empty_guard_violates_inv() {
    let spec = r#"---- MODULE Variant1 ----
EXTENDS Naturals
VARIABLE x
Init == x = TRUE
Next == \E s \in SUBSET (IF x THEN 1..27 ELSE {}) : s = {} /\ x' = FALSE
Inv == x
====
"#;
    check_non_paranoid_modes("Variant1", spec, CFG_INV, 12, "Invariant Inv is violated");
}

#[test]
fn variant2_subset_if_empty_guard_completes_two_states() {
    let spec = r#"---- MODULE Variant2 ----
EXTENDS Naturals
VARIABLE x
Init == x = TRUE
Next == \E s \in SUBSET (IF x THEN 1..27 ELSE {}) : s = {} /\ x' = FALSE
Inv == TRUE
====
"#;
    check_non_paranoid_modes("Variant2", spec, CFG_INV, 0, "2 distinct states found");
}

#[test]
fn variant3_subset_if_20_empty_guard_violates_inv() {
    let spec = r#"---- MODULE Variant3 ----
EXTENDS Naturals
VARIABLE x
Init == x = TRUE
Next == \E s \in SUBSET (IF x THEN 1..20 ELSE {}) : s = {} /\ x' = FALSE
Inv == x
====
"#;
    check_all_modes("Variant3", spec, CFG_INV, 12, "Invariant Inv is violated");
}

#[test]
fn variant4_subset_if_unguarded_stops_on_first_successor() {
    let spec = r#"---- MODULE Variant4 ----
EXTENDS Naturals
VARIABLE x
Init == x = TRUE
Next == \E s \in SUBSET (IF x THEN 1..27 ELSE {}) : x' = FALSE
Inv == x
====
"#;
    check_all_modes("Variant4", spec, CFG_INV, 12, "Invariant Inv is violated");
}

#[test]
fn variant5_assign_before_subset_exists_violates_inv() {
    let spec = r#"---- MODULE Variant5 ----
EXTENDS Naturals
VARIABLE x
Init == x = TRUE
Next == x' = FALSE /\ \E s \in SUBSET (IF x THEN 1..27 ELSE {}) : s = {}
Inv == x
====
"#;
    check_all_modes("Variant5", spec, CFG_INV, 12, "Invariant Inv is violated");
}

#[test]
fn syntactic_perturbations_empty_equality_subset_zero_based_and_helper() {
    // Reversed empty-set equality `{} = s`, zero-based `0..26`, completing 2 states.
    let rev_eq = r#"---- MODULE PerturbRevEq ----
EXTENDS Naturals
VARIABLE x
Init == x = TRUE
Next == \E s \in SUBSET (IF x THEN 0..26 ELSE {}) : {} = s /\ x' = FALSE
Inv == TRUE
====
"#;
    check_non_paranoid_modes("PerturbRevEq", rev_eq, CFG_INV, 0, "2 distinct states found");

    // Subset spelling `s \subseteq {}`, completing 2 states.
    let subset_empty = r#"---- MODULE PerturbSubsetEmpty ----
EXTENDS Naturals
VARIABLE x
Init == x = TRUE
Next == \E s \in SUBSET (IF x THEN 1..27 ELSE {}) : s \subseteq {} /\ x' = FALSE
Inv == TRUE
====
"#;
    check_non_paranoid_modes("PerturbSubsetEmpty", subset_empty, CFG_INV, 0, "2 distinct states found");

    // Helper operator `IsEmpty(t) == {} = t`.
    let helper_empty = r#"---- MODULE PerturbHelperEmpty ----
EXTENDS Naturals
VARIABLE x
IsEmpty(t) == {} = t
Init == x = TRUE
Next == \E s \in SUBSET (IF x THEN 1..27 ELSE {}) : IsEmpty(s) /\ x' = FALSE
Inv == TRUE
====
"#;
    check_non_paranoid_modes("PerturbHelperEmpty", helper_empty, CFG_INV, 0, "2 distinct states found");

    // Negated inequality `~(s # {})` and empty-interval equality `s = 1..0` /
    // `~(1..0 # s)` on boxed powerset completing all 2 states with `Inv == TRUE`.
    for (name, guard) in [
        ("PerturbNegNeq", "~(s # {})"),
        ("PerturbEmptyInterval", "s = 1..0"),
        ("PerturbEmptyIntervalRev", "1..0 = s"),
        ("PerturbNegNeqEmptyInterval", "~(1..0 # s)"),
    ] {
        let spec = format!(
            "---- MODULE {name} ----\n\
             EXTENDS Naturals\n\
             VARIABLE x\n\
             Init == x = TRUE\n\
             Next == \\E s \\in SUBSET (IF x THEN 1..27 ELSE {{}}) : {guard} /\\ x' = FALSE\n\
             Inv == TRUE\n\
             ====\n"
        );
        check_non_paranoid_modes(name, &spec, CFG_INV, 0, "2 distinct states found");
    }
}

#[test]
fn typed_24_element_base_streams_without_buffering_16m_successors() {
    // Encoded 24-element bitset `base`: `subsets_source` lowers `SUBSET base`
    // to `ExprKind::Subsets`. Batch executors (C, JIT, IR) must bail out above
    // `INLINE_STREAM_CAP` instead of buffering all `2^24 = 16,777,216`
    // successors before `Inv == chosen # {}` stops on the first (`{}`) subset.
    let spec = r#"---- MODULE Typed24BaseStream ----
EXTENDS Naturals
VARIABLES base, chosen
Init == base = 1..24 /\ chosen = base
Next == \E s \in SUBSET base : chosen' = s /\ UNCHANGED base
Inv == chosen # {}
====
"#;
    check_all_modes("Typed24BaseStream", spec, CFG_INV, 12, "Invariant Inv is violated");
}

#[test]
fn repeat_universal_disjunction_streams_without_materializing() {
    // Non-assigning universal disjunction over `SUBSET` lowers to
    // `Stmt::Repeat`, which short-circuits at `s = {}` (0 paths) without
    // emitting states or bailing out to `tlx-eval`'s `Vec` of environments.
    let typed_24 = r#"---- MODULE RepeatTyped24 ----
EXTENDS Naturals
VARIABLE base
Init == base = 1..24
Next == (\A s \in SUBSET base : 1 \in s \/ 2 \in s) /\ UNCHANGED base
Inv == base = 1..24
====
"#;
    let dir24 = tlx_testkit::TempDir::with_spec("RepeatTyped24", typed_24, CFG_INV);
    for (label, envs) in [
        ("compile-c", &[("TLX_PRERUN", "1"), ("TLX_PRERUN_REUSE", "0"), ("TLX_JIT", "0"), ("TLX_NATIVE_SYNC", "1")][..]),
        ("compile-jit", &[("TLX_PRERUN", "1"), ("TLX_PRERUN_REUSE", "0"), ("TLX_JIT", "only"), ("TLX_JIT_VERIFY", "1")][..]),
        ("compile-ir", &[("TLX_PRERUN", "1"), ("TLX_PRERUN_REUSE", "0"), ("TLX_NO_NATIVE", "1")][..]),
    ] {
        let mut cmd = tlx_testkit::tlx_default!();
        cmd.check("RepeatTyped24.tla")
            .cfg("RepeatTyped24.cfg")
            .args(["-workers", "1", "-compile"])
            .dir(&dir24)
            .envs(envs.iter().copied())
            .timeout(TIMEOUT);
        let out = cmd.run();
        let text = out.text();
        assert_eq!(out.code, 0, "RepeatTyped24 ({label}):\n{text}");
        assert!(text.contains("1 distinct states found"), "RepeatTyped24 ({label}):\n{text}");
    }

    // Boxed `SUBSET (IF x THEN 1..27 ELSE {})` inside `Stmt::Repeat`: C/JIT
    // decline `h->elems` materialization and route to the streaming IR closure
    // executor, which stops on `{}` at iteration 0 in O(1) memory.
    let boxed_27 = r#"---- MODULE RepeatBoxed27 ----
EXTENDS Naturals
VARIABLE x
Init == x = TRUE
Next == (\A s \in SUBSET (IF x THEN 1..27 ELSE {}) : 1 \in s \/ 2 \in s) /\ x' = FALSE
Inv == x
====
"#;
    let dir27 = tlx_testkit::TempDir::with_spec("RepeatBoxed27", boxed_27, CFG_INV);
    for (label, envs) in [
        ("compile-c", &[("TLX_PRERUN", "0"), ("TLX_JIT", "0"), ("TLX_NATIVE_SYNC", "1")][..]),
        ("compile-jit", &[("TLX_PRERUN", "0"), ("TLX_JIT", "only"), ("TLX_JIT_VERIFY", "1")][..]),
        ("compile-ir", &[("TLX_PRERUN", "0"), ("TLX_NO_NATIVE", "1")][..]),
    ] {
        let mut cmd = tlx_testkit::tlx_default!();
        cmd.check("RepeatBoxed27.tla")
            .cfg("RepeatBoxed27.cfg")
            .args(["-workers", "1", "-compile"])
            .dir(&dir27)
            .envs(envs.iter().copied())
            .timeout(TIMEOUT);
        let out = cmd.run();
        let text = out.text();
        assert_eq!(out.code, 0, "RepeatBoxed27 ({label}):\n{text}");
        assert!(text.contains("1 distinct states found"), "RepeatBoxed27 ({label}):\n{text}");
    }
}

#[test]
fn syntactic_perturbations_multi_binder_direct_powerset_ksubset_and_enabled() {
    // Multi-binder with zero-based range and reversed equality: stops on first
    // `(k = 1, s = {})` successor without materializing `2^27` subsets.
    let multi = r#"---- MODULE PerturbMultiBinder ----
EXTENDS Naturals
VARIABLE x
Init == x = TRUE
Next == \E k \in {1, 2}, s \in SUBSET (IF x THEN 0..26 ELSE {}) : {} = s /\ x' = FALSE
Inv == x
====
"#;
    check_non_paranoid_modes("PerturbMultiBinder", multi, CFG_INV, 12, "Invariant Inv is violated");

    // Multi-binder where `k` is observed (`y'`), completing all 3 states
    // in both binder orders (`k` first and `s` first).
    let multi_used = r#"---- MODULE PerturbMultiBinderUsed ----
EXTENDS Naturals
VARIABLES x, y
Init == x = TRUE /\ y = 0
Next == \E k \in {1, 2}, s \in SUBSET (IF x THEN 0..26 ELSE {}) : {} = s /\ y' = (IF y = 0 THEN k ELSE y) /\ x' = FALSE
Inv == x \in BOOLEAN /\ y \in {0, 1, 2}
====
"#;
    check_non_paranoid_modes("PerturbMultiBinderUsed", multi_used, CFG_INV, 0, "3 distinct states found");

    let multi_rev = r#"---- MODULE PerturbMultiBinderRev ----
EXTENDS Naturals
VARIABLES x, y
Init == x = TRUE /\ y = 0
Next == \E s \in SUBSET (IF x THEN 0..26 ELSE {}), k \in {1, 2} : {} = s /\ y' = (IF y = 0 THEN k ELSE y) /\ x' = FALSE
Inv == x \in BOOLEAN /\ y \in {0, 1, 2}
====
"#;
    check_non_paranoid_modes("PerturbMultiBinderRev", multi_rev, CFG_INV, 0, "3 distinct states found");

    // Negative control: inner tuple-binder shape mismatch must not be hidden
    // by outer powerset pruning even when the body's empty/nonempty guards are
    // contradictory.
    let tuple_err = r#"---- MODULE PerturbMultiTupleErr ----
EXTENDS Naturals
VARIABLE x
Init == x = TRUE
Next == \E <<a, b>> \in {1}, s \in SUBSET (1..4) : s = {} /\ s # {} /\ x' = FALSE
Inv == x \in BOOLEAN
====
"#;
    check_all_modes("PerturbMultiTupleErr", tuple_err, CFG_INV, 75, "");

    // Typed direct powerset `SUBSET (1..27)` (without `IF`, so `1..27` has
    // `Shape::Set`) with both violation and full 2-state completion.
    let direct_viol = r#"---- MODULE PerturbDirect27Viol ----
EXTENDS Naturals
VARIABLE x
Init == x = TRUE
Next == \E s \in SUBSET (1..27) : s = {} /\ x' = FALSE
Inv == x
====
"#;
    check_non_paranoid_modes("PerturbDirect27Viol", direct_viol, CFG_INV, 12, "Invariant Inv is violated");

    let direct_ok = r#"---- MODULE PerturbDirect27Ok ----
EXTENDS Naturals
VARIABLE x
Init == x = TRUE
Next == \E s \in SUBSET (1..27) : s \subseteq {} /\ x' = FALSE
Inv == x \in BOOLEAN
====
"#;
    check_non_paranoid_modes("PerturbDirect27Ok", direct_ok, CFG_INV, 0, "2 distinct states found");

    // Typed direct powerset within the 24-element native `Subsets` bitset cap
    // (`1..20`) narrowed to `max_card = 0` by `binder_narrow` (`{} = s`).
    // Runs natively in C/JIT/IR in 1 step; exclude `TLX_PARANOID=1` because
    // paranoid reference mode disables `exists_subset` on `2^20`.
    let direct20 = r#"---- MODULE PerturbDirect20 ----
EXTENDS Naturals
VARIABLE x
Init == x = TRUE
Next == \E s \in SUBSET (1..20) : {} = s /\ x' = FALSE
Inv == x \in BOOLEAN
====
"#;
    check_non_paranoid_modes("PerturbDirect20", direct20, CFG_INV, 0, "2 distinct states found");

    // `kSubset(13, ...)` (`C(27, 13) = 20,058,300` subsets): streams lazily and
    // stops on the first 13-subset witness.
    let ksub = r#"---- MODULE PerturbKSubset ----
EXTENDS Naturals, FiniteSetsExt
VARIABLE x
Init == x = TRUE
Next == \E s \in kSubset(13, IF x THEN 1..27 ELSE {}) : x' = FALSE
Inv == x
====
"#;
    check_all_modes("PerturbKSubset", ksub, CFG_INV, 12, "Invariant Inv is violated");

    // `ENABLED (\E s \in SUBSET (1..27) : x' = FALSE)` in both `Inv` and `Next`.
    let enabled = r#"---- MODULE PerturbEnabled ----
EXTENDS Naturals
VARIABLE x
Init == x = TRUE
Next == ENABLED (\E s \in SUBSET (1..27) : x' = FALSE) /\ x' = FALSE
Inv == ENABLED (\E s \in SUBSET (1..27) : x' = FALSE)
====
"#;
    check_all_modes("PerturbEnabled", enabled, CFG_INV, 0, "2 distinct states found");
}

#[test]
fn small_inline_subset_matches_tlc_counts_across_all_modes() {
    // Within `INLINE_STREAM_CAP` (`2^4 = 16 <= 256`): runs inline in mixed C/JIT
    // and IR closure while matching `-interp` / `-tlc` state counts exactly.
    let spec = r#"---- MODULE SmallInlineSubset ----
EXTENDS Naturals, FiniteSets
VARIABLE x
Init == x = {}
Next == \E s \in SUBSET (IF x = {} THEN 1..4 ELSE {1, 2}) : x' = s
Inv == Cardinality(x) <= 4
====
"#;
    let dir = tlx_testkit::TempDir::with_spec("SmallInlineSubset", spec, CFG_INV);
    let mut base_cmd = tlx_testkit::tlx!();
    base_cmd.check("SmallInlineSubset.tla").cfg("SmallInlineSubset.cfg").args(["-workers", "1"]).dir(&dir).timeout(TIMEOUT);
    let base_out = base_cmd.run();
    assert_eq!(base_out.code, 0, "{}", base_out.text());
    let base_text = base_out.text();
    let expected = counts(&base_text);

    for &(label, default_tier, args, envs) in &MODES {
        let mut cmd = if default_tier { tlx_testkit::tlx_default!() } else { tlx_testkit::tlx!() };
        cmd.check("SmallInlineSubset.tla")
            .cfg("SmallInlineSubset.cfg")
            .args(["-workers", "1"])
            .args(args)
            .dir(&dir)
            .envs(envs.iter().copied())
            .timeout(TIMEOUT);
        let out = cmd.run();
        let text = out.text();
        assert_eq!(out.code, 0, "SmallInlineSubset ({label}):\n{text}");
        assert_eq!(counts(&text), expected, "SmallInlineSubset ({label}) counts mismatch:\n{text}");
    }
}
