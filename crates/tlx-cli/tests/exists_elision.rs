//! Default-mode existential-binder elision must stay exact in the compiled
//! and interpreter tiers: a dropped binder may not remove an effectful body
//! evaluation, may not hide a later domain's error behind an earlier empty
//! domain, and may not enumerate an unused streamed powerset.

use std::path::Path;
use std::time::Duration;

use tlx_testkit::cli::counts;

/// The body updates a TLC register: each binding must still run it, or the
/// generated successor set changes and `Inv` is no longer violated.
const EFFECTS: &str = r#"---- MODULE Effects ----
EXTENDS Integers, TLC
VARIABLES x
ASSUME TLCSet(1, 0)
Init == x = 0
Next == \E unused \in {1, 2} : /\ x = 0 /\ TLCSet(1, TLCGet(1)+1) /\ x' = TLCGet(1)
Inv == x < 2
====
"#;

/// The existential body is effect-free but the pending conjunct updates the
/// register: the continuation is evaluated once per binding, so elision would
/// drop one update and stop violating `Inv`.
const PENDING: &str = r#"---- MODULE Pending ----
EXTENDS Integers, TLC
VARIABLES x, y
ASSUME TLCSet(1, 0)
Init == x = 0 /\ y = 0
Next == (\E unused \in {1, 2} : x' = 0) /\ TLCSet(1, TLCGet(1)+1) /\ y' = TLCGet(1)
Inv == y < 2
====
"#;

/// A `LET` *function* captures the existential binder in its body: the use
/// check must inspect `DefKind::Fn` bodies, not only operator bodies. At the
/// action root (split) and behind a guard (runtime/lowering).
const LET_CAPTURE: &str = r#"---- MODULE LetCapture ----
EXTENDS Integers
VARIABLES x
Init == x = 0
Next == \E v \in {1, 2} : LET F[i \in 1..1] == v IN x' = F[1]
Safe == x < 2
====
"#;

const LET_CAPTURE_GUARDED: &str = r#"---- MODULE LetCaptureGuarded ----
EXTENDS Integers
VARIABLES x
Init == x = 0
Next == x = 0 /\ (\E v \in {1, 2} : LET F[i \in 1..v] == i * v IN x' = F[v])
Safe == x < 2
====
"#;

/// Building the image of an 11-element subset pushes past `-maxSetSize 10`;
/// the compiled image lower bound must not skip that subset.
const IMAGE_GROWTH: &str = r#"---- MODULE ImageGrowth ----
EXTENDS Integers, FiniteSets
VARIABLES x, base
Init == x = 0 /\ base = 1..11
Next ==
  \E E \in SUBSET base :
    /\ Cardinality({0 : b \in E}) >= 12
    /\ x' = E
    /\ base' = base
====
"#;

/// The unused domain updates a TLC register: probing it on a discarded path
/// would change how many times the effect runs relative to plain splitting.
const DOMAIN_EFFECT: &str = r#"---- MODULE DomainEffect ----
EXTENDS Integers, TLC
VARIABLES x
ASSUME TLCSet(1, 0)
Dom == IF TLCSet(1, TLCGet(1)+1) THEN {1, 2} ELSE {}
Init == x = 0
Next == \E unused \in Dom : x' = 0
====
"#;

/// The configured operator call is effectful: each of the four bindings must
/// still run it, or the invariant violation disappears.
const CONFIGURED_EFFECT: &str = r#"---- MODULE ConfiguredEffect ----
EXTENDS Integers, TLC
CONSTANT Op(_)
VARIABLE x
ASSUME TLCSet(1, 0)
Bump(v) == /\ TLCSet(1, TLCGet(1) + v)
           /\ x' = TLCGet(1)
Init == x = 0
Next == /\ x = 0
        /\ \E unused \in {1,2} : Op(1)
Inv == x < 2
====
"#;

const CONFIGURED_EFFECT_CFG: &str = "CONSTANT Op <- Bump\nINIT Init\nNEXT Next\nINVARIANT Inv\n";

/// The tuple binder's element check must run even when the sibling subset
/// binder's cardinality range is empty.
const PRUNED_SIBLING: &str = r#"---- MODULE PrunedSibling ----
EXTENDS Integers, FiniteSets
VARIABLE s
Init == s = {1,2,3}
Next == /\ s # {}
        /\ \E <<a,b>> \in {1}, E \in SUBSET s : /\ Cardinality(E) >= 4
                                                  /\ s' = E
====
"#;

/// A lazy filtered domain raises on its second element. Elision validation
/// must not stop at the first element: at the action root (split), behind a
/// guard (runtime/lowering), and over a streamed `SUBSET` of the same filter.
const LATER_ELEMENT_ERROR: &str = r#"---- MODULE LaterElementError ----
EXTENDS Integers, FiniteSets
VARIABLES x, s
Init == x = 0 /\ s = {1, 2}
Filtered == {y \in s : IF y = 1 THEN TRUE ELSE 1 \div 0 = 0}
Root == \E unused \in Filtered : x = 1
Guarded == x = 0 /\ (\E unused \in Filtered : x = 1)
Streamed == \E unused \in SUBSET Filtered : x = 1
Next == Root
====
"#;

/// The elided binder's interval domain is empty (`x = 0`): elision must not
/// let the body run once and fabricate the `x = 1` invariant violation.
const EMPTY_ELIDED_DOMAIN: &str = r#"---- MODULE EmptyElided ----
EXTENDS Integers
VARIABLE x
Init == x = 0
Next == x = 0 /\ (\E unused \in 1..x : x' = 1)
Safe == x = 0
====
"#;

/// The powerset is behind a named definition, so only the lowered iteration
/// source reveals the stream: the empty sibling must stop the action without
/// an exhaustive validation of `SUBSET (1..30)`.
const ALIASED_POWERSET: &str = r#"---- MODULE AliasedPowerset ----
EXTENDS Integers
VARIABLE x
Init == x = 0
Powers == SUBSET (1..30)
Next == x = 0 /\ (\E unused \in Powers, y \in 1..x : x' = y)
====
"#;

/// The unused prefix mixes a domain that is not statically finite (state
/// variable `S`) with a static one: the whole prefix keeps one decision in
/// both tiers, so the generated multiset matches.
const MIXED_PREFIX: &str = r#"---- MODULE MixedPrefix ----
EXTENDS Integers
VARIABLES S
Init == S = {1, 2}
Next == \E i \in S, j \in {1, 2} : UNCHANGED S
====
"#;

/// The retained `SUBSET S` suffix must not veto dropping the earlier unused
/// `i`: only dropped slots count for the stream veto.
const KEPT_STREAM: &str = r#"---- MODULE KeptStream ----
EXTENDS Integers
VARIABLE S
Init == S = {1, 2}
Next == S # {} /\ (\E i \in {1, 2}, y \in SUBSET S : y = S /\ UNCHANGED S)
====
"#;

/// Ten ordinary additions are pure: ordinary child edges must not consume the
/// compiler's effect-expansion budget.
const DEEP_EXPR: &str = r#"---- MODULE DeepExpr ----
EXTENDS Integers
VARIABLE x
Init == x = 0
Next == x = 0 /\ (\E i \in {1,2} : (x + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 = 10) /\ UNCHANGED x)
====
"#;

/// Nine nested pure `LET … IN` guards must not consume the interpreter's
/// effect-expansion budget on the `IN` edge (the compiler preserves it).
const NESTED_LET: &str = r#"---- MODULE NestedLet ----
EXTENDS Integers
VARIABLE x
Init == x = 0
Next == x = 0 /\ (\E i \in {1,2} : (LET K0 == 0 IN LET K1 == 1 IN LET K2 == 2 IN LET K3 == 3 IN LET K4 == 4 IN LET K5 == 5 IN LET K6 == 6 IN LET K7 == 7 IN LET K8 == 8 IN x = 0) /\ UNCHANGED x)
====
"#;

/// The first domain is empty; the second one raises. `binding_slots`
/// evaluates every domain before deciding the product is empty.
const EMPTY_DOMAIN: &str = r#"---- MODULE EmptyDomain ----
EXTENDS Integers
VARIABLES x
Init == x = 0
Next == x = 0 /\ (\E unused \in (1..x), y \in {1 \div x} : x' = y)
====
"#;

/// An unused streamed powerset with an empty product: probing the first
/// subset is O(|base|), a full validation would be 2^30.
const BIG_PRODUCT: &str = r#"---- MODULE BigProduct ----
EXTENDS Integers, FiniteSets
VARIABLES x
Init == x = 0
Next == \E unused \in SUBSET (1..30), y \in {} : x' = y
====
"#;

const CFG: &str = "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";
const LET_CFG: &str = "INIT Init\nNEXT Next\nINVARIANT Safe\nCHECK_DEADLOCK FALSE\n";
const EMPTY_CFG: &str = "INIT Init\nNEXT Next\nINVARIANT Safe\nCHECK_DEADLOCK FALSE\n";
const PLAIN_CFG: &str = "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n";

fn run(dir: &Path, spec: &str, cfg: &str, args: &[&str], timeout: Duration) -> (i32, String) {
    let mut cmd = tlx_testkit::tlx_default!();
    cmd.args(["check", spec, "-config", cfg]).args(args).dir(dir).timeout(timeout);
    let out = cmd.run();
    (out.code, out.text())
}

const MODES: [&[&str]; 4] = [&["-interp"], &["-compile"], &["-interp", "-tlc"], &["-compile", "-tlc"]];

#[test]
fn an_effectful_body_is_evaluated_once_per_binding() {
    let dir = tlx_testkit::TempDir::with_spec("exists-effects", EFFECTS, CFG);
    for args in MODES {
        let (code, text) = run(dir.path(), "Effects.tla", "Effects.cfg", args, Duration::from_secs(30));
        assert_eq!(code, 12, "{args:?}:\n{text}");
        assert!(text.contains("Invariant Inv is violated."), "{args:?}:\n{text}");
        assert!(counts(&text).iter().any(|l| l.starts_with("3 states generated, 3 distinct states found")), "{args:?}:\n{text}");
    }
}

#[test]
fn an_effectful_pending_conjunct_is_evaluated_once_per_binding() {
    let dir = tlx_testkit::TempDir::with_spec("exists-pending", PENDING, CFG);
    for args in MODES {
        let (code, text) = run(dir.path(), "Pending.tla", "Pending.cfg", args, Duration::from_secs(30));
        assert_eq!(code, 12, "{args:?}:\n{text}");
        assert!(text.contains("Invariant Inv is violated."), "{args:?}:\n{text}");
    }
}

#[test]
fn a_later_domain_error_survives_an_empty_first_domain() {
    let dir = tlx_testkit::TempDir::with_spec("exists-empty-domain", EMPTY_DOMAIN, PLAIN_CFG);
    for args in MODES {
        let (code, text) = run(dir.path(), "EmptyDomain.tla", "EmptyDomain.cfg", args, Duration::from_secs(30));
        assert_ne!(code, 0, "{args:?}:\n{text}");
        assert!(text.contains("The second argument of \\div is 0."), "{args:?}:\n{text}");
    }
}

#[test]
fn a_let_function_capture_is_not_dropped() {
    for (tag, name, spec) in [("let-capture", "LetCapture", LET_CAPTURE), ("let-capture-guarded", "LetCaptureGuarded", LET_CAPTURE_GUARDED)]
    {
        let dir = tlx_testkit::TempDir::with_spec(tag, spec, LET_CFG);
        for args in MODES {
            let (code, text) = run(dir.path(), &format!("{name}.tla"), &format!("{name}.cfg"), args, Duration::from_secs(30));
            assert_eq!(code, 12, "{name} {args:?}:\n{text}");
            assert!(text.contains("Invariant Safe is violated."), "{name} {args:?}:\n{text}");
            assert!(!text.contains("unbound local"), "{name} {args:?}:\n{text}");
        }
    }
}

#[test]
fn an_image_bound_keeps_the_set_construction_error() {
    let dir = tlx_testkit::TempDir::with_spec("image-growth", IMAGE_GROWTH, PLAIN_CFG);
    for args in MODES {
        let mut args = args.to_vec();
        args.extend(["-maxSetSize", "10"]);
        let (code, text) = run(dir.path(), "ImageGrowth.tla", "ImageGrowth.cfg", &args, Duration::from_secs(30));
        assert_ne!(code, 0, "{args:?}:\n{text}");
        assert!(text.contains("too many elements"), "{args:?}:\n{text}");
    }
}

#[test]
fn an_effectful_split_domain_is_not_probed() {
    let dir = tlx_testkit::TempDir::with_spec("domain-effect", DOMAIN_EFFECT, PLAIN_CFG);
    let mut seen: Option<Vec<String>> = None;
    for args in MODES {
        let (code, text) = run(dir.path(), "DomainEffect.tla", "DomainEffect.cfg", args, Duration::from_secs(30));
        assert_eq!(code, 0, "{args:?}:\n{text}");
        assert!(counts(&text).iter().any(|l| l.starts_with("3 states generated, 1 distinct states found")), "{args:?}:\n{text}");
        let got: Vec<String> = counts(&text).into_iter().map(String::from).collect();
        match &seen {
            None => seen = Some(got),
            Some(want) => assert_eq!(&got, want, "default and -tlc must agree, {args:?}:\n{text}"),
        }
    }
}

#[test]
fn a_configured_operator_effect_is_evaluated_once_per_binding() {
    let dir = tlx_testkit::TempDir::with_spec("configured-effect", CONFIGURED_EFFECT, CONFIGURED_EFFECT_CFG);
    for args in MODES {
        let (code, text) = run(dir.path(), "ConfiguredEffect.tla", "ConfiguredEffect.cfg", args, Duration::from_secs(30));
        assert_eq!(code, 12, "{args:?}:\n{text}");
        assert!(text.contains("Invariant Inv is violated."), "{args:?}:\n{text}");
        assert!(counts(&text).iter().any(|l| l.starts_with("3 states generated, 3 distinct states found")), "{args:?}:\n{text}");
    }
}

#[test]
fn a_pruned_sibling_keeps_the_tuple_binder_check() {
    let dir = tlx_testkit::TempDir::with_spec("pruned-sibling", PRUNED_SIBLING, PLAIN_CFG);
    for args in MODES {
        let (code, text) = run(dir.path(), "PrunedSibling.tla", "PrunedSibling.cfg", args, Duration::from_secs(30));
        assert_eq!(code, 75, "{args:?}:\n{text}");
        assert!(text.contains("A tuple binder was bound to the non-tuple value 1"), "{args:?}:\n{text}");
    }
}

#[test]
fn a_later_domain_element_error_survives_elision() {
    for action in ["Root", "Guarded", "Streamed"] {
        let spec = LATER_ELEMENT_ERROR.replace("Next == Root", &format!("Next == {action}"));
        let dir = tlx_testkit::TempDir::with_spec(&format!("later-element-{action}"), &spec, PLAIN_CFG);
        for args in MODES {
            let (code, text) = run(dir.path(), "LaterElementError.tla", "LaterElementError.cfg", args, Duration::from_secs(30));
            assert_ne!(code, 0, "{action} {args:?}:\n{text}");
            assert!(text.contains("The second argument of \\div is 0."), "{action} {args:?}:\n{text}");
        }
    }
}

#[test]
fn an_empty_elided_domain_has_no_successors() {
    let dir = tlx_testkit::TempDir::with_spec("empty-elided", EMPTY_ELIDED_DOMAIN, EMPTY_CFG);
    for args in MODES {
        let (code, text) = run(dir.path(), "EmptyElided.tla", "EmptyElided.cfg", args, Duration::from_secs(30));
        assert_eq!(code, 0, "{args:?}:\n{text}");
        assert!(!text.contains("Invariant Safe is violated"), "{args:?}:\n{text}");
        assert!(counts(&text).iter().any(|l| l.starts_with("1 states generated, 1 distinct states found")), "{args:?}:\n{text}");
    }
}

#[test]
fn an_aliased_powerset_does_not_validate_exponentially() {
    let dir = tlx_testkit::TempDir::with_spec("aliased-powerset", ALIASED_POWERSET, PLAIN_CFG);
    for args in MODES {
        let (code, text) = run(dir.path(), "AliasedPowerset.tla", "AliasedPowerset.cfg", args, Duration::from_secs(10));
        assert_eq!(code, 0, "{args:?}:\n{text}");
        assert!(counts(&text).iter().any(|l| l.starts_with("1 states generated, 1 distinct states found")), "{args:?}:\n{text}");
    }
}

#[test]
fn a_mixed_unused_prefix_keeps_one_decision_in_both_tiers() {
    let dir = tlx_testkit::TempDir::with_spec("mixed-prefix", MIXED_PREFIX, PLAIN_CFG);
    let mut want: Option<Vec<String>> = None;
    for args in MODES {
        let (code, text) = run(dir.path(), "MixedPrefix.tla", "MixedPrefix.cfg", args, Duration::from_secs(30));
        assert_eq!(code, 0, "{args:?}:\n{text}");
        assert!(counts(&text).iter().any(|l| l.starts_with("5 states generated, 1 distinct states found")), "{args:?}:\n{text}");
        let got: Vec<String> = counts(&text).into_iter().map(String::from).collect();
        match &want {
            None => want = Some(got),
            Some(w) => assert_eq!(&got, w, "all modes must agree, {args:?}:\n{text}"),
        }
    }
    // The paranoid comparison includes duplicate transitions: the compiled
    // run must not elide a different prefix than the interpreter reference.
    let mut cmd = tlx_testkit::tlx_default!();
    cmd.args(["check", "MixedPrefix.tla", "-config", "MixedPrefix.cfg", "-compile"]).dir(dir.path());
    cmd.env("TLX_PARANOID", "1").timeout(Duration::from_secs(30));
    let out = cmd.run();
    assert_eq!(out.code, 0, "{out_text}", out_text = out.text());
    assert!(!out.text().contains("proved closed against"), "paranoid mismatch:\n{}", out.text());
}

/// The default modes may drop duplicate transitions (and must agree with each
/// other); `-tlc` keeps TLC's duplicates. The paranoid compiled run must match
/// the interpreter's multiset.
fn assert_default_parity(spec: &str, module: &str, default_generated: usize, tlc_generated: usize) {
    let dir = tlx_testkit::TempDir::with_spec(module, spec, PLAIN_CFG);
    let name = module.to_string();
    let want = [default_generated, default_generated, tlc_generated, tlc_generated];
    for (args, generated) in MODES.into_iter().zip(want) {
        let (code, text) = run(dir.path(), &format!("{name}.tla"), &format!("{name}.cfg"), args, Duration::from_secs(30));
        assert_eq!(code, 0, "{name} {args:?}:\n{text}");
        let prefix = format!("{generated} states generated, 1 distinct states found");
        assert!(counts(&text).iter().any(|l| l.starts_with(&prefix)), "{name} {args:?}: expected {prefix}\n{text}");
    }
    let mut cmd = tlx_testkit::tlx_default!();
    cmd.args(["check", &format!("{name}.tla"), "-config", &format!("{name}.cfg"), "-compile"]).dir(dir.path());
    cmd.env("TLX_PARANOID", "1").timeout(Duration::from_secs(30));
    let out = cmd.run();
    assert_eq!(out.code, 0, "{out_text}", out_text = out.text());
    assert!(!out.text().contains("proved closed against"), "{name} paranoid mismatch:\n{}", out.text());
}

#[test]
fn a_retained_streamed_suffix_does_not_veto_the_prefix() {
    assert_default_parity(KEPT_STREAM, "KeptStream", 2, 3);
}

#[test]
fn a_deep_pure_guard_is_not_volatile() {
    assert_default_parity(DEEP_EXPR, "DeepExpr", 2, 3);
}

#[test]
fn a_nested_let_guard_is_pure_in_both_tiers() {
    assert_default_parity(NESTED_LET, "NestedLet", 2, 3);
}

#[test]
fn an_unused_streamed_domain_is_probed_not_enumerated() {
    let dir = tlx_testkit::TempDir::with_spec("exists-big-product", BIG_PRODUCT, PLAIN_CFG);
    for args in MODES {
        let (code, text) = run(dir.path(), "BigProduct.tla", "BigProduct.cfg", args, Duration::from_secs(5));
        assert_eq!(code, 0, "{args:?}:\n{text}");
        assert!(counts(&text).iter().any(|l| l.starts_with("1 states generated, 1 distinct states found")), "{args:?}:\n{text}");
    }
}

/// Guards that assign nothing are lowered to path counts, not enumerated
/// (before a nontrivial rest, or when a recursion exceeds the statement
/// budget): a count must drop the binders the interpreter drops. `y` is in
/// `Inv` so that every mode explores the same states.
fn counted_guard(module: &str, defs: &str, guard: &str) -> String {
    format!(
        "---- MODULE {module} ----\nEXTENDS Integers, TLC\nVARIABLES x, y\n{defs}\nInit == x = 0 /\\ y = 0\n\
         Next == {guard} /\\ x' = (x + 1) % 4 /\\ y' = (y + x) % 5\nInv == x + y < 99\n====\n"
    )
}

#[test]
fn path_counting_drops_the_binders_the_interpreter_drops() {
    let recursive = "RECURSIVE S(_)\nS(n) == IF n = 0 THEN TRUE ELSE \\E j \\in 1..2, k \\in {n, n+1} : k > 0 /\\ S(n-1)";
    // (module, definitions, guard, default-mode count, `-tlc` count)
    let cases = [
        ("CountSingle", "", r"(\E j \in 1..3 : x < 9)", 21, 61),
        ("CountPrefix", "", r"(\E j \in 1..3, i \in 1..(x+1) : i < 3)", 36, 106),
        ("CountPrefixThreeZeroBased", "", r"(\E a \in 0..1, b \in 0..2, i \in 0..x : i < 2)", 36, 211),
        ("CountHelperDomain", "Dom == 0..2", r"(\E j \in Dom : x < 9)", 21, 61),
        ("CountSuffix", "", r"(\E i \in 1..3, j \in 1..2 : i > 0)", 121, 121),
        ("CountNested", "", r"(\E j \in 1..3 : x < 9 \/ y < 9) /\ (\E a \in 1..2, b \in 1..2 : y < 9)", 41, 481),
        ("CountRecursive", recursive, "S(x)", 76, 426),
        // An empty dropped domain leaves no path.
        ("CountEmpty", "", r"(\E j \in 1..x : y < 9)", 1, 1),
        // An effect in the counted conjunct's continuation keeps the binder.
        ("CountEffect", "", r"(\E j \in 1..3 : x < 9) /\ TLCSet(1, 0)", 61, 61),
    ];
    for (module, defs, guard, default, tlc) in cases {
        let dir = tlx_testkit::TempDir::with_spec(
            module,
            &counted_guard(module, defs, guard),
            "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n",
        );
        for (args, generated) in MODES.into_iter().zip([default, default, tlc, tlc]) {
            let (code, text) = run(dir.path(), &format!("{module}.tla"), &format!("{module}.cfg"), args, Duration::from_secs(30));
            assert_eq!(code, 0, "{module} {args:?}:\n{text}");
            let prefix = format!("{generated} states generated, ");
            assert!(counts(&text).iter().any(|l| l.starts_with(&prefix)), "{module} {args:?}: expected {prefix}\n{text}");
        }
        // `TLX_PARANOID=1` disables default-mode binder elision in both tiers
        // to cross-check compiled transitions against the unpruned reference.
        let mut paranoid = tlx_testkit::tlx_default!();
        paranoid
            .args(["check", &format!("{module}.tla"), "-config", &format!("{module}.cfg"), "-compile"])
            .env("TLX_PARANOID", "1")
            .dir(dir.path())
            .timeout(Duration::from_secs(30));
        let out = paranoid.run();
        let text = out.text();
        assert_eq!(out.code, 0, "{module} paranoid:\n{text}");
        let prefix = format!("{tlc} states generated, ");
        assert!(counts(&text).iter().any(|l| l.starts_with(&prefix)), "{module} paranoid: expected {prefix}\n{text}");
    }
}

/// A dropped binder's domain is still validated whole when paths are counted
/// (both multi-binder and single-binder `multi == false` shapes).
#[test]
fn path_counting_keeps_the_domain_error_of_a_dropped_binder() {
    for (module, guard) in
        [("CountErrorMulti", r"(\E j \in {1, 2}, k \in {1, 1 \div x} : y < 9)"), ("CountErrorSingle", r"(\E j \in {1, 1 \div x} : y < 9)")]
    {
        let spec = counted_guard(module, "", guard);
        let dir = tlx_testkit::TempDir::with_spec(module, &spec, "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n");
        for args in MODES {
            let (code, text) = run(dir.path(), &format!("{module}.tla"), &format!("{module}.cfg"), args, Duration::from_secs(30));
            assert_ne!(code, 0, "{module} {args:?}: the division by zero was hidden:\n{text}");
            assert!(text.contains("The second argument of \\div is 0."), "{module} {args:?}:\n{text}");
        }
        let mut paranoid = tlx_testkit::tlx_default!();
        paranoid
            .args(["check", &format!("{module}.tla"), "-config", &format!("{module}.cfg"), "-compile"])
            .env("TLX_PARANOID", "1")
            .dir(dir.path())
            .timeout(Duration::from_secs(30));
        let out = paranoid.run();
        let text = out.text();
        assert_ne!(out.code, 0, "{module} paranoid: the division by zero was hidden:\n{text}");
        assert!(text.contains("The second argument of \\div is 0."), "{module} paranoid:\n{text}");
    }
}
