//! Regression tests for canonical `.cfg` binding, override, arity, and
//! `sym_totality` / `ordered` resolution.

use super::{
    load_spec, model_groups, phase_projection_with_spec, root_call, std_roots, symmetry_certificate, symmetry_certificate_with_spec,
    symmetry_projection_certificate_with_spec, verify_lean, verify_lean_rejects as verify_lean_mutation_rejected_if_available,
};
use tlx_front::cfg::parse_cfg;
use tlx_sema::{
    hir::VarId,
    optimize::{
        cfg_constants_supported, cfg_constants_supported_with_value_defs, ordered_projection_with_spec,
        subgroup_symmetry_certificate_with_spec_and_layout_with_oracle, symmetry_view_certificate_with_typed_groups,
        threshold_counter_projection_with_spec, CheckSpec, SymGroup, SymSubgroup,
    },
    CfgNameError, CfgSubstError, Program,
};

/// Verify a generated Lean certificate with real `lean` + `#print axioms`
/// (accepting only standard Lean axioms `propext`, `Classical.choice`, `Quot.sound`).
fn verify_lean_if_available(label: &str, cert: &str, expected_theorems: &[&str]) {
    assert!(!cert.contains("defSubstModelHIR"), "{label}: vacuous model HIR window must not be emitted");
    assert!(!cert.contains("def_subst_model_slice"), "{label}: vacuous model slice must not be emitted");
    verify_lean(label, cert, expected_theorems);
}

#[test]
fn sym_totality_applies_anonymous_instance_overrides() {
    let helper = r#"---- MODULE Helper ----
Flag == TRUE
====
"#;
    let main = r#"---- MODULE AnonInstOvr ----
CONSTANT Proc
VARIABLE owner
INSTANCE Helper
BadFlag == FALSE
Init == owner \in Proc
Next == owner' \in Proc /\ Flag
Inv == owner \in Proc
====
"#;
    let prog = load_spec(&[("Helper.tla", helper), ("AnonInstOvr.tla", main)], "AnonInstOvr.tla");

    // Baseline without overrides certifies.
    assert!(
        cert_for(&prog, "CONSTANT Proc = {p1, p2}\nINIT Init\nNEXT Next\nINVARIANT Inv\n", "Inv").is_some(),
        "baseline without override should certify"
    );

    // Value assignment and pure substitution on an anonymous-INSTANCE operator both certify.
    for (label, cfg_src) in [
        ("value", "CONSTANT Proc = {p1, p2}\nCONSTANT Flag = FALSE\nINIT Init\nNEXT Next\nINVARIANT Inv\n"),
        ("subst", "CONSTANT Proc = {p1, p2}\nCONSTANT Flag <- BadFlag\nINIT Init\nNEXT Next\nINVARIANT Inv\n"),
    ] {
        let cert = cert_for(&prog, cfg_src, "Inv").unwrap_or_else(|| panic!("anonymous-INSTANCE {label} override must certify"));
        assert!(cert.contains("def_subst_bindings_match"), "{label}: override obligation missing");
        assert!(cert.contains("certificate_with_overrides"), "{label}: override certificate missing");
    }
}

#[test]
fn sym_totality_rejects_named_instance_override_but_allows_same_named_root_const() {
    let sub = r#"---- MODULE SubMod ----
Flag == TRUE
Proc == {1}
====
"#;
    let main = r#"---- MODULE NamedInstOvr ----
CONSTANT Proc
VARIABLE owner
M == INSTANCE SubMod
BadFlag == FALSE
Init == owner \in Proc
Next == owner' \in Proc /\ M!Flag
Inv == owner \in Proc
====
"#;
    let prog = load_spec(&[("SubMod.tla", sub), ("NamedInstOvr.tla", main)], "NamedInstOvr.tla");

    assert!(
        cert_for(&prog, "CONSTANT Proc = {p1, p2}\nCONSTANT Flag <- BadFlag\nINIT Init\nNEXT Next\nINVARIANT Inv\n", "Inv").is_none(),
        "must reject .cfg subst override of named INSTANCE operator"
    );
    assert!(
        cert_for(&prog, "CONSTANT Proc = {p1, p2}\nINIT Init\nNEXT Next\nINVARIANT Inv\n", "Inv").is_some(),
        "root CONSTANT sharing a name with a named-instance def must still certify"
    );
}

#[test]
fn sym_totality_subst_ignores_let_defs_and_survives_cycles() {
    // 1. A `LET` definition named `Hidden` must never be picked as a `Subst` target.
    let let_spec = r#"---- MODULE LetSubstTarget ----
CONSTANT Proc, N
VARIABLE owner
Init == owner \in Proc
Next == LET Hidden == 1 IN owner' \in Proc /\ N = Hidden
Inv == owner \in Proc
====
"#;
    let prog = load_spec(&[("LetSubstTarget.tla", let_spec)], "LetSubstTarget.tla");
    assert!(
        cert_for(&prog, "CONSTANT Proc = {p1, p2}\nCONSTANT N <- Hidden\nINIT Init\nNEXT Next\nINVARIANT Inv\n", "Inv").is_none(),
        "must not resolve ConstBinding::Subst to a LET definition"
    );

    // 2. Cyclic `CONSTANT C <- Cyc` where `Cyc == C` must not stack overflow.
    let cyc_spec = r#"---- MODULE CycSubst ----
EXTENDS Naturals
CONSTANT Proc, C
VARIABLE f
Cyc == C
Init == f = [p \in Proc |-> 1]
Next == f' = [p \in Proc |-> IF p \in C THEN 1 ELSE 1] /\ 1 \in (1..C)
Inv == \A p \in Proc : f[p] = 1
====
"#;
    let prog = load_spec(&[("CycSubst.tla", cyc_spec)], "CycSubst.tla");
    assert!(
        cert_for(&prog, "CONSTANT Proc = {p1, p2}\nCONSTANT C <- Cyc\nINIT Init\nNEXT Next\nINVARIANT Inv\n", "Inv").is_none(),
        "cyclic ConstInfo::Subst must terminate cleanly and fail closed"
    );
}

#[test]
fn ordered_lift_frames_uses_last_constant_binding() {
    // If `S` is first `{1}` and later overwritten to `{}`, `\A x \in S : UNCHANGED flag`
    // is vacuously TRUE (does NOT constrain `flag'`), so lifting `UNCHANGED flag` out
    // would be unsound.
    let spec = r#"---- MODULE DupConstEmptyFrame ----
EXTENDS Naturals
CONSTANT S
VARIABLES ver, flag
Init == ver = 1 /\ flag = 0
Next == ver' = ver + 1 /\ \A x \in S : (flag' = flag /\ UNCHANGED flag)
Inv == flag = 0
====
"#;
    let prog = load_spec(&[("DupConstEmptyFrame.tla", spec)], "DupConstEmptyFrame.tla");
    let [init, next, inv] = std_roots(&prog);
    let cfg = parse_cfg("CONSTANT S = {1}\nCONSTANT S = {}\nINIT Init\nNEXT Next\nINVARIANT Inv\n").unwrap();
    assert!(
        ordered_projection_with_spec(&prog, &cfg, &init, &next, CheckSpec::invariants_only(&[inv])).is_none(),
        "ordered_projection must not lift UNCHANGED out of a vacuously empty last-bound constant set"
    );
}

#[test]
fn check_cfg_substitutions_validates_constant_arity() {
    let spec = r#"---- MODULE ConstArity ----
CONSTANT F(_, _), C, D
VARIABLE x
G(a) == a
H == 1
Init == x = 0
Next == UNCHANGED x
====
"#;
    let mut prog = load_spec(&[("ConstArity.tla", spec)], "ConstArity.tla");

    // 2-ary constant replaced by 1-ary def -> WrongNumberOfArgs.
    let cfg = parse_cfg("CONSTANT F <- G\nCONSTANT C = 1\nCONSTANT D = 1\n").unwrap();
    assert_eq!(prog.check_cfg_substitutions(&cfg), Some(CfgSubstError::WrongNumberOfArgs { lhs: "F".into(), rhs: "G".into() }));

    // 0-ary constant replaced by 1-ary def -> WrongNumberOfArgs.
    let cfg = parse_cfg("CONSTANT C <- G\n").unwrap();
    assert_eq!(prog.check_cfg_substitutions(&cfg), Some(CfgSubstError::WrongNumberOfArgs { lhs: "C".into(), rhs: "G".into() }));

    // 2-ary constant replaced by 0-ary operator definition -> WrongNumberOfArgs.
    let cfg = parse_cfg("CONSTANT F <- H\n").unwrap();
    assert_eq!(prog.check_cfg_substitutions(&cfg), Some(CfgSubstError::WrongNumberOfArgs { lhs: "F".into(), rhs: "H".into() }));

    // 2-ary constant replaced by valued constant or predefined boolean value -> valid
    // (TLC checks arity only for operator-definition targets).
    let cfg = parse_cfg("CONSTANT D = 1\nCONSTANT F <- D\n").unwrap();
    assert_eq!(prog.check_cfg_substitutions(&cfg), None);
    for rhs in ["TRUE", "FALSE", "BOOLEAN"] {
        let cfg = parse_cfg(&format!("CONSTANT F <- {rhs}\n")).unwrap();
        assert_eq!(prog.check_cfg_substitutions(&cfg), None, "F <- {rhs}");
    }

    // 0-ary constant replaced by 0-ary def or 0-ary valued constant -> valid.
    let cfg = parse_cfg("CONSTANT D = 1\nCONSTANT C <- D\n").unwrap();
    assert_eq!(prog.check_cfg_substitutions(&cfg), None);
    let cfg = parse_cfg("CONSTANT C <- H\n").unwrap();
    assert_eq!(prog.check_cfg_substitutions(&cfg), None);
}

#[test]
fn check_cfg_defs_validates_substituted_targets_and_last_value() {
    let spec = r#"---- MODULE CfgDefChecks ----
CONSTANT F(_), C, D, P
VARIABLE x
G(a) == a = 0
Ok == x = 0
Init == x = 0
Next == UNCHANGED x
====
"#;
    let mut prog = load_spec(&[("CfgDefChecks.tla", spec)], "CfgDefChecks.tla");

    // INVARIANT naming a 1-ary constant substituted by a 1-ary def -> RequiresNoArg.
    let cfg = parse_cfg("CONSTANT F <- G\nINIT Init\nNEXT Next\nINVARIANT F\n").unwrap();
    assert_eq!(prog.check_cfg_defs(&cfg), Some(CfgNameError::RequiresNoArg { what: "invariant", name: "F".into() }));

    // INIT naming a constant substituted by a TRUE-valued constant -> IsConstant.
    let cfg = parse_cfg("CONSTANT D = TRUE\nCONSTANT C <- D\nINIT C\nNEXT Next\n").unwrap();
    assert_eq!(prog.check_cfg_defs(&cfg), Some(CfgNameError::IsConstant { what: "initial predicate", name: "C".into() }));

    // INVARIANT naming a constant substituted by a FALSE-valued constant -> IsConstant.
    let cfg = parse_cfg("CONSTANT D = FALSE\nCONSTANT C <- D\nINIT Init\nNEXT Next\nINVARIANT C\n").unwrap();
    assert_eq!(prog.check_cfg_defs(&cfg), Some(CfgNameError::IsConstant { what: "invariant", name: "C".into() }));

    // INVARIANT naming a constant substituted by a TRUE-valued constant -> allowed.
    let cfg = parse_cfg("CONSTANT D = TRUE\nCONSTANT C <- D\nINIT Init\nNEXT Next\nINVARIANT C\n").unwrap();
    assert_eq!(prog.check_cfg_defs(&cfg), None);

    // Duplicate CONSTANT P = TRUE then P = FALSE under INVARIANT P -> IsConstant (last wins).
    let cfg = parse_cfg("CONSTANT P = TRUE\nCONSTANT P = FALSE\nINIT Init\nNEXT Next\nINVARIANT P\n").unwrap();
    assert_eq!(prog.check_cfg_defs(&cfg), Some(CfgNameError::IsConstant { what: "invariant", name: "P".into() }));

    // INVARIANT naming a 0-ary constant substituted by a 0-ary def -> allowed.
    let cfg = parse_cfg("CONSTANT C <- Ok\nINIT Init\nNEXT Next\nINVARIANT C\n").unwrap();
    assert_eq!(prog.check_cfg_defs(&cfg), None);
}

fn cert_for(prog: &Program, cfg_src: &str, inv_name: &str) -> Option<String> {
    let cfg = parse_cfg(cfg_src).unwrap();
    let init = root_call(prog, "Init");
    let next = root_call(prog, "Next");
    let inv = root_call(prog, inv_name);
    symmetry_certificate(prog, &cfg, &init, &next, std::slice::from_ref(&inv), &[vec!["p1".into(), "p2".into()]])
}

#[test]
fn certifies_pure_operator_and_parameterized_constant_overrides() {
    let tla = r#"---- MODULE OverrideCert ----
EXTENDS Naturals
CONSTANTS Proc, F(_, _)
Same(a, b) == a = b
VARIABLE owner
Init == owner \in Proc
Next == \E p \in Proc : F(owner, p) /\ owner' = p
Inv == owner \in Proc
====
"#;
    let prog = load_spec(&[("OverrideCert.tla", tla)], "OverrideCert.tla");
    // `F(owner, p)` replaced by a pure definition: the lowering must follow the
    // configured body and record the higher-arity obligation.
    let cert = cert_for(&prog, "CONSTANT Proc = {p1, p2}\nCONSTANT F <- Same\nINIT Init\nNEXT Next\nINVARIANT Inv\n", "Inv")
        .expect("parameterized constant substitution must certify");
    assert!(cert.contains("def_subst_bindings_match"), "{cert}");
    assert!(cert.contains("def_subst_sound"), "{cert}");
    assert!(cert.contains("defSubstAppliedCanonical"), "{cert}");
    assert!(cert.contains("certificate_with_overrides"), "{cert}");
    verify_lean_if_available("param-const-override", &cert, &["def_subst_bindings_match", "def_subst_sound", "certificate_with_overrides"]);

    // A definition override on a root operator certifies the replacement body.
    let prog = load_spec(&[("OverrideCert.tla", tla)], "OverrideCert.tla");
    let cert = cert_for(&prog, "CONSTANT Proc = {p1, p2}\nCONSTANT Same <- F\nINIT Init\nNEXT Next\nINVARIANT Inv\n", "Inv");
    // `Same <- F` has matching arity; `F` itself is a parameterized constant,
    // so this binding names no root definition and stays unbound/refused.
    assert!(cert.is_none(), "binding a parameterized-constant name as a definition must be refused");
}

#[test]
fn operator_override_chain_resolves_to_terminal_replacement() {
    let tla = r#"---- MODULE OverrideChain ----
EXTENDS Naturals
CONSTANT Proc
A == FALSE
B == TRUE
C == TRUE
VARIABLE owner
Init == owner \in Proc
Next == owner' \in Proc /\ A
Inv == owner \in Proc
====
"#;
    let prog = load_spec(&[("OverrideChain.tla", tla)], "OverrideChain.tla");
    // A -> B -> C; the lowering must use C, not A's or B's body. `A = 3` still
    // holds because `A` is replaced by `C == 3`; a wrong chain would make it false
    // but certification here only checks the connected obligation.
    assert!(
        cert_for(&prog, "CONSTANT Proc = {p1, p2}\nINIT Init\nNEXT Next\nINVARIANT Inv\n", "Inv").is_some(),
        "baseline without override must certify"
    );
    let cfg = parse_cfg("CONSTANT Proc = {p1, p2}\nCONSTANT A <- C\nINIT Init\nNEXT Next\nINVARIANT Inv\n").unwrap();
    assert!(tlx_sema::optimize::cfg_constants_supported(&prog, &cfg), "cfg gate must accept the pure override");
    let cert = cert_for(&prog, "CONSTANT Proc = {p1, p2}\nCONSTANT A <- C\nINIT Init\nNEXT Next\nINVARIANT Inv\n", "Inv")
        .expect("terminal replacement must certify");
    assert!(cert.contains("def_subst_bindings_match"), "{cert}");
    assert!(cert.contains("certificate_with_overrides"), "{cert}");
}

#[test]
fn refuses_recursive_override_target() {
    let tla = r#"---- MODULE RecursiveOverrideTarget ----
EXTENDS Naturals
VARIABLE x, y
Orig(n) == TRUE
RECURSIVE RecY(_)
RecY(n) == IF n = 0 THEN y < 5 ELSE RecY(n - 1)
Init == x = 0 /\ y = 0
Next == x' = x /\ y' = IF y < 5 THEN y + 1 ELSE 5
Inv == Orig(0) /\ x >= 0
====
"#;
    let prog = load_spec(&[("RecursiveOverrideTarget.tla", tla)], "RecursiveOverrideTarget.tla");
    let cfg = parse_cfg("INIT Init\nNEXT Next\nCONSTANT Orig <- RecY\nINVARIANT Inv\n").unwrap();
    assert!(
        !tlx_sema::optimize::cfg_constants_supported(&prog, &cfg),
        "a recursive replacement target must be outside the certified subset"
    );
}

fn certify(name: &str, tla: &str, cfg: &str, groups: &[Vec<String>]) -> Option<String> {
    let p = super::load_single(name, tla);
    let roots = ["Init", "Next", "Inv"].map(|root| root_call(&p, root));
    symmetry_certificate(&p, &parse_cfg(cfg).unwrap(), &roots[0], &roots[1], &roots[2..], groups)
}

const VALUE_OVERRIDE_TLA: &str = include_str!("../../../proofs/symmetry/CfgValueOverride.tla");
const VALUE_OVERRIDE_CFG: &str = include_str!("../../../proofs/symmetry/CfgValueOverride.cfg");
const FIXED_ATOM_TLA: &str = include_str!("../../../proofs/symmetry/FixedAtomSubsets.tla");
const FIXED_ATOM_CFG: &str = include_str!("../../../proofs/symmetry/FixedAtomSubsets.cfg");

#[test]
fn cfg_value_override_on_zero_arity_definitions_certifies() {
    let cert = certify("CfgValueOverride", VALUE_OVERRIDE_TLA, VALUE_OVERRIDE_CFG, &[vec!["p1".into(), "p2".into(), "p3".into()]])
        .expect("Def = value overrides must certify");
    // One obligation row per applied definition, declared == applied.
    assert!(cert.contains("def defSubstDeclared"), "missing override obligation");
    assert!(cert.contains("theorem certificate_with_overrides"), "override certificate missing");
    for lit in ["Lit(Model(\\\"NoVal\\\"))", "Lit(Set([Int(0),Int(1)]))", "Lit(Str(\\\"idle\\\"))"] {
        assert!(cert.contains(lit), "missing recorded literal {lit}");
    }
    // Declared, applied-canonical, and target rows all carry it.
    assert!(cert.matches("Lit(Model(\\\"NoVal\\\"))").count() >= 3, "declared/applied/target rows");
    verify_lean_if_available("cfg-value-override", &cert, &["def_subst_bindings_match", "def_subst_sound", "certificate_with_overrides"]);
}

#[test]
fn cfg_value_override_rejects_builtin_definition_assignments() {
    // Uses of standard-module builtin definitions are `ExprKind::Builtin`, not
    // `Apply{Def}`; the certified lowering cannot splice the configured literal
    // in, so these bindings must fail closed instead of certifying the
    // un-overridden builtin (the runtime does apply them).
    let nat = r#"---- MODULE BuiltinNat ----
EXTENDS Naturals
CONSTANT Proc
VARIABLE x
Init == x = 1
Next == x' = x
Inv == x \in Nat
====
"#;
    let groups = [vec!["p1".to_string(), "p2".to_string()]];
    let cfg = "CONSTANTS\n  Proc = {p1, p2}\n  Nat = {p1}\nINIT Init\nNEXT Next\nINVARIANT Inv\n";
    assert!(certify("BuiltinNat", nat, cfg, &groups).is_none(), "`Nat = {{p1}}` must not certify");
    let cfg = "CONSTANTS\n  Proc = {p1, p2}\n  Nat = {\"a\"}\nINIT Init\nNEXT Next\nINVARIANT Inv\n";
    assert!(certify("BuiltinNat", nat, cfg, &groups).is_none(), "`Nat = {{\"a\"}}` must not certify");

    let bags = r#"---- MODULE BuiltinBag ----
EXTENDS Bags
CONSTANT Proc
VARIABLE x
Init == x = EmptyBag
Next == x' = x
Inv == x # EmptyBag
====
"#;
    let cfg = "CONSTANTS\n  Proc = {p1, p2}\n  EmptyBag = p1\nINIT Init\nNEXT Next\nINVARIANT Inv\n";
    assert!(certify("BuiltinBag", bags, cfg, &groups).is_none(), "`EmptyBag = p1` must not certify");
}

#[test]
fn cfg_value_override_keeps_builtin_constant_assignments() {
    // A value binding on a builtin *constant* is a plain cfg value (no
    // definition override) and stays supported.
    let nat = r#"---- MODULE BuiltinNatConst ----
EXTENDS Naturals
CONSTANT Proc, Limit
VARIABLES x, y
Init == /\ x = 0
        /\ y = 0
Next == /\ \E p \in Proc : y' = 1
        /\ x' = x
Inv == x \in Limit
====
"#;
    let groups = [vec!["p1".to_string(), "p2".to_string()]];
    let cfg = "CONSTANTS\n  Proc = {p1, p2}\n  Limit = {0, 1}\nINIT Init\nNEXT Next\nINVARIANT Inv\n";
    assert!(certify("BuiltinNatConst", nat, cfg, &groups).is_some(), "`CONSTANT Limit = {{0, 1}}` must still certify");
}

#[test]
fn cfg_value_override_rejects_arity_and_ambiguous_bindings() {
    let tla = r#"---- MODULE Ambiguous ----
CONSTANT Proc
VARIABLES owner
Op(v) == v
NoVal == CHOOSE v : v \notin Proc
Init == owner = NoVal
Next == \E p \in Proc : owner' = p
Inv == owner \in Proc \cup {NoVal}
====
"#;
    let groups = [vec!["p1".to_string(), "p2".to_string()]];
    let base = "CONSTANTS\n  Proc = {p1, p2}\n";
    // Baseline: the zero-arity definition bound to a model value certifies.
    let ok = certify("Ambiguous", tla, &format!("{base}  NoVal = NoVal\nINIT Init\nNEXT Next\nINVARIANT Inv\n"), &groups);
    assert!(ok.is_some(), "zero-arity Def = value must certify");
    // An operator with parameters cannot be replaced by a value here.
    assert!(
        certify("Ambiguous", tla, &format!("{base}  Op = NoVal\nINIT Init\nNEXT Next\nINVARIANT Inv\n"), &groups).is_none(),
        "arity-changing Def = value must be refused"
    );
    // Both `=` and `<-` bind the same definition: `bind_cfg` keeps the two
    // maps apart, so the certified path refuses instead of guessing.
    assert!(
        certify("Ambiguous", tla, &format!("{base}  NoVal = NoVal\n  NoVal <- Init\nINIT Init\nNEXT Next\nINVARIANT Inv\n"), &groups)
            .is_none(),
        "a definition bound by both `=` and `<-` must be refused"
    );
    // Module-scoped value bindings targeting an existing zero-arity definition certify.
    assert!(
        certify("Ambiguous", tla, &format!("{base}  NoVal = [Ambiguous] NoVal\nINIT Init\nNEXT Next\nINVARIANT Inv\n"), &groups).is_some(),
        "module-scoped Def = value on existing module must certify"
    );
    // Module-scoped value bindings targeting an unknown module must be refused.
    assert!(
        certify("Ambiguous", tla, &format!("{base}  NoVal = [UnknownMod] NoVal\nINIT Init\nNEXT Next\nINVARIANT Inv\n"), &groups).is_none(),
        "module-scoped Def = value on unknown module must be refused"
    );
}

#[test]
fn filtered_tagged_record_union_narrows_its_element_shape() {
    // `msgs` is a union of two record variants; only the "crit" variant carries
    // `val`. A field read of a member of `{mm \in msgs : mm.type = "crit"}`
    // must use the filtered variant, or `val` infers `Top` and the totality
    // check refuses the certificate.
    let tla = r#"---- MODULE TaggedMsgFilter ----
EXTENDS Naturals, FiniteSets
CONSTANT Proc
VARIABLES msgs, sent
Round == Nat
Init == /\ msgs = {}
        /\ sent = [p \in Proc |-> {}]
Log(p) == /\ msgs' = msgs \cup {[type |-> "crit", val |-> p, bal |-> 0]}
          /\ UNCHANGED sent
Note(p) == /\ msgs' = msgs \cup {[type |-> "note", bal |-> 0]}
           /\ UNCHANGED sent
Copy(p) == /\ \E m \in {mm \in msgs : mm.type = "crit"} :
                 sent' = [sent EXCEPT ![p] = sent[p] \cup {[val |-> m.val, bal |-> 0]}]
           /\ UNCHANGED msgs
Shuffle(p) == /\ \E S \in SUBSET {r \in sent[p] : r.bal \in Round} :
                   sent' = [sent EXCEPT ![p] = S]
              /\ UNCHANGED msgs
Next == \E p \in Proc : Log(p) \/ Note(p) \/ Copy(p) \/ Shuffle(p)
Inv == /\ \A p \in Proc : \A r \in sent[p] : r.val \in Proc
       /\ \A m \in msgs : m.type \in {"crit", "note"}
====
"#;
    let cfg = "CONSTANTS\n  Proc = {p1, p2, p3}\n  Round = {0, 1, 2}\nINIT Init\nNEXT Next\nINVARIANT Inv\n";
    let cert = certify("TaggedMsgFilter", tla, cfg, &[vec!["p1".into(), "p2".into(), "p3".into()]])
        .expect("a filtered tagged-record union must narrow its element shape");
    assert!(cert.contains("namespace TlxOptimization.GeneratedEquivSymmetry"), "unexpected certificate");
    assert!(!cert.contains("sorry"), "certificate must be complete");
}

#[test]
fn fixed_atom_stratified_k_subsets_certify() {
    let groups = [vec!["v1".to_string(), "v2".to_string()], vec!["a1".to_string(), "a2".to_string(), "a3".to_string()]];
    let cert = certify("FixedAtomSubsets", FIXED_ATOM_TLA, FIXED_ATOM_CFG, &groups).expect("stratified k-subsets must certify");
    // The `{fa1}` strata union `fa1` into every k-subset of the acceptor group;
    // the empty stratum keeps the plain filter.
    assert!(cert.contains("Expr.setMap"), "missing stratified setMap lowering");
    assert!(cert.contains("(Expr.cup (Expr.localVar 0) (Expr.setEnum [(Expr.atom"), "fixed atoms must be united into each moved subset");
    assert!(cert.contains("Expr.powerset (Expr.groupSet"), "missing powerset filter");
    assert_eq!(cert.matches("Expr.setMap").count(), 2, "one setMap per fixed-atom stratum");
}

#[test]
fn stratified_k_subsets_reject_broken_strata() {
    let groups = [vec!["v1".to_string(), "v2".to_string()], vec!["a1".to_string(), "a2".to_string(), "a3".to_string()]];
    let replace = |from: &str, to: &str| FIXED_ATOM_CFG.replace(from, to);
    let certify_with = |cfg: &str| certify("FixedAtomSubsets", FIXED_ATOM_TLA, cfg, &groups);
    // Baseline.
    assert!(certify_with(FIXED_ATOM_CFG).is_some(), "baseline must certify");
    // Omitting `{a2, a3, fa1}` leaves the `{fa1}` stratum short of the exact
    // 2-subsets of `Acceptor`, so the family cannot be lowered as a filter.
    let missing = replace("{a2, a3, fa1}, ", "");
    assert_ne!(missing, FIXED_ATOM_CFG);
    assert!(certify_with(&missing).is_none(), "an incomplete fixed-atom stratum must be refused");
    // Mixing two groups inside one inner set is not one stratum's k-subset family.
    let mixed = replace("{a1, a2, a3}", "{a1, v1, v2}");
    assert_ne!(mixed, FIXED_ATOM_CFG);
    assert!(certify_with(&mixed).is_none(), "a mixed-group inner set must be refused");
    // A stratum that is not the exact k-subsets of its group (here only one of
    // the three 2-subsets in the empty stratum) must be refused.
    let short = replace("{a1, a2}, {a1, a3}, {a2, a3}", "{a1, a2}, {a1, a3}");
    assert_ne!(short, FIXED_ATOM_CFG);
    assert!(certify_with(&short).is_none(), "an incomplete empty stratum must be refused");
}

#[test]
fn composed_constrained_field_and_threshold_symmetry_with_overrides_certify_and_verify() {
    // 1. Composed constrained `FieldProjection` + `SYMMETRY` with a `.cfg` operator override.
    // Previously refused because post-hoc string splicing refused `def constrainedIntermediate :=`.
    let field_tla = r#"---- MODULE FieldSymOverride ----
EXTENDS Naturals
CONSTANT Proc
VARIABLE r
Allow(p) == FALSE
AllowReal(p) == p \in Proc
Init == r = [p \in Proc |-> [pc |-> "idle", buf |-> 0]]
Start(p) == /\ Allow(p)
            /\ r[p].pc = "idle"
            /\ \E v \in {1, 2} : r' = [r EXCEPT ![p].pc = "busy", ![p].buf = v]
Finish(p) == /\ r[p].pc = "busy"
             /\ r[p].buf > 0
             /\ r' = [r EXCEPT ![p].pc = "idle"]
Next == \E p \in Proc : Start(p) \/ Finish(p)
Inv == \A p \in Proc : r[p].pc \in {"idle", "busy"}
StateBound == \A p \in Proc : r[p].pc \in {"idle", "busy"}
====
"#;
    let field_cfg_src = "CONSTANTS\n  Proc = {p1, p2}\n  Allow <- AllowReal\nINIT Init\nNEXT Next\nINVARIANT Inv\nCONSTRAINT StateBound\n";
    let field_prog = load_spec(&[("FieldSymOverride.tla", field_tla)], "FieldSymOverride.tla");
    let field_cfg = parse_cfg(field_cfg_src).unwrap();
    let f_init = root_call(&field_prog, "Init");
    let f_next = root_call(&field_prog, "Next");
    let f_inv = [root_call(&field_prog, "Inv")];
    let f_constraint = [root_call(&field_prog, "StateBound")];
    let f_spec = CheckSpec { invariants: &f_inv, constraints: &f_constraint, ..CheckSpec::default() };
    let proj = phase_projection_with_spec(&field_prog, &field_cfg, &f_init, &f_next, f_spec)
        .expect("constrained field projection with override must derive");
    let groups = [vec!["p1".to_string(), "p2".to_string()]];
    let field_sym_cert = symmetry_projection_certificate_with_spec(&field_prog, &field_cfg, &f_init, &f_next, f_spec, &groups, &proj.view)
        .expect("composed constrained FieldSym certificate with .cfg override must certify");
    assert!(field_sym_cert.contains("namespace TlxOptimization.GeneratedFieldSymmetry"));
    assert!(field_sym_cert.contains("theorem field_constrained_certificate"));
    assert!(field_sym_cert.contains("theorem def_subst_constrained_sound"));
    assert!(field_sym_cert.contains("theorem certificate_with_overrides"));
    verify_lean_if_available(
        "composed-constrained-field-sym-override",
        &field_sym_cert,
        &[
            "field_constrained_certificate",
            "symmetry_constrained_certificate",
            "constrained_certificate",
            "def_subst_bindings_match",
            "def_subst_sound",
            "def_subst_constrained_sound",
            "certificate_with_overrides",
        ],
    );

    // 2. Composed constrained `Threshold` + `SYMMETRY` with a `.cfg` operator override.
    let thresh_tla = r#"---- MODULE ThresholdSymOverride ----
EXTENDS Naturals
CONSTANT Proc
VARIABLES owner, count
IncOk(p) == FALSE
IncOkReal(p) == p \in Proc
Init == owner \in Proc /\ count = 0
Inc == \E p \in Proc : IncOk(p) /\ owner' = p /\ count' = count + 1
Reset == owner' = owner /\ count' = 0
Next == Inc \/ Reset
Inv == owner \in Proc /\ (count >= 2 => owner \in Proc)
StateBound == owner \in Proc /\ count \in Nat
====
"#;
    let thresh_cfg_src = "CONSTANTS\n  Proc = {p1, p2}\n  IncOk <- IncOkReal\nINIT Init\nNEXT Next\nINVARIANT Inv\nCONSTRAINT StateBound\n";
    let thresh_prog = load_spec(&[("ThresholdSymOverride.tla", thresh_tla)], "ThresholdSymOverride.tla");
    let thresh_cfg = parse_cfg(thresh_cfg_src).unwrap();
    let t_init = root_call(&thresh_prog, "Init");
    let t_next = root_call(&thresh_prog, "Next");
    let t_inv = [root_call(&thresh_prog, "Inv")];
    let t_constraint = [root_call(&thresh_prog, "StateBound")];
    let t_spec = CheckSpec { invariants: &t_inv, constraints: &t_constraint, ..CheckSpec::default() };
    let t_proj = threshold_counter_projection_with_spec(&thresh_prog, &thresh_cfg, &t_init, &t_next, t_spec)
        .expect("constrained threshold projection with override must derive");
    let thresh_sym_cert =
        symmetry_projection_certificate_with_spec(&thresh_prog, &thresh_cfg, &t_init, &t_next, t_spec, &groups, &t_proj.view)
            .expect("composed constrained ThresholdSym certificate with .cfg override must certify");
    assert!(thresh_sym_cert.contains("namespace TlxOptimization.GeneratedThresholdSymmetry"));
    assert!(thresh_sym_cert.contains("theorem threshold_constrained_certificate"));
    assert!(thresh_sym_cert.contains("theorem def_subst_constrained_sound"));
    assert!(thresh_sym_cert.contains("theorem certificate_with_overrides"));
    verify_lean_if_available(
        "composed-constrained-threshold-sym-override",
        &thresh_sym_cert,
        &[
            "threshold_constrained_certificate",
            "symmetry_constrained_certificate",
            "constrained_certificate",
            "def_subst_bindings_match",
            "def_subst_sound",
            "def_subst_constrained_sound",
            "certificate_with_overrides",
        ],
    );
}

#[test]
fn const_subst_and_override_lean_verification_and_negative_mutations() {
    let tla = r#"---- MODULE ConstAndOverride ----
EXTENDS Naturals
CONSTANTS Proc, Limit
MaxVal == 2
Ok(x) == FALSE
OkBound(x) == x \in Proc
VARIABLES owner, step
Init == owner \in Proc /\ step = 0
Next == /\ \E p \in Proc : Ok(p) /\ owner' = p
        /\ step' = IF step < Limit THEN step + 1 ELSE step
Inv == owner \in Proc /\ step <= Limit
StateBound == step <= Limit
====
"#;
    let prog = load_spec(&[("ConstAndOverride.tla", tla)], "ConstAndOverride.tla");
    let cfg = parse_cfg(
        "CONSTANTS\n  Proc = {p1, p2}\n  Limit <- MaxVal\n  Ok <- OkBound\nINIT Init\nNEXT Next\nINVARIANT Inv\nCONSTRAINT StateBound\n",
    )
    .unwrap();
    let init = root_call(&prog, "Init");
    let next = root_call(&prog, "Next");
    let inv = [root_call(&prog, "Inv")];
    let constraint = [root_call(&prog, "StateBound")];
    let spec = CheckSpec { invariants: &inv, constraints: &constraint, ..CheckSpec::default() };
    let groups = [vec!["p1".to_string(), "p2".to_string()]];
    let cert = symmetry_certificate_with_spec(&prog, &cfg, &init, &next, spec, &groups)
        .expect("constrained spec with both constant subst and def override must certify");
    verify_lean_if_available(
        "const-and-override-positive",
        &cert,
        &[
            "const_subst_bindings_match",
            "const_subst_sound",
            "const_subst_constrained_sound",
            "def_subst_bindings_match",
            "def_subst_sound",
            "def_subst_constrained_sound",
            "certificate_with_overrides",
        ],
    );

    // Mutating `defSubstDeclared` or `defSubstAppliedCanonical` MUST fail Lean verification.
    let needle = "def defSubstDeclared (i : Fin DefSubstCount) : String :=\n  if i.val = 0 then \"";
    assert!(cert.contains(needle), "expected defSubstDeclared table");
    let bad_declared = cert.replacen(needle, &format!("{needle}tampered_"), 1);
    assert_ne!(bad_declared, cert);
    verify_lean_mutation_rejected_if_available("def-subst-declared-tamper", &bad_declared);

    let applied_needle = "def defSubstAppliedCanonical (i : Fin DefSubstCount) : String :=\n  if i.val = 0 then \"";
    assert!(cert.contains(applied_needle), "expected defSubstAppliedCanonical table");
    let bad_applied = cert.replacen(applied_needle, &format!("{applied_needle}tampered_"), 1);
    assert_ne!(bad_applied, cert);
    verify_lean_mutation_rejected_if_available("def-subst-applied-tamper", &bad_applied);

    // Cyclic `.cfg` operator overrides (`A <- B`, `B <- A`) and cyclic constant chains (`C <- D`, `D <- C`) must fail closed.
    let cyc_tla = r#"---- MODULE CyclicOverrides ----
CONSTANTS Proc, C, D
A == TRUE
B == TRUE
VARIABLE owner
Init == owner \in Proc
Next == owner' \in Proc /\ A /\ C = D
Inv == owner \in Proc
====
"#;
    let cyc_prog = load_spec(&[("CyclicOverrides.tla", cyc_tla)], "CyclicOverrides.tla");
    assert!(
        cert_for(
            &cyc_prog,
            "CONSTANTS\n  Proc = {p1, p2}\n  C = 1\n  D = 1\n  A <- B\n  B <- A\nINIT Init\nNEXT Next\nINVARIANT Inv\n",
            "Inv"
        )
        .is_none(),
        "cyclic operator override A <- B, B <- A must fail closed"
    );
    assert!(
        cert_for(&cyc_prog, "CONSTANTS\n  Proc = {p1, p2}\n  C <- D\n  D <- C\nINIT Init\nNEXT Next\nINVARIANT Inv\n", "Inv").is_none(),
        "cyclic constant substitution C <- D, D <- C must fail closed"
    );
}

#[test]
fn syntactic_perturbation_param_names_and_cfg_order_certify_identically() {
    let tla_ab = r#"---- MODULE Perturb ----
CONSTANTS Proc, F(_, _), G(_, _)
CheckF(a, b) == \E z \in Proc : a = z /\ b = z
CheckG(a, b) == a # b
VARIABLE owner
Init == owner \in Proc
Next == \E p \in Proc : (F(owner, p) \/ G(owner, p)) /\ owner' = p
Inv == owner \in Proc
====
"#;
    let tla_xy = r#"---- MODULE Perturb ----
CONSTANTS Proc, F(_, _), G(_, _)
CheckF(x, y) == \E w \in Proc : x = w /\ y = w
CheckG(u, v) == u # v
VARIABLE owner
Init == owner \in Proc
Next == \E p \in Proc : (F(owner, p) \/ G(owner, p)) /\ owner' = p
Inv == owner \in Proc
====
"#;
    let cfg_fg = "CONSTANTS\n  Proc = {p1, p2}\n  F <- CheckF\n  G <- CheckG\nINIT Init\nNEXT Next\nINVARIANT Inv\n";
    let cfg_gf = "CONSTANTS\n  G <- CheckG\n  Proc = {p1, p2}\n  F <- CheckF\nINIT Init\nNEXT Next\nINVARIANT Inv\n";

    let prog_ab = load_spec(&[("Perturb.tla", tla_ab)], "Perturb.tla");
    let prog_xy = load_spec(&[("Perturb.tla", tla_xy)], "Perturb.tla");

    let cert_ab_fg = cert_for(&prog_ab, cfg_fg, "Inv").expect("F(a, b) + (F, G) cfg order must certify");
    let cert_xy_gf = cert_for(&prog_xy, cfg_gf, "Inv").expect("F(x, y) + (G, F) cfg order must certify");
    assert_eq!(
        cert_ab_fg, cert_xy_gf,
        "renaming operator parameters and reordering .cfg entries must produce byte-for-byte identical certificates"
    );
    verify_lean_if_available(
        "syntactic-perturbation",
        &cert_ab_fg,
        &["def_subst_bindings_match", "def_subst_sound", "certificate_with_overrides"],
    );
}

#[test]
fn module_scoped_instance_overrides_certify_equiv_subgroup_and_verify_lean() {
    let nano = r#"---- MODULE Nano ----
EXTENDS Naturals
CONSTANTS Node, PrivateKey, PublicKey, Hash
VARIABLES ledger, hashFn
NoHash == CHOOSE h : h \notin Hash
NoBlock == CHOOSE b : b \notin Node
CalculateHash(b) == CHOOSE h \in Hash : TRUE
Init ==
  /\ ledger = [n \in Node |-> [h \in Hash |-> NoBlock]]
  /\ hashFn = [h \in Hash |-> NoHash]
Publish(n, h, sk, pk) ==
  /\ ledger[n][h] = NoBlock
  /\ CalculateHash(h) = h
  /\ ledger' = [ledger EXCEPT ![n][h] = [sig |-> sk, owner |-> pk]]
  /\ hashFn' = [hashFn EXCEPT ![h] = h]
Next == \E n \in Node, h \in Hash, sk \in PrivateKey, pk \in PublicKey : Publish(n, h, sk, pk)
Inv == \A n \in Node, h \in Hash : ledger[n][h] = NoBlock \/ (ledger[n][h].sig \in PrivateKey /\ ledger[n][h].owner \in PublicKey)
====
"#;
    let mc_nano = r#"---- MODULE MCNano ----
EXTENDS Naturals
CONSTANTS Node, PrivateKey, PublicKey, Hash
VARIABLES ledger, hashFn
N == INSTANCE Nano
CalculateHashImpl(b) == b
Init == N!Init
Next == N!Next
Inv == N!Inv
====
"#;
    let cfg_src = "\
CONSTANTS
  Node = {n1, n2}
  PrivateKey = {sk1, sk2}
  PublicKey = {pk1, pk2}
  Hash = {h1, h2}
  NoHash = [Nano] NoHashVal
  NoBlock = [Nano] NoBlockVal
  CalculateHash <- [Nano] CalculateHashImpl
INIT Init
NEXT Next
INVARIANT Inv
";
    let prog = load_spec(&[("Nano.tla", nano), ("MCNano.tla", mc_nano)], "MCNano.tla");
    let cfg = parse_cfg(cfg_src).unwrap();
    assert!(
        cfg_constants_supported_with_value_defs(&prog, &cfg),
        "module-scoped [Nano] value + subst overrides must pass cfg_constants_supported_with_value_defs"
    );

    let init = root_call(&prog, "Init");
    let next = root_call(&prog, "Next");
    let inv = root_call(&prog, "Inv");
    let groups = [vec!["n1".into(), "n2".into()], vec!["sk1".into(), "sk2".into()], vec!["pk1".into(), "pk2".into()]];

    // 1. EquivSym without View certifies Aut(Node, PrivateKey, PublicKey) and emits `[Nano]` obligations.
    let cert = symmetry_certificate_with_spec(&prog, &cfg, &init, &next, CheckSpec::invariants_only(std::slice::from_ref(&inv)), &groups)
        .expect("MCNano with [Nano] value & subst overrides must certify EquivSym");
    assert!(cert.contains("[Nano]NoHash"), "expected [Nano]NoHash in override table");
    assert!(cert.contains("[Nano]NoBlock"), "expected [Nano]NoBlock in override table");
    assert!(cert.contains("[Nano]CalculateHash"), "expected [Nano]CalculateHash in override table");
    verify_lean_if_available(
        "module-scoped-mc-nano-equiv",
        &cert,
        &["def_subst_bindings_match", "def_subst_sound", "certificate_with_overrides"],
    );

    // Tampering with declared or applied override tables must fail Lean verification.
    let tamper_fn = |src: &str, header: &str| -> String {
        let start = src.find(header).unwrap_or_else(|| panic!("expected {header}"));
        let q = src[start + header.len()..].find('"').expect("expected string literal in table");
        let pos = start + header.len() + q + 1;
        format!("{}tampered_{}", &src[..pos], &src[pos..])
    };
    let bad_declared = tamper_fn(&cert, "def defSubstDeclared (i : Fin DefSubstCount) : String :=");
    verify_lean_mutation_rejected_if_available("module-scoped-declared-tamper", &bad_declared);
    let bad_applied = tamper_fn(&cert, "def defSubstAppliedCanonical (i : Fin DefSubstCount) : String :=");
    verify_lean_mutation_rejected_if_available("module-scoped-applied-tamper", &bad_applied);

    // 2. Full-tuple View certifies identically on the same MCNano fixture.
    let retained: Vec<VarId> = (0..prog.vars.len()).map(|i| VarId(i as u32)).collect();
    let view_cert = symmetry_view_certificate_with_typed_groups(
        &prog,
        &cfg,
        &init,
        &next,
        CheckSpec::invariants_only(std::slice::from_ref(&inv)),
        &model_groups(&groups),
        &retained,
        init.span,
    )
    .map(|c| c.lean)
    .expect("MCNano with full-tuple View must certify");
    assert_eq!(view_cert, cert, "full-tuple View should reuse the exact EquivSym certificate");

    // 3. SubgroupSym certifies coupled Aut(Node, PrivateKey, PublicKey) on the same module-scoped overrides.
    let coupled = SymSubgroup {
        groups: vec![
            SymGroup::model(vec!["n1".into(), "n2".into()]),
            SymGroup::model(vec!["sk1".into(), "sk2".into()]),
            SymGroup::model(vec!["pk1".into(), "pk2".into()]),
        ],
        generators: vec![vec![vec![1, 0], vec![1, 0], vec![1, 0]]],
    };
    let sub_cert = subgroup_symmetry_certificate_with_spec_and_layout_with_oracle(
        &prog,
        &cfg,
        &init,
        &next,
        CheckSpec::invariants_only(&[inv]),
        &coupled,
        None,
    )
    .map(|c| c.certificate)
    .expect("MCNano with [Nano] overrides must certify SubgroupSym");
    assert!(sub_cert.contains("[Nano]NoHash") && sub_cert.contains("[Nano]CalculateHash"));
    verify_lean_if_available(
        "module-scoped-mc-nano-subgroup",
        &sub_cert,
        &["generators_valid", "def_subst_bindings_match", "def_subst_sound", "certificate_with_overrides"],
    );

    // 4. Subst-only module-scoped override also passes `cfg_constants_supported`.
    let nano_subst_only = r#"---- MODULE NanoSubst ----
CONSTANTS Node
VARIABLE x
Compute(n) == CHOOSE m \in Node : TRUE
Init == x \in Node
Next == \E n \in Node : x' = Compute(n)
Inv == x \in Node
====
"#;
    let mc_subst_only = r#"---- MODULE MCSubst ----
CONSTANTS Node
VARIABLE x
N == INSTANCE NanoSubst
ComputeImpl(n) == n
Init == N!Init
Next == N!Next
Inv == N!Inv
====
"#;
    let prog_so = load_spec(&[("NanoSubst.tla", nano_subst_only), ("MCSubst.tla", mc_subst_only)], "MCSubst.tla");
    let cfg_so =
        parse_cfg("CONSTANTS\n  Node = {n1, n2}\n  Compute <- [NanoSubst] ComputeImpl\nINIT Init\nNEXT Next\nINVARIANT Inv\n").unwrap();
    assert!(cfg_constants_supported(&prog_so, &cfg_so), "module-scoped operator subst must pass cfg_constants_supported");
}

#[test]
fn module_scoped_overrides_negative_controls_fail_closed() {
    let nano = r#"---- MODULE NanoNeg ----
CONSTANTS Node, Hash
VARIABLE ledger
NoHash == CHOOSE h : h \notin Hash
Op(x) == x
Init == ledger = [h \in Hash |-> NoHash]
Next == \E h \in Hash : ledger' = [ledger EXCEPT ![h] = Op(h)]
Inv == \A h \in Hash : ledger[h] \in Hash \cup {NoHash}
====
"#;
    let mc = r#"---- MODULE MCNanoNeg ----
CONSTANTS Node, Hash
VARIABLE ledger
N == INSTANCE NanoNeg
AltOp(x) == x
AltZero == 0
Init == N!Init
Next == N!Next
Inv == N!Inv
====
"#;
    let prog = load_spec(&[("NanoNeg.tla", nano), ("MCNanoNeg.tla", mc)], "MCNanoNeg.tla");
    let init = root_call(&prog, "Init");
    let next = root_call(&prog, "Next");
    let inv = root_call(&prog, "Inv");
    let hash_group = [vec!["h1".into(), "h2".into()]];

    // (a) [NanoNeg] NoHash bound to a moved symmetric element `h1` breaks equivariance -> refused.
    let moved_cfg =
        parse_cfg("CONSTANTS\n  Node = {n1, n2}\n  Hash = {h1, h2}\n  NoHash = [NanoNeg] h1\nINIT Init\nNEXT Next\nINVARIANT Inv\n")
            .unwrap();
    assert!(
        symmetry_certificate_with_spec(
            &prog,
            &moved_cfg,
            &init,
            &next,
            CheckSpec::invariants_only(std::slice::from_ref(&inv)),
            &hash_group
        )
        .is_none(),
        "[NanoNeg] NoHash bound to moved symmetric atom h1 must fail closed"
    );

    // (b) [UnknownMod] targeting a nonexistent module -> refused.
    let unknown_mod_cfg = parse_cfg(
        "CONSTANTS\n  Node = {n1, n2}\n  Hash = {h1, h2}\n  NoHash = [NanoNeg] NoHashVal\n  X = [UnknownMod] 1\nINIT Init\nNEXT Next\nINVARIANT Inv\n",
    )
    .unwrap();
    assert!(!cfg_constants_supported_with_value_defs(&prog, &unknown_mod_cfg), "unknown module must fail cfg_constants_supported");
    assert!(
        symmetry_certificate_with_spec(
            &prog,
            &unknown_mod_cfg,
            &init,
            &next,
            CheckSpec::invariants_only(std::slice::from_ref(&inv)),
            &hash_group,
        )
        .is_none(),
        "[UnknownMod] value override must fail closed"
    );

    // (c) Nonexistent symbol inside an existing module -> refused.
    let unknown_sym_cfg = parse_cfg(
        "CONSTANTS\n  Node = {n1, n2}\n  Hash = {h1, h2}\n  NoHash = [NanoNeg] NoHashVal\n  Missing = [NanoNeg] 1\nINIT Init\nNEXT Next\nINVARIANT Inv\n",
    )
    .unwrap();
    assert!(!cfg_constants_supported_with_value_defs(&prog, &unknown_sym_cfg), "unknown symbol in existing module must fail");
    assert!(
        symmetry_certificate_with_spec(
            &prog,
            &unknown_sym_cfg,
            &init,
            &next,
            CheckSpec::invariants_only(std::slice::from_ref(&inv)),
            &hash_group,
        )
        .is_none(),
        "unknown symbol in existing module must fail closed"
    );

    // (d) Conflicting value + subst override on the same `[NanoNeg]` symbol -> refused.
    let conflict_cfg = parse_cfg(
        "CONSTANTS\n  Node = {n1, n2}\n  Hash = {h1, h2}\n  NoHash = [NanoNeg] NoHashVal\n  NoHash <- [NanoNeg] AltZero\nINIT Init\nNEXT Next\nINVARIANT Inv\n",
    )
    .unwrap();
    assert!(!cfg_constants_supported_with_value_defs(&prog, &conflict_cfg), "conflicting value + subst on [NanoNeg] must fail");
    assert!(
        symmetry_certificate_with_spec(&prog, &conflict_cfg, &init, &next, CheckSpec::invariants_only(&[inv]), &hash_group).is_none(),
        "conflicting value + subst on [NanoNeg] must fail closed"
    );

    // (e) Parameterized instance `P(n) == INSTANCE ParamSub` with `[ParamSub]` override -> refused.
    let param_sub = r#"---- MODULE ParamSub ----
CONSTANT A
Val == A
====
"#;
    let param_root = r#"---- MODULE ParamRoot ----
CONSTANT Node
VARIABLE x
P(a) == INSTANCE ParamSub WITH A <- a
Init == x \in Node
Next == \E n \in Node : x' = P(n)!Val
Inv == x \in Node
====
"#;
    let p_prog = load_spec(&[("ParamSub.tla", param_sub), ("ParamRoot.tla", param_root)], "ParamRoot.tla");
    let p_cfg = parse_cfg("CONSTANTS\n  Node = {n1, n2}\n  Val = [ParamSub] FixedVal\nINIT Init\nNEXT Next\nINVARIANT Inv\n").unwrap();
    assert!(
        !cfg_constants_supported_with_value_defs(&p_prog, &p_cfg),
        "module-scoped override on parameterized-instance symbol must be refused"
    );
    let p_init = root_call(&p_prog, "Init");
    let p_next = root_call(&p_prog, "Next");
    let p_inv = root_call(&p_prog, "Inv");
    assert!(
        symmetry_certificate_with_spec(
            &p_prog,
            &p_cfg,
            &p_init,
            &p_next,
            CheckSpec::invariants_only(&[p_inv]),
            &[vec!["n1".into(), "n2".into()]]
        )
        .is_none(),
        "parameterized-instance module-scoped override must fail closed"
    );
}

#[test]
fn single_hop_detached_targets_and_scoped_sections_decline_certified_reductions() {
    // 1. Definition substitution targeting a module-scoped overridden def (`Safe`, `Guard`).
    let safe_tla = r#"---- MODULE Safe ----
EXTENDS Naturals
VARIABLES pc, history
F(a) == TRUE
G(a) == history = a
H(a) == TRUE
Init == pc = 0 /\ history = 0
Next == (UNCHANGED pc /\ history' = 1) \/ (F(1) /\ pc' = 1 /\ UNCHANGED history)
Inv == pc = 0
====
"#;
    let safe_prog = load_spec(&[("Safe.tla", safe_tla)], "Safe.tla");
    let safe_cfg = parse_cfg("INIT Init\nNEXT Next\nINVARIANT Inv\nCONSTANT F <- G\nCONSTANT G <- [Safe] H\n").unwrap();
    assert!(
        !cfg_constants_supported_with_value_defs(&safe_prog, &safe_cfg),
        "single-hop detached def target `F <- G; G <- [Safe] H` must fail closed"
    );
    let (init, next, inv) = (root_call(&safe_prog, "Init"), root_call(&safe_prog, "Next"), root_call(&safe_prog, "Inv"));
    assert!(
        phase_projection_with_spec(&safe_prog, &safe_cfg, &init, &next, CheckSpec::invariants_only(&[inv])).is_none(),
        "projection must decline when F <- G target G is module-scoped overridden"
    );

    // 2. Parameterized CONSTANT substitution targeting a module-scoped overridden def (`OpConst`).
    let op_const_tla = r#"---- MODULE OpConst ----
EXTENDS Naturals
VARIABLES pc, history
CONSTANT F(_)
G(a) == history = a
H(a) == TRUE
Init == pc = 0 /\ history = 0
Next == (UNCHANGED pc /\ history' = 1) \/ (F(1) /\ pc' = 1 /\ UNCHANGED history)
Inv == pc = 0
====
"#;
    let op_prog = load_spec(&[("OpConst.tla", op_const_tla)], "OpConst.tla");
    let op_cfg = parse_cfg("INIT Init\nNEXT Next\nINVARIANT Inv\nCONSTANT F <- G\nCONSTANT G <- [OpConst] H\n").unwrap();
    assert!(
        !cfg_constants_supported_with_value_defs(&op_prog, &op_cfg),
        "single-hop detached operator constant target `CONSTANT F(_); F <- G; G <- [OpConst] H` must fail closed"
    );
    let (init, next, inv) = (root_call(&op_prog, "Init"), root_call(&op_prog, "Next"), root_call(&op_prog, "Inv"));
    assert!(
        phase_projection_with_spec(&op_prog, &op_cfg, &init, &next, CheckSpec::invariants_only(&[inv])).is_none(),
        "projection must decline when operator constant target G is module-scoped overridden"
    );

    // 3. Top-level `.cfg` section carrying a module-scoped override (`INVARIANT Inv; Inv <- [ScopedSec] Always`).
    let sec_tla = r#"---- MODULE ScopedSec ----
EXTENDS Naturals
VARIABLES pc, history
Always == TRUE
Init == pc = 0 /\ history = 0
Next == (UNCHANGED pc /\ history' = 1) \/ (pc' = 1 /\ UNCHANGED history)
Inv == history = 0
====
"#;
    let sec_prog = load_spec(&[("ScopedSec.tla", sec_tla)], "ScopedSec.tla");
    let sec_cfg = parse_cfg("INIT Init\nNEXT Next\nINVARIANT Inv\nCONSTANT Inv <- [ScopedSec] Always\n").unwrap();
    assert!(
        !cfg_constants_supported_with_value_defs(&sec_prog, &sec_cfg),
        "top-level section carrying a module-scoped override must fail closed"
    );
    let (init, next, inv) = (root_call(&sec_prog, "Init"), root_call(&sec_prog, "Next"), root_call(&sec_prog, "Inv"));
    assert!(
        phase_projection_with_spec(&sec_prog, &sec_cfg, &init, &next, CheckSpec::invariants_only(&[inv])).is_none(),
        "projection must decline when INVARIANT Inv carries a module-scoped override"
    );

    // 4. Substitution targeting a module-scoped overridden builtin (`Size <- Len; Len <- [Sequences] Limit`).
    let size_tla = r#"---- MODULE SizeCheck ----
EXTENDS Sequences
VARIABLE x
CONSTANT Limit
Size(a) == 0
Init == x = 0
Next == x' = Size(<<1>>)
Inv == x = 0
====
"#;
    let size_prog = load_spec(&[("SizeCheck.tla", size_tla)], "SizeCheck.tla");
    let size_cfg =
        parse_cfg("INIT Init\nNEXT Next\nINVARIANT Inv\nCONSTANT Limit = 0\nCONSTANT Size <- Len\nCONSTANT Len <- [Sequences] Limit\n")
            .unwrap();
    assert!(
        !cfg_constants_supported_with_value_defs(&size_prog, &size_cfg),
        "detached builtin target `Size <- Len; Len <- [Sequences] Limit` must fail closed"
    );
}
