//! Certified error-equivariant partial symmetry (`PartialModel`) over fixed-domain
//! key-free `CHOOSE`, unbounded pointer-chasing `RECURSIVE` (`IterRec`), phase-correlated
//! tuples, `CASE ... [] OTHER`, and lazy `LET` bindings.

use tlx_front::cfg::parse_cfg;
use tlx_sema::{
    hir::{Expr, ExprKind, OpRef, RootSymbol},
    optimize::{equiv_symmetry_certificate_with_spec, partial_equiv_symmetry_certificate_with_spec, CheckSpec},
    Program,
};

const BASE_SPEC: &str = include_str!("../../../proofs/symmetry/PartialPointerTree.tla");
const BASE_CFG: &str = include_str!("../../../proofs/symmetry/PartialPointerTree.cfg");

fn load_and_roots(name: &str, spec: &str, inv_names: &[&str]) -> (tlx_testkit::TempDir, Program, Expr, Expr, Vec<Expr>) {
    let dir = tlx_testkit::TempDir::new("partial-equiv-sema");
    let path = dir.write(&format!("{name}.tla"), spec);
    let mut p = Program::load(&path, &[]).unwrap();
    p.resolve_all_root();
    let mut resolve = |root: &str| {
        let Some(RootSymbol::Def(id)) = p.lookup_root(root) else { panic!("missing {root}") };
        Expr::new(ExprKind::Apply { op: OpRef::Def(id), args: vec![] }, p.defs[id.idx()].span)
    };
    let init = resolve("Init");
    let next = resolve("Next");
    let invs = inv_names.iter().map(|n| resolve(n)).collect();
    (dir, p, init, next, invs)
}

fn certify_strict(name: &str, spec: &str, cfg: &str, inv_names: &[&str], groups: &[Vec<String>]) -> Option<String> {
    let (_dir, p, init, next, invs) = load_and_roots(name, spec, inv_names);
    equiv_symmetry_certificate_with_spec(&p, &parse_cfg(cfg).unwrap(), &init, &next, CheckSpec::invariants_only(&invs), groups)
}

fn certify_partial(name: &str, spec: &str, cfg: &str, inv_names: &[&str], groups: &[Vec<String>]) -> Option<String> {
    let (_dir, p, init, next, invs) = load_and_roots(name, spec, inv_names);
    partial_equiv_symmetry_certificate_with_spec(&p, &parse_cfg(cfg).unwrap(), &init, &next, CheckSpec::invariants_only(&invs), groups)
}

fn vals_3() -> Vec<Vec<String>> {
    vec![vec!["v1".into(), "v2".into(), "v3".into()]]
}

#[test]
fn pointer_tree_certifies_via_partial_model_while_strict_declines() {
    let groups = vals_3();
    // Strict total EquivSymCertificate still refuses invariant-dependent partial ops.
    assert!(
        certify_strict("PartialPointerTree", BASE_SPEC, BASE_CFG, &["TypeOk", "ChildKeysValid"], &groups).is_none(),
        "strict EquivSymCertificate must stay unchanged on invariant-dependent partial ops"
    );

    let proof = certify_partial("PartialPointerTree", BASE_SPEC, BASE_CFG, &["TypeOk", "ChildKeysValid"], &groups)
        .expect("PartialPointerTree should certify via PartialModel");
    for needle in [
        "namespace TlxOptimization.GeneratedEquivSymmetry",
        "EquivRule.PartialModel",
        "Expr.chooseKeyFree",
        "Expr.iterRec",
        "theorem certificate",
        "theorem optimization_correct",
        "theorem specification_correct",
        "theorem counterexample_lifts",
        "theorem deadlock_preserved",
        "theorem error_preserved",
        "theorem error_reachable_preserved",
        "theorem orbit_key_equivalent",
    ] {
        assert!(proof.contains(needle), "missing {needle}");
    }
    assert!(!proof.contains("sorry"), "emitted certificate must never contain sorry");
}

#[test]
fn negative_soundness_cases_fail_closed_in_partial_mode() {
    let groups = vals_3();

    // 1. Key-bearing CHOOSE (permuting a sort inside CHOOSE) MUST refuse.
    let key_choose = BASE_SPEC.replace("\\E k \\in Keys, v \\in Vals :", "\\E k \\in Keys : LET v == CHOOSE x \\in Vals : TRUE IN");
    assert!(
        certify_partial("PartialPointerTree", &key_choose, BASE_CFG, &["TypeOk", "ChildKeysValid"], &groups).is_none(),
        "CHOOSE over permuted Vals must refuse in partial mode"
    );

    // 2. Non-exhaustive CASE without OTHER MUST refuse.
    let non_exhaustive_case = BASE_SPEC.replace(
        "CASE Cardinality(keysOf'[leaf]) >= KeyMax -> \"split\"\n                   [] OTHER -> \"ready\"",
        "CASE Cardinality(keysOf'[leaf]) >= KeyMax -> \"split\"",
    );
    assert_ne!(non_exhaustive_case, BASE_SPEC);
    assert!(
        certify_partial("PartialPointerTree", &non_exhaustive_case, BASE_CFG, &["TypeOk", "ChildKeysValid"], &groups).is_none(),
        "non-exhaustive CASE without OTHER must refuse in partial mode"
    );

    // 3. Partial operations inside moved-key value-position quantifiers (\A / \E)
    //    and comprehensions (SetFilter / SetMap / FnConstruct) MUST fail closed.
    let partial_in_forall = BASE_SPEC.replace("TypeOk ==", "BadQuant == \\A v \\in Vals : Head(toSplit) = root /\\ v = v\nTypeOk ==");
    assert!(
        certify_partial("PartialPointerTree", &partial_in_forall, BASE_CFG, &["BadQuant"], &groups).is_none(),
        "partial Head inside moved-key \\A must fail closed"
    );

    let partial_in_exists = BASE_SPEC.replace("TypeOk ==", "BadQuant == \\E v \\in Vals : PivotKey(root) = 1 /\\ v = v\nTypeOk ==");
    assert!(
        certify_partial("PartialPointerTree", &partial_in_exists, BASE_CFG, &["BadQuant"], &groups).is_none(),
        "partial key-free CHOOSE inside moved-key \\E must fail closed"
    );

    let partial_in_set_filter =
        BASE_SPEC.replace("TypeOk ==", "BadQuant == {v \\in Vals : Head(toSplit) = root} \\subseteq Vals\nTypeOk ==");
    assert!(
        certify_partial("PartialPointerTree", &partial_in_set_filter, BASE_CFG, &["BadQuant"], &groups).is_none(),
        "partial Head inside moved-key SetFilter must fail closed"
    );

    let partial_in_set_map = BASE_SPEC.replace("TypeOk ==", "BadQuant == {<<v, PivotKey(root)>> : v \\in Vals} = {}\nTypeOk ==");
    assert!(
        certify_partial("PartialPointerTree", &partial_in_set_map, BASE_CFG, &["BadQuant"], &groups).is_none(),
        "partial key-free CHOOSE inside moved-key SetMap must fail closed"
    );

    let partial_in_fn_construct =
        BASE_SPEC.replace("TypeOk ==", "BadQuant == [v \\in Vals |-> Head(toSplit)] = [v \\in Vals |-> root]\nTypeOk ==");
    assert!(
        certify_partial("PartialPointerTree", &partial_in_fn_construct, BASE_CFG, &["BadQuant"], &groups).is_none(),
        "partial Head inside moved-key FnConstruct must fail closed"
    );

    // 4. Assert(...) inside partial mode MUST refuse.
    let with_assert = BASE_SPEC
        .replace("EXTENDS Naturals, Sequences, FiniteSets", "EXTENDS TLC, Naturals, Sequences, FiniteSets")
        .replace("TypeOk ==", "BadAssert == Assert(root \\in Nodes, \"bad\")\nTypeOk ==");
    assert!(
        certify_partial("PartialPointerTree", &with_assert, BASE_CFG, &["BadAssert"], &groups).is_none(),
        "Assert must refuse in partial mode"
    );
}

#[test]
fn syntactic_perturbations_certify_identically() {
    // 1. Reordered disjoint CASE arms.
    let reordered_case = BASE_SPEC.replace(
        "CASE Cardinality(keysOf'[leaf]) >= KeyMax -> \"split\"\n                   [] OTHER -> \"ready\"",
        "CASE Cardinality(keysOf'[leaf]) < KeyMax -> \"ready\"\n                   [] Cardinality(keysOf'[leaf]) >= KeyMax -> \"split\"\n                   [] OTHER -> \"ready\"",
    );
    assert_ne!(reordered_case, BASE_SPEC);
    assert!(
        certify_partial("PartialPointerTree", &reordered_case, BASE_CFG, &["TypeOk", "ChildKeysValid"], &vals_3()).is_some(),
        "reordered disjoint CASE arms must certify"
    );

    // 2. Zero-based node indices (0..MaxNode-1) vs one-based (1..MaxNode).
    let zero_based = BASE_SPEC.replace("Nodes == 1..MaxNode", "Nodes == 0..(MaxNode - 1)").replace("/\\ root = 1", "/\\ root = 0");
    assert_ne!(zero_based, BASE_SPEC);
    assert!(
        certify_partial("PartialPointerTree", &zero_based, BASE_CFG, &["TypeOk", "ChildKeysValid"], &vals_3()).is_some(),
        "0..MaxNode-1 node domain must certify"
    );

    // 3. 2-, 3-, and 4-element Vals groups.
    for (vals_cfg, group) in [
        ("Vals = {v1, v2}", vec!["v1".into(), "v2".into()]),
        ("Vals = {v1, v2, v3}", vec!["v1".into(), "v2".into(), "v3".into()]),
        ("Vals = {v1, v2, v3, v4}", vec!["v1".into(), "v2".into(), "v3".into(), "v4".into()]),
    ] {
        let cfg = BASE_CFG.replace("Vals = {v1, v2, v3}", vals_cfg);
        assert!(
            certify_partial("PartialPointerTree", BASE_SPEC, &cfg, &["TypeOk", "ChildKeysValid"], &[group]).is_some(),
            "partial cert must generalize across group size ({vals_cfg})"
        );
    }

    // 4. Helper-wrapped ParentOf(n, dummy) with extra unused argument and wrapper indirection.
    let helper_wrapped = BASE_SPEC.replace("ParentOf(n) ==", "ParentOfInner(n, dummy) ==").replace("ParentOf(n)", "ParentOfInner(n, root)");
    assert_ne!(helper_wrapped, BASE_SPEC);
    assert!(
        certify_partial("PartialPointerTree", &helper_wrapped, BASE_CFG, &["TypeOk", "ChildKeysValid"], &vals_3()).is_some(),
        "helper-wrapped ParentOf(n, dummy) must certify"
    );

    // 5. ModelValue phase tags instead of string phase tags.
    let mv_spec = BASE_SPEC
        .replace("CONSTANTS Vals, MaxNode, KeyMax, Nil", "CONSTANTS Vals, MaxNode, KeyMax, Nil, Ready, Add, Split, Find")
        .replace("\"ready\"", "Ready")
        .replace("\"add\"", "Add")
        .replace("\"split\"", "Split")
        .replace("\"find\"", "Find");
    let mv_cfg = BASE_CFG.replace("  Nil = Nil", "  Nil = Nil\n  Ready = Ready\n  Add = Add\n  Split = Split\n  Find = Find");
    assert!(
        certify_partial("PartialPointerTree", &mv_spec, &mv_cfg, &["TypeOk", "ChildKeysValid"], &vals_3()).is_some(),
        "ModelValue phase tags must certify identically to string phase tags"
    );
}

fn find_lean_bin() -> Option<std::path::PathBuf> {
    if let Ok(path) = std::env::var("PATH") {
        for dir in std::env::split_paths(&path) {
            let cand = dir.join("lean");
            if cand.is_file() {
                return Some(cand);
            }
        }
    }
    if let Ok(home) = std::env::var("HOME") {
        let elan = std::path::PathBuf::from(home).join(".elan/bin/lean");
        if elan.is_file() {
            return Some(elan);
        }
    }
    None
}

/// Build a concrete `PartialAtomOps Int` interpretation matching the `def atom*`
/// declarations emitted into `proof`, for checking concrete Lean error witnesses.
fn concrete_int_ops_lean(proof: &str) -> String {
    let mut atom_arms = String::new();
    let mut op_arms = String::new();
    let mut set_op_arms = String::new();
    let mut rel_arms = String::new();
    for line in proof.lines() {
        if let Some(rest) = line.strip_prefix("def atomSetOp") {
            if let Some((idx, op)) = rest.split_once(" : String := \"") {
                if let Some(op) = op.strip_suffix('"') {
                    if op == ".." {
                        set_op_arms.push_str(&format!(
                            "  | {idx}, [a, b] => if a <= b then some ((List.range (b - a + 1).toNat).map fun (k : Nat) => a + (k : Int)) else some []\n"
                        ));
                    }
                }
            }
        } else if let Some(rest) = line.strip_prefix("def atomOp") {
            if let Some((idx, op)) = rest.split_once(" : String := \"") {
                if let Some(op) = op.strip_suffix('"') {
                    match op {
                        "+" => op_arms.push_str(&format!("  | {idx}, [a, b] => some (a + b)\n")),
                        "-" => op_arms.push_str(&format!("  | {idx}, [a, b] => some (a - b)\n")),
                        _ => {}
                    }
                }
            }
        } else if let Some(rest) = line.strip_prefix("def atomRel") {
            if let Some((idx, op)) = rest.split_once(" : String := \"") {
                if let Some(op) = op.strip_suffix('"') {
                    match op {
                        "<" => rel_arms.push_str(&format!("  | {idx}, [a, b] => some (decide (a < b))\n")),
                        ">" => rel_arms.push_str(&format!("  | {idx}, [a, b] => some (decide (a > b))\n")),
                        "<=" => rel_arms.push_str(&format!("  | {idx}, [a, b] => some (decide (a <= b))\n")),
                        ">=" => rel_arms.push_str(&format!("  | {idx}, [a, b] => some (decide (a >= b))\n")),
                        _ => {}
                    }
                }
            }
        } else if let Some(rest) = line.strip_prefix("def atom") {
            if let Some((idx, val)) = rest.split_once(" : String := \"int:") {
                if let Some(num) = val.strip_suffix('"') {
                    atom_arms.push_str(&format!("  | {idx} => {num}\n"));
                }
            }
        }
    }
    format!(
        r#"
namespace TlxOptimization.GeneratedEquivSymmetry
open TlxOptimization EquivRule
noncomputable section
set_option linter.unusedSimpArgs false
local instance : HasNatAtom Int where
  natAtom n := Int.ofNat n
  natAtom_inj _ _ h := Int.ofNat.inj h

def testAtomVal : Nat → Int
{atom_arms}  | _ => 0

def testAtomOpP : Nat → List Int → Option Int
{op_arms}  | _, _ => none

def testAtomSetOpP : Nat → List Int → Option (List Int)
{set_op_arms}  | _, _ => none

def testAtomRelP : Nat → List Int → Option Bool
{rel_arms}  | _, _ => none

def testChooseKeyFreeP (dom : RawVal Empty Int → Prop) (pred : RawVal Empty Int → Option Bool) : Option (RawVal Empty Int) :=
  @dite _ (∃ r, dom r ∧ pred r = some true) (Classical.propDecidable _)
    (fun h => some (Classical.choose h)) (fun _ => none)

def testSem : Semantics Int where
  atomVal := testAtomVal
  boolAtom b := if b then 1 else 0
  intAtom n := n
  isTrue a := a ≠ 0
  intOf a := some a
  atomOp id xs := (testAtomOpP id xs).getD 0
  atomSetOp id xs := (testAtomSetOpP id xs).getD []
  atomSetAgg _ _ := 0
  chooseAtom _ := 0
  chooseKeyFree _ := .atom 0
  atomRel id xs := testAtomRelP id xs = some true
  atomPred _ _ := False
  atomOpP := testAtomOpP
  atomSetOpP := testAtomSetOpP
  atomSetAggP _ _ := none
  atomRelP := testAtomRelP
  chooseAtomP _ _ := none
  chooseKeyFreeP := testChooseKeyFreeP
  scanAllKeyFree _ _ := some true
  scanSomeKeyFree _ _ := some false
  scanAllActionKeyFree _ _ := (true, false)

@[simp] theorem val_asAtom_atom (a : Int) : (Val.atom (sizes := groupSizes) a).asAtom = some a := rfl
@[simp] theorem liftKeyFree_atom (a : Int) : liftKeyFree (sizes := groupSizes) (.atom a) = Val.atom a := rfl

theorem val_mem_set_iff (x : Val groupSizes Int) (xs : List (Val groupSizes Int)) :
    Val.mem x (Val.set xs) ↔ x ∈ xs := by
  change (∃ y ∈ xs.map valOut, mkVal y = x) ↔ x ∈ xs
  constructor
  · rintro ⟨y, hy, rfl⟩
    rcases List.mem_map.mp hy with ⟨v, hv, rfl⟩
    rwa [valOut_eq]
  · intro hx
    exact ⟨valOut x, List.mem_map_of_mem hx, valOut_eq x⟩

@[simp] theorem val_allKeyFree_atoms (xs : List Int) :
    (Val.set (xs.map (Val.atom (sizes := groupSizes)))).allKeyFree := by
  refine ⟨trivial, fun v hv => ?_⟩
  rw [val_mem_set_iff] at hv
  rcases List.mem_map.mp hv with ⟨a, _, rfl⟩
  rfl

@[simp] theorem val_allKeyFree_pair (a b : Int) :
    (Val.set [Val.atom (sizes := groupSizes) a, Val.atom (sizes := groupSizes) b]).allKeyFree :=
  val_allKeyFree_atoms [a, b]

@[simp] theorem range_two_atoms :
    List.map (Val.atom (sizes := groupSizes) ∘ fun k : Nat => (1 : Int) + (k : Int)) (List.range 2) =
      [Val.atom (1 : Int), Val.atom (2 : Int)] := rfl

theorem choose_gt2_none (p : RawVal Empty Int → Option Bool)
    (hp : ∀ a : Int, a = 1 ∨ a = 2 → p (.atom a) ≠ some true) :
    testChooseKeyFreeP
      (fun r => Val.mem (liftKeyFree (sizes := groupSizes) r) (Val.set [Val.atom (1 : Int), Val.atom (2 : Int)])) p = none := by
  dsimp only [testChooseKeyFreeP]
  have hno : ¬ ∃ r, Val.mem (liftKeyFree (sizes := groupSizes) r)
      (Val.set [Val.atom (1 : Int), Val.atom (2 : Int)]) ∧ p r = some true := by
    rintro ⟨r, hr, hgt⟩
    rw [val_mem_set_iff] at hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with hrx | hrx
    · have hr1 : r = .atom 1 := by
        have := congrArg Val.asAtom hrx
        cases r with
        | atom a => exact congrArg RawVal.atom (Option.some.inj this)
        | key k => exact Empty.elim k
        | err | seq _ | set _ | fn _ =>
            have hnone : (none : Option Int) = some 1 := this
            cases hnone
      exact hp 1 (Or.inl rfl) (hr1 ▸ hgt)
    · have hr2 : r = .atom 2 := by
        have := congrArg Val.asAtom hrx
        cases r with
        | atom a => exact congrArg RawVal.atom (Option.some.inj this)
        | key k => exact Empty.elim k
        | err | seq _ | set _ | fn _ =>
            have hnone : (none : Option Int) = some 2 := this
            cases hnone
      exact hp 2 (Or.inr rfl) (hr2 ▸ hgt)
  simp [hno]

def key0 : Val groupSizes Int := Val.key ⟨⟨0, by decide⟩, ⟨0, by decide⟩⟩
def key1 : Val groupSizes Int := Val.key ⟨⟨0, by decide⟩, ⟨1, by decide⟩⟩

@[simp] theorem key0_mem_group0 (mask : GroupMask GroupCount) (hm : mask ⟨0, by decide⟩ = true) :
    Val.mem key0 (Val.groupSet (sizes := groupSizes) (A := Int) mask) := by
  rw [Val.groupSet, val_mem_set_iff]
  refine List.mem_flatMap.mpr ⟨⟨0, by decide⟩, by simp, ?_⟩
  simp only [hm, ↓reduceIte]
  exact List.mem_map.mpr ⟨⟨0, by decide⟩, by simp, rfl⟩

@[simp] theorem key1_mem_group0 (mask : GroupMask GroupCount) (hm : mask ⟨0, by decide⟩ = true) :
    Val.mem key1 (Val.groupSet (sizes := groupSizes) (A := Int) mask) := by
  rw [Val.groupSet, val_mem_set_iff]
  refine List.mem_flatMap.mpr ⟨⟨0, by decide⟩, by simp, ?_⟩
  simp only [hm, ↓reduceIte]
  exact List.mem_map.mpr ⟨⟨1, by decide⟩, by simp, rfl⟩
"#
    )
}

fn verify_lean_witness(label: &str, proof: &str, witness_tail: &str) {
    let Some(lean) = find_lean_bin() else { return };
    let rules = include_str!("../src/optimize/Rules.lean");
    let ops = concrete_int_ops_lean(proof);
    let full = format!("{rules}\n{proof}\n{ops}\n{witness_tail}\nend\nend TlxOptimization.GeneratedEquivSymmetry\n");
    let dir = tlx_testkit::TempDir::new("partial-lean-witness");
    let file = dir.write(&format!("{label}.lean"), &full);
    let out = std::process::Command::new(&lean).arg("-DwarningAsError=true").arg(&file).output().unwrap();
    assert!(
        out.status.success(),
        "{label}: Lean witness check failed:\n{}\n{}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );
}

#[test]
fn action_disjunction_and_exists_model_sibling_branch_errors() {
    let cfg = "CONSTANT Vals = {a, b}\nINIT Init\nNEXT Next\nINVARIANT Inv\n";
    let groups = vec![vec!["a".into(), "b".into()]];

    let probe_disj = r#"---- MODULE Probe ----
EXTENDS Naturals
CONSTANT Vals
VARIABLES x, i
Init == /\ x \in Vals /\ i = 0
Move == /\ x' \in Vals /\ i' = IF i < 2 THEN i + 1 ELSE i
Next == Move \/ (i = 2 /\ Move /\ (CHOOSE n \in 1..2 : n > i) = 1)
Inv == x \in Vals
====
"#;

    let probe_exists_kf = r#"---- MODULE ProbeExistsKF ----
EXTENDS Naturals
CONSTANT Vals
VARIABLES x, i
Init == /\ x \in Vals /\ i = 0
Move == /\ x' \in Vals /\ i' = IF i < 2 THEN i + 1 ELSE i
Next == \E b \in 1..2 : (b = 1 /\ Move) \/ (b = 2 /\ i = 2 /\ Move /\ (CHOOSE n \in 1..2 : n > i) = 1)
Inv == x \in Vals
====
"#;

    let probe_exists_mv = r#"---- MODULE ProbeExistsMV ----
EXTENDS Naturals
CONSTANT Vals
VARIABLES x, i
Init == /\ x \in Vals /\ i = 0
Move == /\ x' \in Vals /\ i' = IF i < 2 THEN i + 1 ELSE i
Next == \E v \in Vals : (v = x /\ Move) \/ (v # x /\ i = 2 /\ Move /\ (CHOOSE n \in 1..2 : n > i) = 1)
Inv == x \in Vals
====
"#;

    let witness_disj = r#"
def st (n : Int) : State VarId groupSizes Int :=
  fun v => if v.val = 0 then key0 else Val.atom n

theorem probe_has_successor_and_step_error :
    Reachable (before testSem) (st 2) ∧
    (before testSem).next (st 2) (st 2) ∧
    (model testSem).stepErr (st 2) := by
  have h0 : (before testSem).initial (st 0) := by
    simp [before, PartialModel.concrete, model, initForm, evalActionP, evalFormP, evalFormPRec,
      evalExprPRec, evalSetPredPRec, testSem, testAtomVal, st, key0_mem_group0]
  have h01 : (before testSem).next (st 0) (st 1) := by
    simp [before, PartialModel.concrete, model, nextForm, evalActionP, evalFormP, evalFormPRec,
      evalExprPRec, evalExprListPRec, evalSetPredPRec, collectAtoms,
      testSem, testAtomVal, testAtomOpP, testAtomRelP, st, key0_mem_group0]
  have h12 : (before testSem).next (st 1) (st 2) := by
    simp [before, PartialModel.concrete, model, nextForm, evalActionP, evalFormP, evalFormPRec,
      evalExprPRec, evalExprListPRec, evalSetPredPRec, collectAtoms,
      testSem, testAtomVal, testAtomOpP, testAtomRelP, st, key0_mem_group0]
  have h22 : (before testSem).next (st 2) (st 2) := by
    simp [before, PartialModel.concrete, model, nextForm, evalActionP, evalFormP, evalFormPRec,
      evalExprPRec, evalExprListPRec, evalSetPredPRec, collectAtoms,
      testSem, testAtomVal, testAtomOpP, testAtomRelP, st, key0_mem_group0]
  have herr : (model testSem).stepErr (st 2) := by
    refine ⟨st 2, ?_⟩
    simp [model, PartialModel.stepErr, nextForm, evalActionP, evalFormP, evalFormPRec,
      evalExprPRec, evalExprListPRec, evalSetPredPRec, collectAtoms,
      testSem, testAtomVal, testAtomOpP, testAtomSetOpP, testAtomRelP, st, key0_mem_group0]
    rw [choose_gt2_none _ (by rintro a (rfl | rfl) <;> simp [push])]
    simp
  exact ⟨.step (.step (.initial h0) h01) h12, h22, herr⟩
"#;

    let witness_exists_mv = r#"
def st (n : Int) : State VarId groupSizes Int :=
  fun v => if v.val = 0 then key0 else Val.atom n

theorem probe_exists_mv_has_successor_and_step_error :
    (before testSem).next (st 2) (st 2) ∧
    (model testSem).stepErr (st 2) := by
  have hne : key1 ≠ key0 := by
    intro h
    have := Val.key_inj h
    simp [key1, key0] at this
  have h22 : (before testSem).next (st 2) (st 2) := by
    change (evalActionP testSem (st 2) (st 2) emptyEnv nextForm).1 = true
    unfold nextForm
    rw [evalActionP]
    dsimp only [evalSetPredP, evalSetPredPRec]
    rw [@decide_eq_true_eq _ (Classical.propDecidable _)]
    refine ⟨key0, key0_mem_group0 _ rfl, ?_⟩
    simp [evalActionP, evalFormP, evalFormPRec, evalExprPRec, evalExprListPRec, evalSetPredPRec,
      collectAtoms, testSem, testAtomVal, testAtomOpP, testAtomRelP, push, st, key0_mem_group0]
  have herr : (model testSem).stepErr (st 2) := by
    refine ⟨st 2, ?_⟩
    change (evalActionP testSem (st 2) (st 2) emptyEnv nextForm).2 = true
    unfold nextForm
    rw [evalActionP]
    dsimp only [evalSetPredP, evalSetPredPRec]
    rw [@decide_eq_true_eq _ (Classical.propDecidable _)]
    refine ⟨key1, key1_mem_group0 _ rfl, ?_⟩
    simp [evalActionP, evalFormP, evalFormPRec, evalExprPRec, evalExprListPRec, evalSetPredPRec,
      collectAtoms, testSem, testAtomVal, testAtomOpP, testAtomSetOpP, testAtomRelP, push, st,
      key0_mem_group0, hne]
    rw [choose_gt2_none _ (by rintro a (rfl | rfl) <;> simp [push])]
    simp
  exact ⟨h22, herr⟩
"#;

    for (name, spec, witness) in [
        ("Probe", probe_disj, Some(witness_disj)),
        ("ProbeExistsKF", probe_exists_kf, None),
        ("ProbeExistsMV", probe_exists_mv, Some(witness_exists_mv)),
    ] {
        let proof = certify_partial(name, spec, cfg, &["Inv"], &groups).unwrap_or_else(|| panic!("{name} should certify via PartialModel"));
        for needle in ["def evalActionP", "theorem init_error_preserved", "theorem error_preserved", "theorem error_reachable_preserved"] {
            assert!(proof.contains(needle), "{name}: missing {needle}");
        }
        if let Some(w) = witness {
            verify_lean_witness(name, &proof, w);
        }
    }
}

#[test]
fn constrained_partial_certificate_models_constraint_and_action_constraint_errors() {
    let groups = vec![vec!["a".into(), "b".into()]];

    // 1. State CONSTRAINT error on successor reaching i = 2.
    let spec_c = r#"---- MODULE Constrained ----
EXTENDS Naturals
CONSTANT Vals
VARIABLES x, i
Init == /\ x \in Vals /\ i = 0
Move == /\ x' \in Vals /\ i' = IF i < 2 THEN i + 1 ELSE i
Next == Move
Keep == i < 2 \/ (CHOOSE n \in 1..2 : n > i) = 1
Inv == x \in Vals
====
"#;
    let cfg_c = "CONSTANT Vals = {a, b}\nINIT Init\nNEXT Next\nINVARIANT Inv\nCONSTRAINT Keep\n";
    let (_dir, mut p, init, next, invs) = load_and_roots("Constrained", spec_c, &["Inv"]);
    let keep = {
        let Some(RootSymbol::Def(id)) = p.lookup_root("Keep") else { panic!("missing Keep") };
        Expr::new(ExprKind::Apply { op: OpRef::Def(id), args: vec![] }, p.defs[id.idx()].span)
    };
    let check_spec = CheckSpec { invariants: &invs, init_props: &[], constraints: &[keep], action_constraints: &[], action_props: &[] };
    let proof_c = partial_equiv_symmetry_certificate_with_spec(&p, &parse_cfg(cfg_c).unwrap(), &init, &next, check_spec, &groups)
        .expect("Constrained should certify via PartialModel");
    assert!(proof_c.contains("theorem constrained_error_reachable_preserved"));
    assert!(proof_c.contains("#print axioms constrained_error_reachable_preserved"));

    let witness_c = r#"
def st (n : Int) : State VarId groupSizes Int :=
  fun v => if v.val = 0 then key0 else Val.atom n

theorem constrained_models_constraint_error :
    AdmittedReachable (constrainedBefore testSem) (st 1) ∧
    (model testSem).constrainedStepErr (st 1) := by
  have h0 : (constrainedBefore testSem).initial (st 0) := by
    simp [constrainedBefore, PartialModel.constrainedConcrete, PartialModel.concrete, model,
      initForm, evalActionP, evalFormP, evalFormPRec, evalExprPRec,
      evalSetPredPRec, testSem, testAtomVal, st, key0_mem_group0]
  have hc0 : (constrainedBefore testSem).constraint (st 0) := by
    simp [constrainedBefore, PartialModel.constrainedConcrete, model, constraintForm,
      evalFormP, evalFormPRec, evalExprPRec, evalExprListPRec, collectAtoms,
      testSem, testAtomVal, testAtomRelP, st]
  have h01 : (constrainedBefore testSem).next (st 0) (st 1) := by
    simp [constrainedBefore, PartialModel.constrainedConcrete, PartialModel.concrete, model,
      nextForm, evalActionP, evalFormP, evalFormPRec, evalExprPRec, evalExprListPRec,
      evalSetPredPRec, collectAtoms, testSem, testAtomVal, testAtomOpP,
      testAtomRelP, st, key0_mem_group0]
  have hc1 : (constrainedBefore testSem).constraint (st 1) := by
    simp [constrainedBefore, PartialModel.constrainedConcrete, model, constraintForm,
      evalFormP, evalFormPRec, evalExprPRec, evalExprListPRec, collectAtoms,
      testSem, testAtomVal, testAtomRelP, st]
  have hac01 : (constrainedBefore testSem).actionConstraint (st 0) (st 1) := by
    simp [constrainedBefore, PartialModel.constrainedConcrete, model, actionConstraintForm,
      evalFormP, evalFormPRec]
  have h12 : (model testSem).concrete.next (st 1) (st 2) := by
    simp [PartialModel.concrete, model, nextForm, evalActionP, evalFormP, evalFormPRec,
      evalExprPRec, evalExprListPRec, evalSetPredPRec, collectAtoms,
      testSem, testAtomVal, testAtomOpP, testAtomRelP, st, key0_mem_group0]
  have hcerr2 : (model testSem).constraintErr (st 2) := by
    simp [PartialModel.constraintErr, model, constraintForm, evalFormP, evalFormPRec,
      evalExprPRec, evalExprListPRec, collectAtoms, testSem, testAtomVal, testAtomSetOpP,
      testAtomRelP, st]
    rw [choose_gt2_none _ (by rintro a (rfl | rfl) <;> simp [push])]
    simp
  exact ⟨.step (.initial h0 hc0) h01 hc1 hac01, Or.inr ⟨st 2, h12, Or.inr (Or.inr (Or.inl hcerr2))⟩⟩
"#;
    verify_lean_witness("Constrained", &proof_c, witness_c);

    // 2. ACTION_CONSTRAINT error on generated transition.
    let spec_ac = r#"---- MODULE ActionConstrained ----
EXTENDS Naturals
CONSTANT Vals
VARIABLES x, i
Init == /\ x \in Vals /\ i = 0
Move == /\ x' \in Vals /\ i' = IF i < 2 THEN i + 1 ELSE i
Next == Move
KeepStep == i' < 2 \/ (CHOOSE n \in 1..2 : n > i') = 1
Inv == x \in Vals
====
"#;
    let cfg_ac = "CONSTANT Vals = {a, b}\nINIT Init\nNEXT Next\nINVARIANT Inv\nACTION_CONSTRAINT KeepStep\n";
    let (_dir2, mut p2, init2, next2, invs2) = load_and_roots("ActionConstrained", spec_ac, &["Inv"]);
    let keep_step = {
        let Some(RootSymbol::Def(id)) = p2.lookup_root("KeepStep") else { panic!("missing KeepStep") };
        Expr::new(ExprKind::Apply { op: OpRef::Def(id), args: vec![] }, p2.defs[id.idx()].span)
    };
    let check_spec2 =
        CheckSpec { invariants: &invs2, init_props: &[], constraints: &[], action_constraints: &[keep_step], action_props: &[] };
    let proof_ac = partial_equiv_symmetry_certificate_with_spec(&p2, &parse_cfg(cfg_ac).unwrap(), &init2, &next2, check_spec2, &groups)
        .expect("ActionConstrained should certify via PartialModel");
    assert!(proof_ac.contains("theorem constrained_error_reachable_preserved"));
    assert!(proof_ac.contains("#print axioms constrained_error_reachable_preserved"));
}

#[test]
fn multi_bound_quantifier_evaluates_later_domains_eagerly_while_nested_stays_lazy() {
    let cfg = "CONSTANT Vals = {a, b}\nINIT Init\nNEXT Next\nINVARIANT Inv\n";
    let groups = vec![vec!["a".into(), "b".into()]];

    // 1. Single multi-bound existential: empty first domain must NOT hide second domain's CHOOSE error.
    let multi_spec = r#"---- MODULE BoundsMulti ----
EXTENDS Naturals
CONSTANT Vals
VARIABLES x, i
Init == /\ x \in Vals /\ i = 0
Move == /\ x' \in Vals /\ i' = IF i < 2 THEN i + 1 ELSE i
Next == Move \/ (i = 2 /\ \E a \in 1..(2 - i), b \in 1..(CHOOSE n \in 1..2 : n > i) : a = b /\ Move)
Inv == x \in Vals
====
"#;

    // 2. Explicitly nested single-bound existentials: empty outer domain keeps inner domain lazy (no error).
    let nested_spec = r#"---- MODULE BoundsNested ----
EXTENDS Naturals
CONSTANT Vals
VARIABLES x, i
Init == /\ x \in Vals /\ i = 0
Move == /\ x' \in Vals /\ i' = IF i < 2 THEN i + 1 ELSE i
Next == Move \/ (i = 2 /\ \E a \in 1..(2 - i) : \E b \in 1..(CHOOSE n \in 1..2 : n > i) : a = b /\ Move)
Inv == x \in Vals
====
"#;

    let multi_proof =
        certify_partial("BoundsMulti", multi_spec, cfg, &["Inv"], &groups).expect("BoundsMulti should certify via PartialModel");
    let nested_proof =
        certify_partial("BoundsNested", nested_spec, cfg, &["Inv"], &groups).expect("BoundsNested should certify via PartialModel");
    assert!(multi_proof.contains("(Form.letBind "), "multi-bound quantifier must hoist domains eagerly");
    assert!(!nested_proof.contains("(Form.letBind "), "explicitly nested quantifier must stay lazy");

    let witness_multi = r#"
def st (n : Int) : State VarId groupSizes Int :=
  fun v => if v.val = 0 then key0 else Val.atom n

theorem bounds_multi_models_second_domain_error :
    (before testSem).next (st 2) (st 2) ∧
    (model testSem).stepErr (st 2) := by
  have h22 : (before testSem).next (st 2) (st 2) := by
    simp [before, PartialModel.concrete, model, nextForm, evalActionP, evalFormP, evalFormPRec,
      evalExprPRec, evalExprListPRec, evalSetPredPRec, collectAtoms,
      testSem, testAtomVal, testAtomOpP, testAtomRelP, st, key0_mem_group0]
  have herr : (model testSem).stepErr (st 2) := by
    refine ⟨st 2, ?_⟩
    simp [model, PartialModel.stepErr, nextForm, evalActionP, evalFormP, evalFormPRec,
      evalExprP, evalExprPRec, evalExprListPRec, evalSetPredPRec, collectAtoms,
      testSem, testAtomVal, testAtomOpP, testAtomSetOpP, testAtomRelP, st, key0_mem_group0]
    rw [choose_gt2_none _ (by rintro a (rfl | rfl) <;> simp [push])]
    simp
  exact ⟨h22, herr⟩
"#;

    let witness_nested = r#"
def st (n : Int) : State VarId groupSizes Int :=
  fun v => if v.val = 0 then key0 else Val.atom n

theorem bounds_nested_keeps_inner_domain_lazy :
    (before testSem).next (st 2) (st 2) ∧
    ¬ (model testSem).stepErr (st 2) := by
  have h22 : (before testSem).next (st 2) (st 2) := by
    simp [before, PartialModel.concrete, model, nextForm, evalActionP, evalFormP, evalFormPRec,
      evalExprPRec, evalExprListPRec, evalSetPredPRec, collectAtoms,
      testSem, testAtomVal, testAtomOpP, testAtomRelP, st, key0_mem_group0]
  have hnoerr : ¬ (model testSem).stepErr (st 2) := by
    rintro ⟨t, ht⟩
    change (evalActionP testSem (st 2) t emptyEnv nextForm).2 = true at ht
    unfold nextForm at ht
    have hmem_empty : ∀ v : Val groupSizes Int, ¬ Val.mem v (Val.set ([] : List (Val groupSizes Int))) := by
      intro v hv; rw [val_mem_set_iff] at hv; cases hv
    have hempty_dom : (Val.set ([] : List (Val groupSizes Int))).isSet := trivial
    have hmatch_snd : ∀ b : Bool,
        (match (some b : Option Bool) with
          | some true => (true, false)
          | some false => (false, false)
          | none => (false, true)).snd = false := by
      intro b; cases b <;> rfl
    simp [evalActionP, evalFormP, evalFormPRec, evalExprP, evalExprPRec, evalExprListPRec,
      evalSetPredP, evalSetPredPRec, collectAtoms, testSem, testAtomVal, testAtomOpP,
      testAtomSetOpP, testAtomRelP, st, val_asAtom_atom, hempty_dom, hmatch_snd, hmem_empty] at ht
  exact ⟨h22, hnoerr⟩
"#;

    verify_lean_witness("BoundsMulti", &multi_proof, witness_multi);
    verify_lean_witness("BoundsNested", &nested_proof, witness_nested);

    // 3. Multi-bound SetMap also hoists domains eagerly via Expr.letBind.
    let setmap_spec = r#"---- MODULE BoundsSetMap ----
EXTENDS Naturals
CONSTANT Vals
VARIABLES x, i
Init == /\ x \in Vals /\ i = 0
Move == /\ x' \in Vals /\ i' = IF i < 2 THEN i + 1 ELSE i
Next == Move
Inv == x \in Vals /\ (i < 2 \/ {a + b : a \in 1..(2 - i), b \in 1..(CHOOSE n \in 1..2 : n > i)} = {})
====
"#;
    let setmap_proof =
        certify_partial("BoundsSetMap", setmap_spec, cfg, &["Inv"], &groups).expect("BoundsSetMap should certify via PartialModel");
    assert!(setmap_proof.contains("(Expr.letBind "), "multi-bound SetMap must hoist domains eagerly");
}

#[test]
fn subseq_endpoint_errors_and_empty_slice_match_runtime() {
    let cfg = "CONSTANT Vals = {a, b}\nINIT Init\nNEXT Next\nINVARIANT Inv\n";
    let groups = vec![vec!["a".into(), "b".into()]];

    // 1. Out-of-bounds SubSeq (hi > Len(s)) must trigger obsErr in PartialModel.
    let slice_spec = r#"---- MODULE Slice ----
EXTENDS Naturals, Sequences
CONSTANT Vals
VARIABLES x, i
Init == /\ x \in Vals /\ i = 0
Next == /\ x' \in Vals /\ i' = IF i < 2 THEN i + 1 ELSE i
Inv == i < 2 \/ SubSeq(<<x>>, 1, i) = <<x>>
====
"#;
    let slice_proof = certify_partial("Slice", slice_spec, cfg, &["Inv"], &groups).expect("Slice should certify via PartialModel");

    // 2. Inverted endpoints (lo > hi) must still succeed with empty sequence even when lo > Len(s).
    let empty_spec = r#"---- MODULE SliceEmpty ----
EXTENDS Naturals, Sequences
CONSTANT Vals
VARIABLES x, i
Init == /\ x \in Vals /\ i = 0
Next == /\ x' \in Vals /\ i' = IF i < 2 THEN i + 1 ELSE i
Inv == i < 2 \/ SubSeq(<<x>>, i, 1) = << >>
====
"#;
    let empty_proof =
        certify_partial("SliceEmpty", empty_spec, cfg, &["Inv"], &groups).expect("SliceEmpty should certify via PartialModel");

    let witness_slice = r#"
def st (n : Int) : State VarId groupSizes Int :=
  fun v => if v.val = 0 then key0 else Val.atom n

theorem slice_models_oob_obs_error :
    ¬ (model testSem).obsErr (st 1) ∧
    (model testSem).obsErr (st 2) := by
  constructor
  · simp [model, PartialModel.obsErr, obsForm, evalFormP, evalFormPRec, evalExprPRec,
      evalExprListPRec, collectAtoms, Val.subseqP, Val.seqElems_seq, val_asAtom_atom,
      testSem, testAtomVal, testAtomRelP, st]
  · simp [model, PartialModel.obsErr, obsForm, evalFormP, evalFormPRec, evalExprPRec,
      evalExprListPRec, collectAtoms, Val.subseqP, Val.seqElems_seq, val_asAtom_atom,
      testSem, testAtomVal, testAtomRelP, st]
"#;

    let witness_empty = r#"
def st (n : Int) : State VarId groupSizes Int :=
  fun v => if v.val = 0 then key0 else Val.atom n

theorem slice_empty_preserves_inverted_bounds_success :
    (before testSem).safe (st 2) ∧
    ¬ (model testSem).obsErr (st 2) := by
  constructor
  · simp [before, PartialModel.concrete, model, obsForm, evalFormP, evalFormPRec, evalExprPRec,
      evalExprListPRec, collectAtoms, Val.subseqP, Val.seqElems_seq, val_asAtom_atom,
      testSem, testAtomVal, testAtomRelP, st]
  · simp [model, PartialModel.obsErr, obsForm, evalFormP, evalFormPRec, evalExprPRec,
      evalExprListPRec, collectAtoms, Val.subseqP, Val.seqElems_seq, val_asAtom_atom,
      testSem, testAtomVal, testAtomRelP, st]
"#;

    verify_lean_witness("Slice", &slice_proof, witness_slice);
    verify_lean_witness("SliceEmpty", &empty_proof, witness_empty);

    // 3. Multi-level EXCEPT path keys hoist eagerly via Expr.letBind; wrong-type field EXCEPT on Seq refuses.
    let except_multi = r#"---- MODULE ExceptMultiPath ----
EXTENDS Naturals
CONSTANT Vals
VARIABLES x, i, f
Init == x \in Vals /\ i = 0 /\ f = [k \in 1..1 |-> [m \in 1..1 |-> 0]]
Next == x' \in Vals /\ i' = (IF i < 2 THEN i + 1 ELSE i) /\ f' = f
Inv == i < 2 \/ [f EXCEPT ![99][CHOOSE n \in 1..2 : n > i] = 1] = f
====
"#;
    let except_proof =
        certify_partial("ExceptMultiPath", except_multi, cfg, &["Inv"], &groups).expect("ExceptMultiPath should certify via PartialModel");
    assert!(except_proof.contains("(Expr.letBind "), "multi-level EXCEPT must hoist path keys eagerly");

    let bad_field_except = r#"---- MODULE BadFieldExcept ----
EXTENDS Naturals
CONSTANT Vals
VARIABLES x, s
Init == x \in Vals /\ s = <<1>>
Next == x' \in Vals /\ s' = [s EXCEPT !.a = 2]
Inv == x \in Vals
====
"#;
    assert!(
        certify_partial("BadFieldExcept", bad_field_except, cfg, &["Inv"], &groups).is_none(),
        "ExceptKey::Field on a sequence must fail closed in partial mode"
    );
}

#[test]
fn lazy_fn_setfilter_and_sparse_except_fail_closed() {
    let cfg = "CONSTANT Vals = {a, b}\nINIT Init\nNEXT Next\nINVARIANT Inv\n";
    let cfg_nil = "CONSTANT Vals = {a, b}\nCONSTANT Nil = Nil\nINIT Init\nNEXT Next\nINVARIANT Inv\n";
    let groups = vec![vec!["a".into(), "b".into()]];

    // 1. Partial body inside FnConstruct (evaluated lazily under FnApp/KeepLazy at runtime) must fail closed.
    let point_spec = r#"---- MODULE Point ----
EXTENDS Naturals
CONSTANT Vals
VARIABLES x, i
Init == /\ x \in Vals /\ i = 0
Entry(n) == <<1>>[n]
AtFirst == [n \in 1..2 |-> Entry(n)][1]
Next == /\ x' \in Vals /\ i' = AtFirst
Inv == i = 0
====
"#;
    assert!(
        certify_partial("Point", point_spec, cfg, &["Inv"], &groups).is_none(),
        "FnConstruct with non-total body in FnApp head must refuse in partial mode"
    );

    // 1b. Non-plain domain FnConstruct (SUBSET) is lazy even outside FnApp -> must fail closed.
    let lazy_dom_fn = r#"---- MODULE LazyDomFn ----
EXTENDS Naturals, FiniteSets
CONSTANT Vals
VARIABLES x, i
Init == /\ x \in Vals /\ i = 0
Next == /\ x' \in Vals /\ i' = IF DOMAIN [S \in SUBSET {1, 2} |-> <<1>>[Cardinality(S)]] = SUBSET {1, 2} THEN 1 ELSE 0
Inv == i = 0
====
"#;
    assert!(
        certify_partial("LazyDomFn", lazy_dom_fn, cfg, &["Inv"], &groups).is_none(),
        "FnConstruct over non-plain domain with partial body must refuse in partial mode"
    );

    // 2. Partial predicate inside SetFilter (lazy over SUBSET / Cartesian sets) must fail closed.
    let filter_spec = r#"---- MODULE LazyFilter ----
EXTENDS Naturals, FiniteSets
CONSTANT Vals
VARIABLES x, i
Init == /\ x \in Vals /\ i = 0
Next == /\ x' \in Vals /\ i' = IF {1} \in {S \in SUBSET {1, 2} : <<1>>[Cardinality(S)] = 1} THEN 1 ELSE 0
Inv == i = 0
====
"#;
    assert!(
        certify_partial("LazyFilter", filter_spec, cfg, &["Inv"], &groups).is_none(),
        "SetFilter with non-total predicate must refuse in partial mode"
    );

    // 3. Non-integer absent key (`Nil`) on an integer-keyed function (enumerated `{2, 4}` vs interval `1..2`)
    // has representation-dependent runtime EXCEPT semantics and must fail closed.
    let sparse_spec = r#"---- MODULE Sparse ----
EXTENDS Naturals
CONSTANTS Vals, Nil
VARIABLES x, i
Init == /\ x \in Vals /\ i = 0
Table == [k \in {2, 4} |-> i]
Next == /\ x' \in Vals /\ i' = IF [Table EXCEPT ![Nil] = 1] = Table THEN 1 ELSE 0
Inv == i = 0
====
"#;
    assert!(
        certify_partial("Sparse", sparse_spec, cfg_nil, &["Inv"], &groups).is_none(),
        "EXCEPT with non-integer key on integer-domain function must refuse in partial mode"
    );
}

#[test]
fn init_post_assignment_guard_short_circuits_while_pre_assignment_enumerates() {
    let cfg = "CONSTANT Vals = {a, b}\nINIT Init\nNEXT Next\nINVARIANT Inv\n";
    let groups = vec![vec!["a".into(), "b".into()]];

    // 1. Post-assignment Init guard: once every state variable is assigned, runtime Init switches to
    // short-circuiting predicate evaluation (`self.test`), so `i = 0 \/ Head(s) = 1` does NOT raise
    // an initialization error when `i = 0` and `s = <<>>`.
    let post_guard_spec = r#"---- MODULE InitPostGuard ----
EXTENDS Naturals, Sequences
CONSTANT Vals
VARIABLES x, i, s
Init == /\ x \in Vals /\ i = 0 /\ s = << >> /\ (i = 0 \/ Head(s) = 1)
Next == /\ x' \in Vals /\ i' = i /\ s' = s
Inv == x \in Vals
====
"#;
    let post_proof =
        certify_partial("InitPostGuard", post_guard_spec, cfg, &["Inv"], &groups).expect("InitPostGuard should certify via PartialModel");
    assert!(
        post_proof.contains("(Form.ofExpr (Expr.ofForm "),
        "post-assignment Init guard must lower to short-circuiting Form.ofExpr (Expr.ofForm ...)"
    );

    let witness_post = r#"
def s0 : State VarId groupSizes Int :=
  fun v =>
    if v.val = 0 then key0
    else if v.val = 1 then Val.atom 0
    else Val.seq []

theorem init_post_guard_admits_initial_without_error :
    (before testSem).initial s0 ∧
    ∀ st, ¬ (model testSem).initErr st := by
  have hinit : (before testSem).initial s0 := by
    simp [before, PartialModel.concrete, model, initForm, evalActionP, evalFormP, evalFormPRec,
      evalExprP, evalExprPRec, evalExprListPRec, evalSetPredP, evalSetPredPRec,
      val_asAtom_atom, testSem, testAtomVal, s0, key0_mem_group0]
  have hnoerr : ∀ st, ¬ (model testSem).initErr st := by
    intro st hst
    change (evalActionP testSem st st emptyEnv initForm).2 = true at hst
    unfold initForm at hst
    have hmatch : ∀ b : Bool,
        (match (some b : Option Bool) with
          | some true => (true, false)
          | some false => (false, false)
          | none => (false, true)) = (b, false) := by
      intro b; cases b <;> rfl
    by_cases hi : st 1 = Val.atom 0
    · simp [evalActionP, evalFormP, evalFormPRec, evalExprP, evalExprPRec, evalExprListPRec,
        evalSetPredP, evalSetPredPRec, val_asAtom_atom, testSem, testAtomVal, hmatch, hi] at hst
    · simp [evalActionP, evalFormP, evalFormPRec, evalExprP, evalExprPRec, evalExprListPRec,
        evalSetPredP, evalSetPredPRec, val_asAtom_atom, testSem, testAtomVal, hmatch, hi] at hst
  exact ⟨hinit, hnoerr⟩
"#;
    verify_lean_witness("InitPostGuard", &post_proof, witness_post);

    // 2. Pre-assignment Init disjunction: while at least one variable (`i`) is still unassigned,
    // runtime Init enumerates BOTH disjuncts (`enumerate/junction.rs`), so an enabled left arm does
    // NOT mask an error in the right arm.
    let pre_disj_spec = r#"---- MODULE InitPreDisj ----
EXTENDS Naturals
CONSTANT Vals
VARIABLES x, i
Init == /\ x \in Vals /\ (x \in Vals \/ (CHOOSE n \in 1..2 : n > 2) = 1) /\ i = 0
Next == /\ x' \in Vals /\ i' = i
Inv == x \in Vals
====
"#;
    let pre_proof =
        certify_partial("InitPreDisj", pre_disj_spec, cfg, &["Inv"], &groups).expect("InitPreDisj should certify via PartialModel");
    assert!(
        !pre_proof.contains("(Form.ofExpr (Expr.ofForm "),
        "pre-assignment Init disjunction must remain enumerative (not wrapped in Form.ofExpr)"
    );

    let witness_pre = r#"
def s0 : State VarId groupSizes Int :=
  fun v => if v.val = 0 then key0 else Val.atom 0

theorem init_pre_disj_models_sibling_init_error :
    (model testSem).initErr s0 := by
  change (evalActionP testSem s0 s0 emptyEnv initForm).2 = true
  unfold initForm
  simp [evalActionP, evalFormP, evalFormPRec, evalExprP, evalExprPRec, evalExprListPRec,
    evalSetPredP, evalSetPredPRec, collectAtoms, testSem, testAtomVal, testAtomSetOpP,
    testAtomRelP, s0, key0_mem_group0]
  rw [choose_gt2_none _ (by rintro a (rfl | rfl) <;> simp [push])]
  simp
"#;
    verify_lean_witness("InitPreDisj", &pre_proof, witness_pre);

    // 3. Mixed Init branch (one disjunct assigns all vars, the other does not) followed by a partial
    // guard must refuse certification because whether enumeration or short-circuiting runs depends
    // on the branch taken.
    let mixed_init_spec = r#"---- MODULE InitMixed ----
EXTENDS Naturals, Sequences
CONSTANT Vals
VARIABLES x, i, s
Init == /\ ((x \in Vals /\ i = 0 /\ s = << >>) \/ (x \in Vals /\ s = << >>)) /\ (x \in Vals \/ Head(s) = 1) /\ i = 0
Next == /\ x' \in Vals /\ i' = i /\ s' = s
Inv == x \in Vals
====
"#;
    assert!(
        certify_partial("InitMixed", mixed_init_spec, cfg, &["Inv"], &groups).is_none(),
        "mixed Init assignment path followed by partial disjunction must refuse"
    );

    // 4. PartialPointerTree fixture with an extra post-assignment guard `/\ (op = "ready" \/ Head(toSplit) = root)`
    // certifies via PartialModel and lowers the trailing guard as short-circuiting predicate.
    let base_src = include_str!("../../../proofs/symmetry/PartialPointerTree.tla");
    let guarded_src = base_src.replace("/\\ toSplit = <<>>", "/\\ toSplit = <<>>\n  /\\ (op = \"ready\" \\/ Head(toSplit) = root)");
    assert_ne!(guarded_src, base_src, "expected to patch PartialPointerTree Init");
    let tree_cfg = include_str!("../../../proofs/symmetry/PartialPointerTree.cfg");
    let tree_groups = vec![vec!["v1".into(), "v2".into(), "v3".into()]];
    let tree_proof = certify_partial("PartialPointerTree", &guarded_src, tree_cfg, &["TypeOk", "ChildKeysValid"], &tree_groups)
        .expect("PartialPointerTree with post-assignment Init guard should certify");
    assert!(
        tree_proof.contains("(Form.ofExpr (Expr.ofForm "),
        "PartialPointerTree post-assignment Init guard must lower via Form.ofExpr (Expr.ofForm ...)"
    );

    // 5. Reusing the same guard operator in two Init branches — one after all vars are assigned
    // (predicate mode) and one before all vars are assigned (enumerative mode) — lowers each
    // occurrence according to its own recorded InitEvalPlan node (exactly one Form.ofExpr wrap).
    let shared_guard_spec = r#"---- MODULE InitSharedGuard ----
EXTENDS Naturals, Sequences
CONSTANT Vals
VARIABLES x, i, s
Guard == x \in Vals \/ (CHOOSE n \in 1..2 : n > 2) = 1
Init ==
  \/ (x \in Vals /\ i = 0 /\ s = << >> /\ Guard)
  \/ (x \in Vals /\ Guard /\ i = 1 /\ s = << >>)
Next == /\ x' \in Vals /\ i' = i /\ s' = s
Inv == x \in Vals
====
"#;
    let shared_proof = certify_partial("InitSharedGuard", shared_guard_spec, cfg, &["Inv"], &groups)
        .expect("InitSharedGuard should certify via PartialModel");
    assert_eq!(
        shared_proof.matches("(Form.ofExpr (Expr.ofForm ").count(),
        1,
        "shared Init guard must lower once as Predicate and once as enumerative action"
    );
}
