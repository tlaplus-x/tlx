use std::collections::{BTreeMap, BTreeSet};

use tlx_front::cfg::{parse_cfg, Config};

use super::const_info::{collect_raw_const_info, SubstAcyclicity, MAX_SUBST_DEPTH};
use super::{collect_const_info, CheckEnv, ConstInfo, InitEvalPlan, Shape, TotalityChecker, MAX_STEPS};
use crate::hir::{ConstId, Expr, ExprKind, OpRef, RootSymbol, Span, VarId};
use crate::optimize::phase::equiv_sym::validate_typed_groups;
use crate::optimize::phase::sym_norm::SymNormalizer;
use crate::optimize::phase::{CheckSpec, SymGroup};
use crate::Program;

fn raw_subst_map<'a>(program: &Program, cfg: &'a Config) -> BTreeMap<ConstId, ConstInfo<'a>> {
    collect_raw_const_info(program, cfg)
}

#[test]
fn collect_const_info_caches_deep_dag_and_drops_cycles_and_excess_depth() {
    // 30-level acyclic doubling DAG: D_i == C_{i+1} + C_{i+1} (2^29 uncached paths).
    let levels = 30usize;
    let mut tla = String::from("---- MODULE SubstDag ----\nEXTENDS Naturals\nCONSTANT ");
    tla.push_str(&(0..levels).map(|i| format!("C{i}")).collect::<Vec<_>>().join(", "));
    tla.push_str("\nVARIABLE x\n");
    for i in 0..(levels - 1) {
        tla.push_str(&format!("D{i} == C{} + C{}\n", i + 1, i + 1));
    }
    tla.push_str(&format!("D{} == 1\nInit == x = 0\nNext == x' = x\n====\n", levels - 1));
    let mut cfg_src = String::from("INIT Init\nNEXT Next\nCONSTANTS\n");
    for i in 0..levels {
        cfg_src.push_str(&format!("  C{i} <- D{i}\n"));
    }
    let dir = tlx_testkit::TempDir::with_spec("subst-dag", &tla, &cfg_src);
    let program = Program::load(&dir.join("SubstDag.tla"), &[]).unwrap();
    let cfg = parse_cfg(&cfg_src).unwrap();
    let raw = raw_subst_map(&program, &cfg);
    let mut checker = SubstAcyclicity::new(&program, &raw);
    for id in raw.keys().copied() {
        assert!(checker.is_acyclic(id));
    }
    assert!(checker.work_used() < 300, "memoized 30-level DAG should take O(levels) work, got {}", checker.work_used());
    assert_eq!(collect_const_info(&program, &cfg).len(), levels, "all 30 acyclic levels must be retained");

    // Cyclic substitution `A <- DA`, `DA == B`, `B <- DB`, `DB == A` must be dropped.
    let cyc_tla =
        "---- MODULE SubstCycle ----\nCONSTANT A, B, Good\nVARIABLE x\nDA == B\nDB == A\nDGood == 1\nInit == x = 0\nNext == x' = x\n====\n";
    let cyc_cfg = "INIT Init\nNEXT Next\nCONSTANTS\n  A <- DA\n  B <- DB\n  Good <- DGood\n";
    let dir = tlx_testkit::TempDir::with_spec("subst-cycle", cyc_tla, cyc_cfg);
    let program = Program::load(&dir.join("SubstCycle.tla"), &[]).unwrap();
    let cfg = parse_cfg(cyc_cfg).unwrap();
    let info = collect_const_info(&program, &cfg);
    assert_eq!(info.len(), 1, "only acyclic Good should remain, got {}", info.len());

    // 35-level chain exceeds MAX_SUBST_DEPTH (32): deepest 31 survive, top 4 are dropped.
    let deep = 35usize;
    let mut deep_tla = String::from("---- MODULE SubstDeep ----\nCONSTANT ");
    deep_tla.push_str(&(0..deep).map(|i| format!("C{i}")).collect::<Vec<_>>().join(", "));
    deep_tla.push_str("\nVARIABLE x\n");
    for i in 0..(deep - 1) {
        deep_tla.push_str(&format!("D{i} == C{}\n", i + 1));
    }
    deep_tla.push_str(&format!("D{} == 1\nInit == x = 0\nNext == x' = x\n====\n", deep - 1));
    let mut deep_cfg = String::from("INIT Init\nNEXT Next\nCONSTANTS\n");
    for i in 0..deep {
        deep_cfg.push_str(&format!("  C{i} <- D{i}\n"));
    }
    let dir = tlx_testkit::TempDir::with_spec("subst-deep", &deep_tla, &deep_cfg);
    let program = Program::load(&dir.join("SubstDeep.tla"), &[]).unwrap();
    let cfg = parse_cfg(&deep_cfg).unwrap();
    assert_eq!(collect_const_info(&program, &cfg).len(), MAX_SUBST_DEPTH - 1);

    // Long 2,000-level acyclic chain: iterative explicit stack uses O(N) work without
    // stack overflow and preserves the valid MAX_SUBST_DEPTH - 1 shorter suffix.
    let long = 2_000usize;
    let mut long_tla = String::from("---- MODULE SubstLong ----\nCONSTANT ");
    long_tla.push_str(&(0..long).map(|i| format!("C{i}")).collect::<Vec<_>>().join(", "));
    long_tla.push_str("\nVARIABLE x\n");
    for i in 0..(long - 1) {
        long_tla.push_str(&format!("D{i} == C{}\n", i + 1));
    }
    long_tla.push_str(&format!("D{} == 1\nInit == x = 0\nNext == x' = x\n====\n", long - 1));
    let mut long_cfg = String::from("INIT Init\nNEXT Next\nCONSTANTS\n");
    for i in 0..long {
        long_cfg.push_str(&format!("  C{i} <- D{i}\n"));
    }
    let dir = tlx_testkit::TempDir::with_spec("subst-long", &long_tla, &long_cfg);
    let program = Program::load(&dir.join("SubstLong.tla"), &[]).unwrap();
    let cfg = parse_cfg(&long_cfg).unwrap();
    let raw = raw_subst_map(&program, &cfg);
    let mut checker = SubstAcyclicity::new(&program, &raw);
    let kept = raw.keys().copied().filter(|&id| checker.is_acyclic(id)).count();
    assert_eq!(kept, MAX_SUBST_DEPTH - 1);
    assert!(checker.work_used() < 12_000, "2000-level chain should use linear work, got {}", checker.work_used());
    assert_eq!(collect_const_info(&program, &cfg).len(), MAX_SUBST_DEPTH - 1);
}

#[test]
fn subst_acyclicity_charges_cached_dep_merges_and_cached_height_edges() {
    // 8 leaf constants L0..L7 and 16 constants A0..A15 whose definitions D0..D15
    // all call `Shared` (`<<L0, ..., L7>>`). After D0 scans `Shared` and caches
    // its 8-element dep set + L0..L7 heights, D1..D15 hit cached `def_const_deps`
    // (charging 8 per merge) and cached `heights` (charging 1 per edge).
    let mut tla = String::from("---- MODULE SubstCacheBudget ----\nCONSTANT ");
    let leaves: Vec<String> = (0..8).map(|i| format!("L{i}")).collect();
    let callers: Vec<String> = (0..16).map(|i| format!("A{i}")).collect();
    tla.push_str(&leaves.iter().chain(&callers).cloned().collect::<Vec<_>>().join(", "));
    tla.push_str("\nVARIABLE x\nShared == <<");
    tla.push_str(&leaves.join(", "));
    tla.push_str(">>\n");
    for i in 0..16 {
        tla.push_str(&format!("D{i} == Shared\n"));
    }
    tla.push_str("Init == x = 0\nNext == x' = x\n====\n");
    let mut cfg_src = String::from("INIT Init\nNEXT Next\nCONSTANTS\n");
    for l in &leaves {
        cfg_src.push_str(&format!("  {l} = 1\n"));
    }
    for i in 0..16 {
        cfg_src.push_str(&format!("  A{i} <- D{i}\n"));
    }
    let dir = tlx_testkit::TempDir::with_spec("subst-cache-budget", &tla, &cfg_src);
    let program = Program::load(&dir.join("SubstCacheBudget.tla"), &[]).unwrap();
    let cfg = parse_cfg(&cfg_src).unwrap();
    let raw = raw_subst_map(&program, &cfg);

    // Budget 45 suffices to validate `A0` (scanning `Shared`, caching its 8 deps, and
    // caching `L0..L7` heights), then exhausts on subsequent cached merges / cached height edges.
    let mut tight = SubstAcyclicity::with_budget(&program, &raw, 45);
    let a0 = ConstId(8);
    assert!(tight.is_acyclic(a0), "A0 should succeed and populate caches");
    let mut accepted = 1usize;
    for idx in 9..24 {
        if tight.is_acyclic(ConstId(idx)) {
            accepted += 1;
        }
    }
    assert!(accepted < 4, "cached dep merges and cached height edges must consume budget (accepted {accepted}/16)");
    assert_eq!(tight.budget, 0);

    // Sharing `D0` directly across `A0..A15` hits both `deps_of_def` cache and `heights` cache:
    // each `A_i` still charges 1 root + 1 cached `deps_of_def` + 8 cached `heights` edges = 10 work.
    let mut shared_cfg = String::from("INIT Init\nNEXT Next\nCONSTANTS\n");
    for l in &leaves {
        shared_cfg.push_str(&format!("  {l} = 1\n"));
    }
    for i in 0..16 {
        shared_cfg.push_str(&format!("  A{i} <- D0\n"));
    }
    let shared_cfg = parse_cfg(&shared_cfg).unwrap();
    let shared_raw = raw_subst_map(&program, &shared_cfg);
    let mut edge_tight = SubstAcyclicity::with_budget(&program, &shared_raw, 60);
    assert!(edge_tight.is_acyclic(a0));
    let shared_accepted = (9..24).filter(|&idx| edge_tight.is_acyclic(ConstId(idx))).count();
    assert!(shared_accepted < 5, "cached height edges on shared D0 must consume budget (accepted {shared_accepted}/15)");
}

fn with_totality_fixture<R>(
    name: &str,
    tla: &str,
    cfg_src: &str,
    typed_groups: &[SymGroup],
    f: impl FnOnce(&TotalityChecker<'_>, &Program, &mut SymNormalizer<'_>, &Expr, &Expr, &Expr) -> R,
) -> R {
    let dir = tlx_testkit::TempDir::with_spec(name, tla, cfg_src);
    let mut program = Program::load(&dir.join(format!("{name}.tla")), &[]).unwrap();
    program.resolve_all_root();
    assert!(program.take_errors().is_empty(), "resolve errors in {name}");
    let cfg = parse_cfg(cfg_src).unwrap();
    let (groups, all_keys) = validate_typed_groups(typed_groups).unwrap();
    let root_call = |sym: &str| {
        let Some(RootSymbol::Def(id)) = program.lookup_resolved_root(sym) else {
            panic!("missing def {sym}");
        };
        Expr::new(ExprKind::Apply { op: OpRef::Def(id), args: vec![] }, program.defs[id.idx()].span)
    };
    let mut norm = SymNormalizer::for_equiv_with_config(&program, &cfg);
    let init = norm.normalize(&root_call("Init")).expect("normalize Init");
    let next = norm.normalize_with_current_state(&root_call("Next")).expect("normalize Next");
    let inv = norm.normalize(&root_call("Inv")).expect("normalize Inv");
    let const_info = collect_const_info(&program, &cfg);
    let checker =
        TotalityChecker::with_const_info_and_rec_ops(&program, &groups, &all_keys, const_info, &init, &next, None, norm.rec_ops.clone());
    f(&checker, &program, &mut norm, &init, &next, &inv)
}

fn build_totality_checker(name: &str, tla: &str, cfg_src: &str, typed_groups: &[SymGroup]) -> (Vec<Shape>, bool) {
    with_totality_fixture(name, tla, cfg_src, typed_groups, |checker, _, _, init, next, inv| {
        let ok = checker.check_all_with_spec(init, next, CheckSpec::invariants_only(std::slice::from_ref(inv)), &[]);
        (checker.var_shapes().to_vec(), ok)
    })
}

#[test]
fn demorgan_negated_forall_choose_positive_perturbations_and_negative_controls() {
    let cfg = "CONSTANTS\n  Proc = {p1, p2}\n  Inputs = {i1, i2}\n  NotAnInput = NotAnInput\nINIT Init\nNEXT Next\nINVARIANT Inv\n";
    let groups = [SymGroup::model(vec!["i1".into(), "i2".into()])];

    let make_spec = |choose_rhs: &str| {
        format!(
            r#"---- MODULE DeMorganChoose ----
CONSTANTS Proc, Inputs, NotAnInput
VARIABLES output, chosen
Init == output = [p \in Proc |-> NotAnInput] /\ chosen = NotAnInput
Step(p, v) ==
  /\ output[p] = NotAnInput
  /\ output' = [output EXCEPT ![p] = v]
  /\ chosen' = {choose_rhs}
Next == \E p \in Proc, v \in Inputs : Step(p, v)
Inv == chosen \in Inputs \cup {{NotAnInput}}
====
"#
        )
    };

    // 1. Canonical HDiskSynod shape: `flag \/ (\A p \in Proc : ~(out'[p] # None))`
    let (_, ok) = build_totality_checker(
        "DeMorganChoose",
        &make_spec(
            "IF chosen # NotAnInput \\/ (\\A q \\in Proc : ~(output'[q] # NotAnInput)) THEN chosen ELSE output'[CHOOSE q \\in Proc : output'[q] # NotAnInput]",
        ),
        cfg,
        &groups,
    );
    assert!(ok, "De Morgan negated-forall with ~(x # None) must pass TotalityChecker");

    // 2. Equivalent spelling perturbation: `~(out'[q] = None)` vs `out'[q] # None` and reversed operand order.
    let (_, ok) = build_totality_checker(
        "DeMorganChoose",
        &make_spec(
            "IF chosen # NotAnInput \\/ (\\A q \\in Proc : output'[q] = NotAnInput) THEN chosen ELSE output'[CHOOSE q \\in Proc : ~(NotAnInput = output'[q])]",
        ),
        cfg,
        &groups,
    );
    assert!(ok, "Equivalent ~(a = b) / b # a negation must pass TotalityChecker");

    // 3. Unprimed standalone `\A p \in Proc : output[p] = NotAnInput`.
    let (_, ok) = build_totality_checker(
        "DeMorganChoose",
        &make_spec("IF \\A q \\in Proc : output[q] = NotAnInput THEN chosen ELSE output[CHOOSE q \\in Proc : output[q] # NotAnInput]"),
        cfg,
        &groups,
    );
    assert!(ok, "Unprimed standalone negated-forall CHOOSE must pass TotalityChecker");

    // 4. CASE OTHER arm after `\A q \in Proc : ~(output'[q] # NotAnInput)`.
    let (_, ok) = build_totality_checker(
        "DeMorganChoose",
        &make_spec(
            "CASE (\\A q \\in Proc : ~(output'[q] # NotAnInput)) -> chosen [] OTHER -> output'[CHOOSE q \\in Proc : output'[q] # NotAnInput]",
        ),
        cfg,
        &groups,
    );
    assert!(ok, "CASE OTHER after negated-forall arm must pass TotalityChecker");

    // 5. NEGATIVE SOUNDNESS CONTROL: conjunction (`/\`) instead of disjunction (`\/`) in IF condition.
    // Entering ELSE may happen via `chosen = NotAnInput` while `\A q : ~(output'[q] # NotAnInput)` still holds!
    let (_, bad_and) = build_totality_checker(
        "DeMorganChoose",
        &make_spec(
            "IF chosen # NotAnInput /\\ (\\A q \\in Proc : ~(output'[q] # NotAnInput)) THEN chosen ELSE output'[CHOOSE q \\in Proc : output'[q] # NotAnInput]",
        ),
        cfg,
        &groups,
    );
    assert!(!bad_and, "Conjunction in IF guard must be REJECTED by TotalityChecker");

    // 6. NEGATIVE SOUNDNESS CONTROL: wrong polarity (`\A q : output'[q] # NotAnInput` negated gives `\E q : output'[q] = NotAnInput`, NOT `#`).
    let (_, bad_pol) = build_totality_checker(
        "DeMorganChoose",
        &make_spec(
            "IF chosen # NotAnInput \\/ (\\A q \\in Proc : output'[q] # NotAnInput) THEN chosen ELSE output'[CHOOSE q \\in Proc : output'[q] # NotAnInput]",
        ),
        cfg,
        &groups,
    );
    assert!(!bad_pol, "Wrong-polarity negated-forall must be REJECTED by TotalityChecker");
}

#[test]
fn post_conjunct_primed_bounds_shapes_perturbations_and_negative_controls() {
    let cfg = "CONSTANTS\n  Proc = {1, 2, 3}\n  DELTA = 2\n  PHI = 2\nINIT Init\nNEXT Next\nINVARIANT Inv\n";
    let groups = [SymGroup::int(vec![1, 2, 3])];

    let make_env_spec = |next_body: &str| {
        format!(
            r#"---- MODULE PostBoundsEnv ----
EXTENDS Naturals, FiniteSets
CONSTANTS Proc, DELTA, PHI
VARIABLES inTransit, procPause
Init == inTransit = {{}} /\ procPause = [i \in Proc |-> 0]
Send(p) ==
  /\ inTransit' = inTransit \cup {{[src |-> p, age |-> 0]}}
  /\ procPause' = [procPause EXCEPT ![p] = 0]
IncAge ==
  /\ inTransit' = {{[m EXCEPT !.age = @ + 1] : m \in inTransit}}
  /\ procPause' = [i \in Proc |-> procPause[i] + 1]
Deliver ==
  /\ \E sub \in SUBSET inTransit : inTransit' = inTransit \ sub
  /\ UNCHANGED procPause
DELTAConstraint == \A m \in inTransit' : m.age <= DELTA
PHIConstraint == \A i \in Proc : procPause'[i] <= PHI
Next == {next_body}
Inv == (\A m \in inTransit : m.age <= DELTA) /\ (\A i \in Proc : procPause[i] <= PHI)
====
"#
        )
    };

    // 1. Canonical post-conjunct bounds converge to finite Int(0..DELTA) & Set { finite: true, max_card: Some(_) }.
    let (shapes, ok) = build_totality_checker(
        "PostBoundsEnv",
        &make_env_spec("((\\E p \\in Proc : Send(p)) \\/ IncAge \\/ Deliver) /\\ DELTAConstraint /\\ PHIConstraint"),
        cfg,
        &groups,
    );
    assert!(ok, "Post-conjunct primed bounds must pass TotalityChecker; shapes={shapes:?}");
    match &shapes[0] {
        Shape::Set { elem, finite: true, max_card: Some(c) } => {
            assert!(*c <= 9, "expected universe-bounded set card <= 9, got {c}");
            match elem.as_ref() {
                Shape::Record(fs) => assert_eq!(fs.get("age"), Some(&Shape::Int(Some((0, 2))))),
                other => panic!("expected Record elem, got {other:?}"),
            }
        }
        other => panic!("expected finite bounded Set for inTransit, got {other:?}"),
    }
    match &shapes[1] {
        Shape::Func { range, exact_dom: true, .. } => assert_eq!(range.as_ref(), &Shape::Int(Some((0, 2)))),
        other => panic!("expected exact Func for procPause, got {other:?}"),
    }

    // 2. Perturbations: reversed `DELTA >= m.age`, strict `m.age < DELTA + 1`, interval `m.age \in 0..DELTA`,
    //    and `DOMAIN procPause'` all converge identically and pass TotalityChecker.
    for (label, next_body) in [
        (
            "reversed_and_strict",
            "((\\E p \\in Proc : Send(p)) \\/ IncAge \\/ Deliver) /\\ (\\A m \\in inTransit' : DELTA >= m.age) /\\ (\\A i \\in Proc : PHI + 1 > procPause'[i])",
        ),
        (
            "strict_plus_one",
            "((\\E p \\in Proc : Send(p)) \\/ IncAge \\/ Deliver) /\\ (\\A m \\in inTransit' : m.age < DELTA + 1) /\\ (\\A i \\in DOMAIN procPause' : procPause'[i] <= PHI)",
        ),
        (
            "interval_membership",
            "((\\E p \\in Proc : Send(p)) \\/ IncAge \\/ Deliver) /\\ (\\A m \\in inTransit' : m.age \\in 0..DELTA) /\\ (\\A i \\in Proc : procPause'[i] \\in 0..PHI)",
        ),
    ] {
        let (p_shapes, p_ok) = build_totality_checker("PostBoundsEnv", &make_env_spec(next_body), cfg, &groups);
        assert!(p_ok, "perturbation `{label}` must pass TotalityChecker");
        assert_eq!(p_shapes, shapes, "perturbation `{label}` must converge identically");
    }

    // Pre-placed conjunct order converges to the exact same finite shapes (while `check_action_formula`
    // still rejects reading `inTransit'` before it is assigned in TLC left-to-right action order).
    let (pre_shapes, pre_ok) = build_totality_checker(
        "PostBoundsEnv",
        &make_env_spec("DELTAConstraint /\\ PHIConstraint /\\ ((\\E p \\in Proc : Send(p)) \\/ IncAge \\/ Deliver)"),
        cfg,
        &groups,
    );
    assert_eq!(pre_shapes, shapes, "pre-placed conjunct order must converge to identical shapes");
    assert!(!pre_ok, "reading primed vars before assignment must still be rejected by action totality");

    // 2b. NEGATIVE SOUNDNESS CONTROL: infinite `Nat` membership must NOT fabricate an `i32::MAX` upper bound.
    let (nat_shapes, nat_ok) = build_totality_checker(
        "PostBoundsEnv",
        &make_env_spec(
            "((\\E p \\in Proc : Send(p)) \\/ IncAge \\/ Deliver) /\\ (\\A m \\in inTransit' : m.age \\in Nat) /\\ PHIConstraint",
        ),
        cfg,
        &groups,
    );
    assert!(!nat_ok, "unbounded Nat membership must not certify unbounded age");
    match &nat_shapes[0] {
        Shape::Set { elem, .. } => match elem.as_ref() {
            Shape::Record(fs) => assert_eq!(fs.get("age"), Some(&Shape::Int(None))),
            other => panic!("expected Record elem, got {other:?}"),
        },
        Shape::Top => {}
        other => panic!("expected unbounded Set/Top for inTransit under Nat, got {other:?}"),
    }

    // 3. NEGATIVE SOUNDNESS CONTROL: guard inside ONLY one disjunct of `Or` MUST NOT clamp `UnboundedIncAge`.
    let (unb_shapes, unb_ok) = build_totality_checker(
        "PostBoundsEnv",
        &make_env_spec("((((\\E p \\in Proc : Send(p)) \\/ IncAge \\/ Deliver) /\\ DELTAConstraint /\\ PHIConstraint) \\/ IncAge)"),
        cfg,
        &groups,
    );
    assert!(!unb_ok, "unguarded Or disjunct must fail TotalityChecker");
    match &unb_shapes[0] {
        Shape::Set { elem, .. } => match elem.as_ref() {
            Shape::Record(fs) => assert_eq!(fs.get("age"), Some(&Shape::Int(None)), "age must remain unbounded Shape::Int(None)"),
            other => panic!("expected Record elem, got {other:?}"),
        },
        Shape::Top => {}
        other => panic!("expected unbounded Set/Top for inTransit, got {other:?}"),
    }

    // 4. NEGATIVE SOUNDNESS CONTROL: partial function domain `{1}` MUST NOT clamp `procPause'` over `Proc = {1, 2, 3}`.
    let (part_shapes, part_ok) = build_totality_checker(
        "PostBoundsEnv",
        &make_env_spec(
            "((\\E p \\in Proc : Send(p)) \\/ IncAge \\/ Deliver) /\\ DELTAConstraint /\\ (\\A i \\in {1} : procPause'[i] <= PHI)",
        ),
        cfg,
        &groups,
    );
    assert!(!part_ok, "partial function domain constraint must not certify unbounded procPause");
    match &part_shapes[1] {
        Shape::Func { range, .. } => assert_eq!(range.as_ref(), &Shape::Int(None)),
        Shape::Top => {}
        other => panic!("expected unbounded Func/Top for procPause, got {other:?}"),
    }

    // 5. NEGATIVE SOUNDNESS CONTROL: self-referential `x' <= x'` and mixed Int/Str union `x' <= 5` must stay rejected.
    let self_ref_tla = r#"---- MODULE SelfRefBound ----
EXTENDS Naturals
CONSTANTS Proc
VARIABLES x, p
Init == x = 0 /\ p \in Proc
Next == x' = x + 1 /\ x' <= x' /\ p' \in Proc
Inv == x >= 0
====
"#;
    let self_cfg = "CONSTANTS Proc = {p1, p2}\nINIT Init\nNEXT Next\nINVARIANT Inv\n";
    let (sr_shapes, sr_ok) =
        build_totality_checker("SelfRefBound", self_ref_tla, self_cfg, &[SymGroup::model(vec!["p1".into(), "p2".into()])]);
    assert!(!sr_ok, "self-referential x' <= x' must NOT falsely bound x");
    assert!(matches!(sr_shapes[0], Shape::Int(None) | Shape::Top));

    let mixed_tla = r#"---- MODULE MixedUnionBound ----
EXTENDS Naturals
CONSTANTS Proc
VARIABLES x, p
Init == x = 0 /\ p \in Proc
Next == (x' = "bad" \/ x' = x + 1) /\ x' <= 5 /\ p' \in Proc
Inv == TRUE
====
"#;
    let (_, mixed_ok) = build_totality_checker("MixedUnionBound", mixed_tla, self_cfg, &[SymGroup::model(vec!["p1".into(), "p2".into()])]);
    assert!(!mixed_ok, "mixed Int/Str union must NOT drop Str variant and accept x' <= 5");

    // 6. NEGATIVE SOUNDNESS CONTROL: guarding `x \in SUBSET S` on a local bound to a lazy
    //    `RecordSet` `{[src : Proc, age : 0..2]}` must NOT mark `x` materialized.
    let lazy_guard_tla = r#"---- MODULE LazySubsetGuard ----
EXTENDS Naturals
CONSTANTS Proc
VARIABLES s
Init == s = {[src |-> p, age |-> 0] : p \in Proc}
Next ==
  /\ \E x \in {[src : Proc, age : 0..1]} :
       /\ x \in SUBSET s
       /\ s' = s \ x
Inv == TRUE
====
"#;
    let (_, lazy_ok) =
        build_totality_checker("LazySubsetGuard", lazy_guard_tla, self_cfg, &[SymGroup::model(vec!["p1".into(), "p2".into()])]);
    assert!(!lazy_ok, "guarding `x \\in SUBSET s` must NOT mark a lazy RecordSet local as materialized");

    // 7. NEGATIVE & POSITIVE ORDERING REGRESSION (P0): a trailing bound must NEVER hide an
    //    earlier out-of-domain lookup on the unclamped candidate shape (`x' = 3` before `x' <= 2`),
    //    whereas placing the bound before the lookup must narrow the candidate and succeed.
    let trailing_err_tla = r#"---- MODULE TrailingBoundOrder ----
EXTENDS Naturals
CONSTANTS Proc
VARIABLES x, p
Init == x = 0 /\ p \in Proc
Next ==
  /\ (x' = x + 1 \/ x' = 0)
  /\ (\A q \in Proc : (q # p \/ x' <= 2) /\ [i \in 0..2 |-> TRUE][x'])
  /\ x' <= 2
  /\ p' \in Proc
Inv == x >= 0 /\ p \in Proc
====
"#;
    let (err_shapes, err_ok) =
        build_totality_checker("TrailingBoundOrder", trailing_err_tla, self_cfg, &[SymGroup::model(vec!["p1".into(), "p2".into()])]);
    assert_eq!(err_shapes[0], Shape::Int(Some((0, 2))), "committed reachable shape of x is 0..2");
    assert!(!err_ok, "trailing x' <= 2 must NOT hide earlier out-of-domain lookup at candidate x' = 3");

    let safe_order_tla = r#"---- MODULE LeadingBoundOrder ----
EXTENDS Naturals
CONSTANTS Proc
VARIABLES x, p
Init == x = 0 /\ p \in Proc
Next ==
  /\ (x' = x + 1 \/ x' = 0)
  /\ x' <= 2
  /\ (\A q \in Proc : (q # p \/ x' <= 2) /\ [i \in 0..2 |-> TRUE][x'])
  /\ p' \in Proc
Inv == x >= 0 /\ p \in Proc
====
"#;
    let (_, safe_ok) =
        build_totality_checker("LeadingBoundOrder", safe_order_tla, self_cfg, &[SymGroup::model(vec!["p1".into(), "p2".into()])]);
    assert!(safe_ok, "placing x' <= 2 before lookup must narrow candidate shape to 0..2 and pass");

    // Same ordering invariant for quantified primed function bounds (`PHIConstraint` after vs before lookup).
    let (_, q_err_ok) = build_totality_checker(
        "PostBoundsEnv",
        &make_env_spec(
            "((\\E p \\in Proc : Send(p)) \\/ IncAge \\/ Deliver) /\\ (\\A i \\in Proc : [a \\in 0..PHI |-> TRUE][procPause'[i]]) /\\ DELTAConstraint /\\ PHIConstraint",
        ),
        cfg,
        &groups,
    );
    assert!(!q_err_ok, "trailing PHIConstraint must NOT hide earlier out-of-domain procPause'[i] lookup");
    let (_, q_safe_ok) = build_totality_checker(
        "PostBoundsEnv",
        &make_env_spec(
            "((\\E p \\in Proc : Send(p)) \\/ IncAge \\/ Deliver) /\\ DELTAConstraint /\\ PHIConstraint /\\ (\\A i \\in Proc : [a \\in 0..PHI |-> TRUE][procPause'[i]])",
        ),
        cfg,
        &groups,
    );
    assert!(q_safe_ok, "PHIConstraint before lookup must narrow procPause' candidate range to 0..PHI and pass");

    // 8. THRESHOLD WIDENING ABOVE WIDEN_ROUND (P1): ordinary bounds above 24 (e.g. 60) must
    //    preserve proven endpoints and converge, while unguarded siblings still widen to Int(None).
    let limit60_tla = r#"---- MODULE Limit60Bound ----
EXTENDS Naturals
CONSTANTS Proc
VARIABLES x, p
Init == x = 0 /\ p \in Proc
Next == (x' = x + 1 \/ x' = 0) /\ x' <= 60 /\ p' \in Proc
Inv == x >= 0 /\ p \in Proc
====
"#;
    let (l60_shapes, l60_ok) =
        build_totality_checker("Limit60Bound", limit60_tla, self_cfg, &[SymGroup::model(vec!["p1".into(), "p2".into()])]);
    assert!(l60_ok, "post-conjunct x' <= 60 above WIDEN_ROUND must pass TotalityChecker");
    assert_eq!(l60_shapes[0], Shape::Int(Some((0, 60))));

    // Downward countdown above WIDEN_ROUND (`x' >= 0` from 60).
    let down60_tla = r#"---- MODULE Down60Bound ----
EXTENDS Naturals
CONSTANTS Proc
VARIABLES x, p
Init == x = 60 /\ p \in Proc
Next == (x' = x - 1 \/ x' = 60) /\ x' >= 0 /\ p' \in Proc
Inv == x >= 0 /\ p \in Proc
====
"#;
    let (d60_shapes, d60_ok) =
        build_totality_checker("Down60Bound", down60_tla, self_cfg, &[SymGroup::model(vec!["p1".into(), "p2".into()])]);
    assert!(d60_ok, "downward post-conjunct x' >= 0 from 60 must pass TotalityChecker");
    assert_eq!(d60_shapes[0], Shape::Int(Some((0, 60))));

    // Record field & function range above WIDEN_ROUND (`DELTA = 60, PHI = 60`).
    let cfg60 = "CONSTANTS\n  Proc = {1, 2, 3}\n  DELTA = 60\n  PHI = 60\nINIT Init\nNEXT Next\nINVARIANT Inv\n";
    let (env60_shapes, env60_ok) = build_totality_checker(
        "PostBoundsEnv",
        &make_env_spec("((\\E p \\in Proc : Send(p)) \\/ IncAge \\/ Deliver) /\\ DELTAConstraint /\\ PHIConstraint"),
        cfg60,
        &groups,
    );
    assert!(env60_ok, "PostBoundsEnv with DELTA = 60, PHI = 60 must converge and pass");
    match &env60_shapes[0] {
        Shape::Set { elem, finite: true, .. } => match elem.as_ref() {
            Shape::Record(fs) => assert_eq!(fs.get("age"), Some(&Shape::Int(Some((0, 60))))),
            other => panic!("expected Record elem, got {other:?}"),
        },
        other => panic!("expected finite Set for inTransit, got {other:?}"),
    }
    match &env60_shapes[1] {
        Shape::Func { range, exact_dom: true, .. } => assert_eq!(range.as_ref(), &Shape::Int(Some((0, 60)))),
        other => panic!("expected exact Func for procPause, got {other:?}"),
    }

    // Negative unguarded sibling control at limit 60 must still widen to unbounded `Int(None)` and fail.
    let unguarded60_tla = r#"---- MODULE Unguarded60 ----
EXTENDS Naturals
CONSTANTS Proc
VARIABLES x, p
Init == x = 0 /\ p \in Proc
Next == (((x' = x + 1 /\ x' <= 60) \/ x' = x + 1) /\ p' \in Proc)
Inv == x >= 0 /\ p \in Proc
====
"#;
    let (u60_shapes, u60_ok) =
        build_totality_checker("Unguarded60", unguarded60_tla, self_cfg, &[SymGroup::model(vec!["p1".into(), "p2".into()])]);
    assert!(!u60_ok, "unguarded sibling at limit 60 must be rejected");
    assert!(matches!(u60_shapes[0], Shape::Int(None) | Shape::Top));
}

#[test]
fn affine_card_predicates_enforce_exact_positivity_boundaries() {
    use super::narrow_util::{affine_cmp_forces_pos_card, affine_eq_forces_pos_card};
    use crate::builtins::Builtin as B;

    // Equality / disequality
    assert!(affine_eq_forces_pos_card(2, 0, true, 2)); // 2 * c = 2 => c >= 1
    assert!(affine_eq_forces_pos_card(2, 1, true, 3)); // 2 * c + 1 = 3 => c >= 1
    assert!(!affine_eq_forces_pos_card(2, 0, true, 0)); // 2 * c = 0 allows c = 0
    assert!(!affine_eq_forces_pos_card(0, 1, true, 2)); // a = 0 rejected
    assert!(affine_eq_forces_pos_card(2, 0, false, 0)); // 2 * c # 0 => c >= 1
    assert!(affine_eq_forces_pos_card(2, 3, false, 3)); // 2 * c + 3 # 3 => c >= 1
    assert!(!affine_eq_forces_pos_card(2, 0, false, 2)); // 2 * c # 2 allows c = 0

    // Inequalities (a > 0 with Gt/Ge; a < 0 with Lt/Le)
    assert!(affine_cmp_forces_pos_card(2, 0, B::Gt, 3)); // 2 * c > 3
    assert!(affine_cmp_forces_pos_card(2, 0, B::Gt, 0)); // 2 * c > 0
    assert!(!affine_cmp_forces_pos_card(2, 0, B::Gt, -1)); // 2 * c > -1 allows c = 0
    assert!(!affine_cmp_forces_pos_card(2, 0, B::Ge, 0)); // 2 * c >= 0 allows c = 0
    assert!(affine_cmp_forces_pos_card(2, 0, B::Ge, 4)); // 2 * c >= 4
    assert!(affine_cmp_forces_pos_card(3, -1, B::Ge, 6)); // 3 * c - 1 >= 6
    assert!(!affine_cmp_forces_pos_card(3, 6, B::Ge, 6)); // 3 * c + 6 >= 6 allows c = 0
    assert!(!affine_cmp_forces_pos_card(-1, 10, B::Gt, 3)); // 10 - c > 3 allows c = 0
    assert!(!affine_cmp_forces_pos_card(-1, 10, B::Ge, 3)); // 10 - c >= 3 allows c = 0
    assert!(affine_cmp_forces_pos_card(-1, 10, B::Lt, 10)); // 10 - c < 10 => c >= 1
    assert!(!affine_cmp_forces_pos_card(-1, 10, B::Lt, 11)); // 10 - c < 11 allows c = 0
    assert!(affine_cmp_forces_pos_card(-1, 10, B::Le, 9)); // 10 - c <= 9 => c >= 1
    assert!(!affine_cmp_forces_pos_card(-1, 10, B::Le, 10)); // 10 - c <= 10 allows c = 0
    assert!(!affine_cmp_forces_pos_card(0, 0, B::Gt, 3)); // a = 0 rejected
}

#[test]
fn card_affine_and_union_totality_unit_soundness_controls() {
    let cfg = "CONSTANTS\n  Disk = {d1, d2, d3}\n  OtherDisk = {d1, d2}\n  N = 3\nINIT Init\nNEXT Next\nINVARIANT Inv\n";
    let groups = [SymGroup::model(vec!["d1".into(), "d2".into(), "d3".into()])];

    let make_spec = |guard: &str, union_dom: &str, use_primed_union: bool| {
        let br_ref = if use_primed_union { "blocksRead'" } else { "blocksRead" };
        format!(
            r#"---- MODULE UnionGuardUnit ----
EXTENDS Naturals, FiniteSets
CONSTANTS Disk, OtherDisk, N
VARIABLES blocksRead, active, chosen
Block == [bal : 0..2]
Init ==
  /\ blocksRead = [d \in Disk |-> {{}}]
  /\ active = [d \in Disk |-> FALSE]
  /\ chosen = 0
Step ==
  /\ {guard}
  /\ blocksRead' = blocksRead
  /\ active' = active
  /\ chosen' = (CHOOSE r \in UNION {{{br_ref}[d] : d \in {union_dom}}} : \A s \in UNION {{{br_ref}[d] : d \in {union_dom}}} : r.bal >= s.bal).bal
Write(d, b) ==
  /\ blocksRead' = [blocksRead EXCEPT ![d] = @ \cup {{[bal |-> b]}}]
  /\ active' = [active EXCEPT ![d] = TRUE]
  /\ chosen' = chosen
Next == Step \/ (\E d \in Disk, b \in 0..2 : Write(d, b))
Inv == chosen \in 0..2
====
"#
        )
    };

    // Positive controls
    let (_, ok) = build_totality_checker(
        "UnionGuardUnit",
        &make_spec("Cardinality({d \\in Disk : \\E br \\in blocksRead[d] : br.bal >= 0}) * 2 > N", "Disk", false),
        cfg,
        &groups,
    );
    assert!(ok, "canonical affine Cardinality + UNION guard must pass TotalityChecker");

    let (_, ok) = build_totality_checker(
        "UnionGuardUnit",
        &make_spec("Cardinality({d \\in Disk : blocksRead[d] # {}}) + Cardinality({d \\in Disk : blocksRead[d] # {}}) > N", "Disk", false),
        cfg,
        &groups,
    );
    assert!(ok, "sum of two identical Cardinality terms must pass TotalityChecker");

    let (_, ok) = build_totality_checker(
        "UnionGuardUnit",
        &make_spec("10 - Cardinality({d \\in Disk : blocksRead[d] # {}}) < 10", "Disk", false),
        cfg,
        &groups,
    );
    assert!(ok, "decreasing affine 10 - Cardinality(S) < 10 must pass TotalityChecker");

    let (_, ok) = build_totality_checker(
        "UnionGuardUnit",
        &make_spec("Cardinality({d \\in Disk : blocksRead[d] # {}}) * 2 > Cardinality(Disk)", "Disk", false),
        cfg,
        &groups,
    );
    assert!(ok, "interval-bounded RHS Cardinality(Disk) must pass TotalityChecker");

    // Negative controls
    for (label, guard, dom, primed) in [
        ("ge_zero", "Cardinality({d \\in Disk : blocksRead[d] # {}}) * 2 >= 0", "Disk", false),
        ("neg_slope_gt", "10 - Cardinality({d \\in Disk : blocksRead[d] # {}}) > 3", "Disk", false),
        ("zero_coeff", "Cardinality({d \\in Disk : blocksRead[d] # {}}) * 0 + 5 > 3", "Disk", false),
        ("neq_two", "2 * Cardinality({d \\in Disk : blocksRead[d] # {}}) # 2", "Disk", false),
        ("unrelated_pred", "Cardinality({d \\in Disk : active[d]}) * 2 > N", "Disk", false),
        ("domain_mismatch", "Cardinality({d \\in Disk : blocksRead[d] # {}}) * 2 > N", "OtherDisk", false),
        ("prime_mismatch", "Cardinality({d \\in Disk : blocksRead[d] # {}}) * 2 > N", "Disk", true),
    ] {
        let (_, bad) = build_totality_checker("UnionGuardUnit", &make_spec(guard, dom, primed), cfg, &groups);
        assert!(!bad, "negative soundness mutation `{label}` must be rejected");
    }
}

fn var_id_of(program: &Program, name: &str) -> VarId {
    let idx = program.vars.iter().position(|v| v.name.as_ref() == name).unwrap_or_else(|| panic!("missing var {name}"));
    VarId(idx as u32)
}

fn normalize_def(program: &Program, norm: &mut SymNormalizer<'_>, name: &str, with_current: bool) -> Expr {
    let Some(RootSymbol::Def(id)) = program.lookup_resolved_root(name) else {
        panic!("missing def {name}");
    };
    let call = Expr::new(ExprKind::Apply { op: OpRef::Def(id), args: vec![] }, program.defs[id.idx()].span);
    if with_current {
        norm.normalize_with_current_state(&call).unwrap_or_else(|| panic!("normalize {name}"))
    } else {
        norm.normalize(&call).unwrap_or_else(|| panic!("normalize {name}"))
    }
}

const ACTION_JOIN_FIXTURE_CFG: &str = "CONSTANTS\n  Proc = {p1, p2}\nINIT Init\nNEXT Next\nINVARIANT Inv\n";

#[test]
fn action_branch_join_init_or_and_case_semantics() {
    let tla = r#"---- MODULE ActionJoinInit ----
EXTENDS Naturals
CONSTANTS Proc
VARIABLES x, y, z, p
Init == x = 0 /\ y = 0 /\ z = 0 /\ p \in Proc
Next == x' \in 0..2 /\ y' \in 0..3 /\ z' \in 0..1 /\ p' \in Proc
Inv == x \in 0..2 /\ y \in 0..3 /\ z \in 0..1 /\ p \in Proc
ArmFull == x = 0 /\ y = 0 /\ z = 0 /\ p \in Proc /\ (x = 0 \/ p \in Proc)
ArmMid == x = 1 /\ z = 1 /\ (x = 1 \/ x = 2) /\ y = 1 /\ p \in Proc
ArmPartial == x = 2 /\ y = 2 /\ z = 1
InitOr2 == ArmFull \/ (x = 1 /\ y = 1)
InitOr3 == ArmFull \/ ArmMid \/ ArmPartial
InitCase2 == CASE TRUE -> ArmFull [] OTHER -> (x = 1 /\ y = 1)
InitCase3 == CASE TRUE -> ArmFull [] FALSE -> ArmMid [] OTHER -> ArmPartial
InitOrUnreachFirst == (x = 0 /\ 0 = 1) \/ (x = 1 /\ y = 1 /\ z = 0)
InitOrUnreachLast == (x = 1 /\ y = 1 /\ z = 0) \/ (x = 0 /\ 0 = 1)
InitOrUnreachAll == (x = 0 /\ 0 = 1) \/ (x = 1 /\ y = 1 /\ 1 = 2) \/ (z = 0 /\ 2 = 3)
InitCaseUnreachFirst == CASE TRUE -> (x = 0 /\ 0 = 1) [] OTHER -> (x = 1 /\ y = 1 /\ z = 0)
InitCaseUnreachLast == CASE TRUE -> (x = 1 /\ y = 1 /\ z = 0) [] OTHER -> (x = 0 /\ 0 = 1)
InitCaseUnreachAll == CASE TRUE -> (x = 0 /\ 0 = 1) [] FALSE -> (x = 1 /\ y = 1 /\ 1 = 2) [] OTHER -> (z = 0 /\ 2 = 3)
InitCaseNoOther == CASE TRUE -> (x = 0 /\ y = 0)
====
"#;
    let groups = [SymGroup::model(vec!["p1".into(), "p2".into()])];
    with_totality_fixture("ActionJoinInit", tla, ACTION_JOIN_FIXTURE_CFG, &groups, |checker, program, norm, _, _, _| {
        let [x, y, z, p] = ["x", "y", "z", "p"].map(|n| var_id_of(program, n));
        let run_init = |expr: &Expr, mut env: CheckEnv, mut targets: BTreeSet<VarId>| {
            let mut plan = InitEvalPlan::ActionLeaf;
            let mut steps = MAX_STEPS;
            let ok = checker.check_action_formula(expr, false, &mut env, &mut targets, Some(&mut plan), &mut steps);
            (ok, env, targets, plan)
        };

        let leaf = || InitEvalPlan::ActionLeaf;
        let full_plan = InitEvalPlan::And(vec![leaf(), leaf(), leaf(), leaf(), InitEvalPlan::Predicate]);
        let mid_plan = InitEvalPlan::And(vec![leaf(), leaf(), InitEvalPlan::Or(vec![leaf(), leaf()]), leaf(), leaf()]);
        let partial_plan = InitEvalPlan::And(vec![leaf(), leaf(), leaf()]);
        let xy_plan = InitEvalPlan::And(vec![leaf(), leaf()]);

        // 2-arm and 3-arm Or / Case preserve exact targets union, definite-binding intersection, and InitEvalPlan order.
        let (ok, env, targets, plan) =
            run_init(&normalize_def(program, norm, "InitOr2", false), CheckEnv::with_var_tracking(false), BTreeSet::new());
        assert!(ok);
        assert!(!env.unreachable);
        assert_eq!(targets, BTreeSet::from([x, y, z, p]));
        assert_eq!(env.bound_vars, Some((false, BTreeSet::from([x, y]))));
        assert_eq!(plan, InitEvalPlan::Or(vec![full_plan.clone(), xy_plan.clone()]));

        let (ok, env, targets, plan) =
            run_init(&normalize_def(program, norm, "InitOr3", false), CheckEnv::with_var_tracking(false), BTreeSet::new());
        assert!(ok);
        assert!(!env.unreachable);
        assert_eq!(targets, BTreeSet::from([x, y, z, p]));
        assert_eq!(env.bound_vars, Some((false, BTreeSet::from([x, y, z]))));
        assert_eq!(plan, InitEvalPlan::Or(vec![full_plan.clone(), mid_plan.clone(), partial_plan.clone()]));

        let (ok, env, targets, plan) =
            run_init(&normalize_def(program, norm, "InitCase2", false), CheckEnv::with_var_tracking(false), BTreeSet::new());
        assert!(ok);
        assert!(!env.unreachable);
        assert_eq!(targets, BTreeSet::from([x, y, z, p]));
        assert_eq!(env.bound_vars, Some((false, BTreeSet::from([x, y]))));
        assert_eq!(plan, InitEvalPlan::Case { arms: vec![full_plan.clone()], other: Box::new(xy_plan) });

        let (ok, env, targets, plan) =
            run_init(&normalize_def(program, norm, "InitCase3", false), CheckEnv::with_var_tracking(false), BTreeSet::new());
        assert!(ok);
        assert!(!env.unreachable);
        assert_eq!(targets, BTreeSet::from([x, y, z, p]));
        assert_eq!(env.bound_vars, Some((false, BTreeSet::from([x, y, z]))));
        assert_eq!(plan, InitEvalPlan::Case { arms: vec![full_plan, mid_plan], other: Box::new(partial_plan) });

        // In Init, unreachable arms STILL participate in definite-binding intersection (first or last).
        for def_name in ["InitOrUnreachFirst", "InitOrUnreachLast", "InitCaseUnreachFirst", "InitCaseUnreachLast"] {
            let (ok, env, targets, _) =
                run_init(&normalize_def(program, norm, def_name, false), CheckEnv::with_var_tracking(false), BTreeSet::new());
            assert!(ok, "{def_name} must succeed");
            assert!(!env.unreachable, "{def_name} has a reachable sibling");
            assert_eq!(targets, BTreeSet::from([x, y, z]), "{def_name} targets union");
            assert_eq!(env.bound_vars, Some((false, BTreeSet::from([x]))), "{def_name} Init definite bindings include unreachable arm");
        }

        // All-unreachable Init Or / Case marks env.unreachable, unions all targets, and keeps pre-existing bound_vars.
        for def_name in ["InitOrUnreachAll", "InitCaseUnreachAll"] {
            let mut pre_env = CheckEnv::with_var_tracking(false);
            pre_env.mark_var_bound(p);
            let (ok, env, targets, _) = run_init(&normalize_def(program, norm, def_name, false), pre_env, BTreeSet::from([p]));
            assert!(ok, "{def_name} must succeed");
            assert!(env.unreachable, "{def_name} must mark unreachable");
            assert_eq!(targets, BTreeSet::from([p, x, y, z]), "{def_name} must union all arm targets");
            assert_eq!(env.bound_vars, Some((false, BTreeSet::from([p]))), "{def_name} must not overwrite pre-existing bound_vars");
        }

        // Empty Or preserves env, targets, and reachability and records InitEvalPlan::Or([]).
        let empty_or = Expr::new(ExprKind::Or(vec![]), Span::default());
        let mut pre_env = CheckEnv::with_var_tracking(false);
        pre_env.mark_var_bound(p);
        let (ok, env, targets, plan) = run_init(&empty_or, pre_env, BTreeSet::from([p]));
        assert!(ok);
        assert!(!env.unreachable);
        assert_eq!(targets, BTreeSet::from([p]));
        assert_eq!(env.bound_vars, Some((false, BTreeSet::from([p]))));
        assert_eq!(plan, InitEvalPlan::Or(vec![]));

        // CASE without OTHER refuses without mutating env, targets, or init_plan.
        let no_other = normalize_def(program, norm, "InitCaseNoOther", false);
        let mut pre_env = CheckEnv::with_var_tracking(false);
        pre_env.mark_var_bound(p);
        let (ok, env, targets, plan) = run_init(&no_other, pre_env, BTreeSet::from([p]));
        assert!(!ok);
        assert!(!env.unreachable);
        assert_eq!(targets, BTreeSet::from([p]));
        assert_eq!(env.bound_vars, Some((false, BTreeSet::from([p]))));
        assert_eq!(plan, InitEvalPlan::ActionLeaf);
    });
}

#[test]
fn action_branch_join_next_or_and_case_primed_and_unreachable_semantics() {
    let tla = r#"---- MODULE ActionJoinNext ----
EXTENDS Naturals
CONSTANTS Proc
VARIABLES x, y, z, p
Init == x = 0 /\ y = 0 /\ z = 0 /\ p \in Proc
Next == x' \in 0..2 /\ y' \in 0..3 /\ z' \in 0..1 /\ p' \in Proc
Inv == x \in 0..2 /\ y \in 0..3 /\ z \in 0..1 /\ p \in Proc
NextOr2 == (x' = 0 /\ y' = 1) \/ (x' = 5 /\ y' = 3)
NextOr3 == (x' = 0 /\ y' = 1 /\ z' = 0) \/ (x' = 2 /\ y' = 3) \/ (x' = 5 /\ y' = 2 /\ p' \in Proc)
NextCase2 == CASE x = 0 -> (x' = 0 /\ y' = 1) [] OTHER -> (x' = 5 /\ y' = 3)
NextCase3 == CASE x = 0 -> (x' = 0 /\ y' = 1 /\ z' = 0) [] x = 1 -> (x' = 2 /\ y' = 3) [] OTHER -> (x' = 5 /\ y' = 2 /\ p' \in Proc)
NextOrUnreachFirst == (x' = 99 /\ z' = 1 /\ 0 = 1) \/ (x' = 0 /\ y' = 1) \/ (x' = 2 /\ y' = 2)
NextOrUnreachLast == (x' = 0 /\ y' = 1) \/ (x' = 2 /\ y' = 2) \/ (x' = 99 /\ z' = 1 /\ 0 = 1)
NextOrUnreachAll == (x' = 0 /\ 0 = 1) \/ (x' = 1 /\ y' = 1 /\ 1 = 2)
NextCaseUnreachFirst == CASE x = 0 -> (x' = 99 /\ z' = 1 /\ 0 = 1) [] x = 1 -> (x' = 0 /\ y' = 1) [] OTHER -> (x' = 2 /\ y' = 2)
NextCaseUnreachLast == CASE x = 0 -> (x' = 0 /\ y' = 1) [] x = 1 -> (x' = 2 /\ y' = 2) [] OTHER -> (x' = 99 /\ z' = 1 /\ 0 = 1)
NextCaseUnreachAll == CASE x = 0 -> (x' = 0 /\ 0 = 1) [] OTHER -> (x' = 1 /\ y' = 1 /\ 1 = 2)
NextCaseNoOther == CASE x = 0 -> (x' = 0 /\ y' = 0)
====
"#;
    let groups = [SymGroup::model(vec!["p1".into(), "p2".into()])];
    with_totality_fixture("ActionJoinNext", tla, ACTION_JOIN_FIXTURE_CFG, &groups, |checker, program, norm, _, _, _| {
        let [x, y, z, p] = ["x", "y", "z", "p"].map(|n| var_id_of(program, n));
        let run_next = |expr: &Expr, mut env: CheckEnv, mut targets: BTreeSet<VarId>| {
            let mut steps = MAX_STEPS;
            let ok = checker.check_action_formula(expr, true, &mut env, &mut targets, None, &mut steps);
            (ok, env, targets)
        };

        // 2-arm and 3-arm Or / Case join conflicting primed bounds and intersect definite primed bindings.
        for def_name in ["NextOr2", "NextCase2"] {
            let (ok, env, targets) =
                run_next(&normalize_def(program, norm, def_name, true), CheckEnv::with_var_tracking(true), BTreeSet::new());
            assert!(ok, "{def_name}");
            assert!(!env.unreachable);
            assert_eq!(targets, BTreeSet::from([x, y]));
            assert_eq!(env.bound_vars, Some((true, BTreeSet::from([x, y]))));
            assert_eq!(env.var_overrides.get(&(x, true)), Some(&Shape::Int(Some((0, 5)))));
            assert_eq!(env.var_overrides.get(&(y, true)), Some(&Shape::Int(Some((1, 3)))));
        }
        for def_name in ["NextOr3", "NextCase3"] {
            let (ok, env, targets) =
                run_next(&normalize_def(program, norm, def_name, true), CheckEnv::with_var_tracking(true), BTreeSet::new());
            assert!(ok, "{def_name}");
            assert!(!env.unreachable);
            assert_eq!(targets, BTreeSet::from([x, y, z, p]));
            assert_eq!(env.bound_vars, Some((true, BTreeSet::from([x, y]))));
            assert_eq!(env.var_overrides.get(&(x, true)), Some(&Shape::Int(Some((0, 5)))));
            assert_eq!(env.var_overrides.get(&(y, true)), Some(&Shape::Int(Some((1, 3)))));
            assert!(!env.var_overrides.contains_key(&(z, true)));
            assert!(!env.var_overrides.contains_key(&(p, true)));
        }

        // In Next, unreachable arms (first or last) still union targets but are skipped for bound_vars and primed overrides.
        for def_name in ["NextOrUnreachFirst", "NextOrUnreachLast", "NextCaseUnreachFirst", "NextCaseUnreachLast"] {
            let (ok, env, targets) =
                run_next(&normalize_def(program, norm, def_name, true), CheckEnv::with_var_tracking(true), BTreeSet::new());
            assert!(ok, "{def_name}");
            assert!(!env.unreachable);
            assert_eq!(targets, BTreeSet::from([x, y, z]), "{def_name} targets union");
            assert_eq!(env.bound_vars, Some((true, BTreeSet::from([x, y]))), "{def_name} reachable definite bindings");
            assert_eq!(env.var_overrides.get(&(x, true)), Some(&Shape::Int(Some((0, 2)))), "{def_name} must ignore unreachable x' = 99");
            assert_eq!(env.var_overrides.get(&(y, true)), Some(&Shape::Int(Some((1, 2)))));
            assert!(!env.var_overrides.contains_key(&(z, true)));
        }

        // All-unreachable Next Or / Case marks unreachable, unions targets, and preserves pre-existing bound_vars/overrides.
        for def_name in ["NextOrUnreachAll", "NextCaseUnreachAll"] {
            let mut pre_env = CheckEnv::with_var_tracking(true);
            pre_env.mark_var_bound(p);
            pre_env.bind_var_override(p, true, Shape::Int(Some((7, 7))));
            let (ok, env, targets) = run_next(&normalize_def(program, norm, def_name, true), pre_env, BTreeSet::from([p]));
            assert!(ok, "{def_name}");
            assert!(env.unreachable);
            assert_eq!(targets, BTreeSet::from([p, x, y]));
            assert_eq!(env.bound_vars, Some((true, BTreeSet::from([p]))));
            assert_eq!(env.var_overrides.get(&(p, true)), Some(&Shape::Int(Some((7, 7)))));
            assert!(!env.var_overrides.contains_key(&(x, true)));
        }

        // Empty Or and CASE without OTHER in Next.
        let empty_or = Expr::new(ExprKind::Or(vec![]), Span::default());
        let mut pre_env = CheckEnv::with_var_tracking(true);
        pre_env.mark_var_bound(p);
        pre_env.bind_var_override(p, true, Shape::Int(Some((4, 4))));
        let (ok, env, targets) = run_next(&empty_or, pre_env.clone(), BTreeSet::from([p]));
        assert!(ok);
        assert!(!env.unreachable);
        assert_eq!(targets, BTreeSet::from([p]));
        assert_eq!(env.bound_vars, Some((true, BTreeSet::from([p]))));
        assert_eq!(env.var_overrides.get(&(p, true)), Some(&Shape::Int(Some((4, 4)))));

        let no_other = normalize_def(program, norm, "NextCaseNoOther", true);
        let (ok, env, targets) = run_next(&no_other, pre_env, BTreeSet::from([p]));
        assert!(!ok);
        assert!(!env.unreachable);
        assert_eq!(targets, BTreeSet::from([p]));
        assert_eq!(env.bound_vars, Some((true, BTreeSet::from([p]))));
        assert_eq!(env.var_overrides.get(&(p, true)), Some(&Shape::Int(Some((4, 4)))));
    });
}

#[test]
fn action_branch_join_isolation_failure_commit_budget_and_distributed_or() {
    let tla = r#"---- MODULE ActionJoinGuards ----
EXTENDS Naturals
CONSTANTS Proc
VARIABLES x, y, z, p
Init == x = 0 /\ y = 0 /\ z = 0 /\ p \in Proc
Next == x' \in 0..2 /\ y' \in 0..3 /\ z' \in 0..1 /\ p' \in Proc
Inv == x \in 0..2 /\ y \in 0..3 /\ z \in 0..1 /\ p \in Proc
NextOrLeak == (x' = 0 /\ y' = 0) \/ (y' = x' /\ x' = 1)
NextCaseGuardLeak == CASE TRUE -> (x' = 0) [] (x' = 0) -> (x' = 1) [] OTHER -> (x' = 2)
NextCaseOtherLeak == CASE TRUE -> (x' = 0) [] OTHER -> (y' = x' /\ x' = 1)
NextOrFailMid == (x' = 0 /\ y' = 1) \/ (y' = z' /\ z' = 0) \/ (x' = 1 /\ y' = 2 /\ z' = 1 /\ p' \in Proc)
NextOrFailPrefix == (x' = 0 /\ y' = 1) \/ (y' = z' /\ z' = 0)
NextCaseFailMid == CASE TRUE -> (x' = 0 /\ y' = 1) [] FALSE -> (y' = z' /\ z' = 0) [] OTHER -> (x' = 1 /\ y' = 2 /\ z' = 1 /\ p' \in Proc)
NextCaseFailMidTinyOther == CASE TRUE -> (x' = 0 /\ y' = 1) [] FALSE -> (y' = z' /\ z' = 0) [] OTHER -> TRUE
NextOrWide == (x' = 0 /\ y' = 1) \/ (x' = 1 /\ y' = 2) \/ (x' = 2 /\ y' = 3)
NextCaseWide == CASE x = 0 -> (x' = 0 /\ y' = 1) [] x = 1 -> (x' = 1 /\ y' = 2) [] OTHER -> (x' = 2 /\ y' = 3)
NextDistGood == (x' = x + 1 \/ x' = 0 \/ x' = 1) /\ x' <= 2 /\ [i \in 0..2 |-> TRUE][x'] /\ p' \in Proc
NextDistBad == (x' = x + 1 \/ x' = 0 \/ x' = 1) /\ [i \in 0..2 |-> TRUE][x'] /\ x' <= 2 /\ p' \in Proc
====
"#;
    let groups = [SymGroup::model(vec!["p1".into(), "p2".into()])];
    with_totality_fixture("ActionJoinGuards", tla, ACTION_JOIN_FIXTURE_CFG, &groups, |checker, program, norm, _, _, _| {
        let [x, p] = ["x", "p"].map(|n| var_id_of(program, n));
        let mut run = |def_name: &str, mut env: CheckEnv, mut targets: BTreeSet<VarId>, mut steps: usize| {
            let expr = normalize_def(program, norm, def_name, true);
            let ok = checker.check_action_formula(&expr, true, &mut env, &mut targets, None, &mut steps);
            (ok, env, targets, steps)
        };

        // 1. Siblings clone the same input env/targets independently: arm 1 cannot leak into arm 2 or OTHER.
        for def_name in ["NextOrLeak", "NextCaseGuardLeak", "NextCaseOtherLeak"] {
            let (ok, env, targets, _) = run(def_name, CheckEnv::with_var_tracking(true), BTreeSet::new(), MAX_STEPS);
            assert!(!ok, "{def_name} must reject cross-arm leakage");
            assert!(targets.is_empty() && env.bound_vars == Some((true, BTreeSet::new())) && env.var_overrides.is_empty());
        }

        // 2. Commit only on success & first-failure short-circuit with monotone step budget.
        let mut pre_env = CheckEnv::with_var_tracking(true);
        pre_env.mark_var_bound(p);
        pre_env.bind_var_override(p, true, Shape::Int(Some((1, 1))));
        let pre_targets = BTreeSet::from([p]);

        let (ok_mid, env_mid, targets_mid, steps_mid) = run("NextOrFailMid", pre_env.clone(), pre_targets.clone(), MAX_STEPS);
        let (ok_pfx, _, _, steps_pfx) = run("NextOrFailPrefix", pre_env.clone(), pre_targets.clone(), MAX_STEPS);
        assert!(!ok_mid && !ok_pfx);
        assert_eq!(
            (targets_mid, env_mid.bound_vars, env_mid.var_overrides),
            (pre_targets.clone(), pre_env.bound_vars.clone(), pre_env.var_overrides.clone())
        );
        assert!(steps_mid < MAX_STEPS && steps_mid == steps_pfx, "Or must stop at first failing arm");

        let (ok_case, env_case, targets_case, steps_case) = run("NextCaseFailMid", pre_env.clone(), pre_targets.clone(), MAX_STEPS);
        let (ok_tiny, _, _, steps_tiny) = run("NextCaseFailMidTinyOther", pre_env.clone(), pre_targets.clone(), MAX_STEPS);
        assert!(!ok_case && !ok_tiny);
        assert_eq!(
            (targets_case, env_case.bound_vars, env_case.var_overrides),
            (pre_targets.clone(), pre_env.bound_vars.clone(), pre_env.var_overrides.clone())
        );
        assert!(steps_case < MAX_STEPS && steps_case == steps_tiny, "Case must stop at first failing arm before OTHER");

        // 3. Exhausting shared monotone budget mid-disjunction / mid-CASE fails closed without committing.
        for def_name in ["NextOrWide", "NextCaseWide"] {
            let (ok_full, _, _, full_steps) = run(def_name, pre_env.clone(), pre_targets.clone(), MAX_STEPS);
            assert!(ok_full);
            let needed = MAX_STEPS - full_steps;
            assert!(needed > 4);
            let (ok_tight, env_tight, targets_tight, tight_steps) = run(def_name, pre_env.clone(), pre_targets.clone(), needed / 2);
            assert!(!ok_tight && tight_steps == 0);
            assert_eq!(
                (targets_tight, env_tight.bound_vars, env_tight.var_overrides),
                (pre_targets.clone(), pre_env.bound_vars.clone(), pre_env.var_overrides.clone())
            );
        }

        // 4. Distributed 3-arm Or with trailing guard succeeds while earlier invalid lookup refuses.
        let (ok_good, good_env, _, _) = run("NextDistGood", CheckEnv::with_var_tracking(true), BTreeSet::new(), MAX_STEPS);
        assert!(ok_good);
        assert_eq!(good_env.var_overrides.get(&(x, true)), Some(&Shape::Int(Some((0, 2)))));

        let (ok_bad, bad_env, bad_targets, _) = run("NextDistBad", pre_env.clone(), pre_targets.clone(), MAX_STEPS);
        assert!(!ok_bad);
        assert_eq!((bad_targets, bad_env.bound_vars, bad_env.var_overrides), (pre_targets, pre_env.bound_vars, pre_env.var_overrides));
    });
}
