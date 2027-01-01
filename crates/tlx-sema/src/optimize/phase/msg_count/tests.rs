use std::collections::BTreeMap;
use std::sync::Arc;

use tlx_front::cfg::parse_cfg;

use super::*;
use crate::optimize::{projection_lean, TemporalFairness};

fn load_spec(tag: &str, tla: &str, cfg_src: &str) -> (Program, Config) {
    let dir = tlx_testkit::TempDir::with_spec(tag, tla, cfg_src);
    let mod_name =
        tla.lines().find_map(|l| l.trim().strip_prefix("---- MODULE ")).and_then(|rest| rest.split_whitespace().next()).unwrap_or("Spec");
    let mut program = Program::load(&dir.join(format!("{mod_name}.tla")), &[]).unwrap();
    program.resolve_all_root();
    let cfg = parse_cfg(cfg_src).unwrap();
    (program, cfg)
}

fn def_call(program: &mut Program, name: &str) -> Expr {
    let Some(RootSymbol::Def(id)) = program.lookup_root(name) else {
        panic!("missing root definition {name}");
    };
    Expr::new(ExprKind::Apply { op: OpRef::Def(id), args: vec![] }, program.defs[id.idx()].span)
}

fn verify_lean_cert_ns(
    tag: &str,
    program: &Program,
    cfg: &Config,
    proj: &FieldProjection,
    cert: (ProofCertKind, &str),
    namespace: &str,
    expected_axioms: &[&str],
) {
    let full = projection_lean(program, cfg, Some("message-count-projection"), &proj.fields, Some(&proj.view), Some(cert), None, false);
    let dir = tlx_testkit::TempDir::new(tag);
    let file = dir.write("Cert.lean", &full);
    let out = std::process::Command::new("lean").args(["-t0", "-DwarningAsError=true"]).arg(&file).output();
    let Ok(output) = out else {
        return; // Lean not installed in this environment.
    };
    let stdout = String::from_utf8_lossy(&output.stdout);
    let stderr = String::from_utf8_lossy(&output.stderr);
    assert!(output.status.success(), "lean failed for {tag}:\nSTDOUT:\n{stdout}\nSTDERR:\n{stderr}");
    const ALLOWED: &[&str] = &["propext", "Classical.choice", "Quot.sound"];
    for thm in expected_axioms {
        let fq = format!("TlxOptimization.{namespace}.{thm}");
        let needle = format!("'{fq}'");
        let pos = stdout.find(&needle).unwrap_or_else(|| panic!("missing `#print axioms` for {fq}:\n{stdout}"));
        let rest = &stdout[pos..];
        if let Some(after_open) = rest.strip_prefix(&format!("'{fq}' depends on axioms: [")) {
            let close = after_open.find(']').unwrap();
            let inner = &after_open[..close];
            assert!(!inner.contains("sorryAx"), "sorryAx in {fq}: [{inner}]");
            for ax in inner.split(',').map(str::trim).filter(|s| !s.is_empty()) {
                assert!(ALLOWED.contains(&ax), "unexpected axiom `{ax}` in {fq}: [{inner}]");
            }
        } else {
            assert!(rest.starts_with(&format!("'{fq}' does not depend on any axioms")), "unexpected axioms line for {fq}:\n{rest}");
        }
    }
}

fn verify_lean_cert(tag: &str, program: &Program, cfg: &Config, proj: &FieldProjection, expected_axioms: &[&str]) {
    verify_lean_cert_ns(tag, program, cfg, proj, (proj.certificate.kind, &proj.certificate.lean), "GeneratedMessageCount", expected_axioms);
}

#[test]
fn standalone_safety_constrained_and_temporal_certificates_verify_in_lean() {
    let tla = r#"---- MODULE Broadcast ----
EXTENDS Naturals, FiniteSets
CONSTANTS Proc
VARIABLES pc, bcast, rcvd
vars == <<pc, bcast, rcvd>>
Msg == [type : {"echo", "ready"}, val : {0, 1}, sndr : Proc]
Init ==
  /\ pc = [p \in Proc |-> "init"]
  /\ bcast = {}
  /\ rcvd = [p \in Proc |-> {}]
Send(p) ==
  /\ pc[p] = "init"
  /\ \E v \in {0, 1} :
       /\ bcast' = bcast \cup {[type |-> "echo", val |-> v, sndr |-> p]}
       /\ pc' = [pc EXCEPT ![p] = "sent"]
  /\ UNCHANGED rcvd
Recv(p) ==
  /\ \E m \in bcast \ rcvd[p] :
       rcvd' = [rcvd EXCEPT ![p] = @ \cup {m}]
  /\ UNCHANGED <<pc, bcast>>
Decide(p) ==
  /\ pc[p] = "sent"
  /\ \E v \in {0, 1} : Cardinality({m \in rcvd[p] : m.type = "echo" /\ m.val = v}) >= 2
  /\ pc' = [pc EXCEPT ![p] = "done"]
  /\ UNCHANGED <<bcast, rcvd>>
Next == (\E p \in Proc : Send(p) \/ Recv(p) \/ Decide(p)) \/ UNCHANGED <<<<bcast, rcvd>>, pc>>
TypeOK ==
  /\ bcast \subseteq Msg
  /\ rcvd \in [Proc -> SUBSET Msg]
  /\ \A p \in Proc : rcvd[p] \subseteq bcast /\ Cardinality(rcvd[p]) <= 6
StateConstraint == \A p \in Proc : Cardinality(rcvd[p]) <= 4
DoneAtom == \A p \in Proc : pc[p] = "done"
====
"#;
    let cfg_src = "CONSTANTS Proc = {1, 2, 3}\nINIT Init\nNEXT Next\nINVARIANT TypeOK\n";
    let (mut program, cfg) = load_spec("msg-count-bcast", tla, cfg_src);
    let init = def_call(&mut program, "Init");
    let next = def_call(&mut program, "Next");
    let inv = [def_call(&mut program, "TypeOK")];

    // 1. Standalone safety.
    let proj = message_count_projection_with_spec(&program, &cfg, &init, &next, CheckSpec::invariants_only(&inv))
        .expect("safety message-count projection must succeed");
    assert_eq!(proj.certificate.kind, ProofCertKind::MessageCount);
    assert!(!contains_cfg_literal(&proj.view), "VIEW must never contain CfgLiteral");
    assert_eq!(proj.fields, vec!["rcvd.sndr".to_string()]);
    assert_eq!(proj.view_layout, Some(ScalarsetLayout::Plain));
    verify_lean_cert(
        "msg-count-safety-lean",
        &program,
        &cfg,
        &proj,
        &["certificate", "optimization_correct", "specification_correct", "counterexample_lifts", "deadlock_preserved"],
    );

    // 2. Constrained safety.
    let constr = [def_call(&mut program, "StateConstraint")];
    let cspec = CheckSpec { invariants: &inv, init_props: &[], constraints: &constr, action_constraints: &[], action_props: &[] };
    let cproj =
        message_count_projection_with_spec(&program, &cfg, &init, &next, cspec).expect("constrained message-count projection must succeed");
    assert_eq!(cproj.certificate.kind, ProofCertKind::MessageCount);
    verify_lean_cert(
        "msg-count-constrained-lean",
        &program,
        &cfg,
        &cproj,
        &[
            "certificate",
            "constrained_certificate",
            "constrained_optimization_correct",
            "constrained_init_counterexample_lifts",
            "constrained_step_counterexample_lifts",
            "admitted_deadlock_preserved",
        ],
    );

    // 3. Temporal liveness with `WF_vars(Next)` and computed subscript `WF_<<Cardinality(rcvd[1])>>(Next)`.
    let done_atom = [def_call(&mut program, "DoneAtom")];
    let vars_sub = def_call(&mut program, "vars");
    let wf_vars_step = Expr::new(ExprKind::AngleAction { action: next.clone(), sub: vars_sub }, init.span);
    let rcvd_1 = Expr::new(
        ExprKind::FnApp { func: Expr::new(ExprKind::Var(VarId(2)), init.span), args: vec![Expr::new(ExprKind::Num(1), init.span)] },
        init.span,
    );
    let card_sub =
        Expr::new(ExprKind::Tuple(vec![Expr::new(ExprKind::Builtin { op: B::Cardinality, args: vec![rcvd_1] }, init.span)]), init.span);
    let wf_card_step = Expr::new(ExprKind::AngleAction { action: next.clone(), sub: card_sub }, init.span);
    let fair = [
        TemporalFairness { strong: false, step: &wf_vars_step, enabled_pred: None },
        TemporalFairness { strong: false, step: &wf_card_step, enabled_pred: None },
    ];
    let action_atoms = [wf_vars_step.clone(), wf_card_step.clone()];
    let tspec = TemporalSpec { state_atoms: &done_atom, action_atoms: &action_atoms, fairness: &fair };
    let tproj = message_count_temporal_projection_with_spec(&program, &cfg, &init, &next, CheckSpec::invariants_only(&inv), tspec)
        .expect("temporal message-count projection must succeed");
    assert_eq!(tproj.certificate.kind, ProofCertKind::MessageCountTemporal);
    verify_lean_cert(
        "msg-count-temporal-lean",
        &program,
        &cfg,
        &tproj,
        &["certificate", "trace_projects", "reduced_trace_lifts", "temporal_optimization_correct", "reduced_lasso_lifts"],
    );
}

#[test]
fn flat_triple_and_alt_guard_spellings_succeed_while_nested_pair_refuses() {
    // Positive: flat ternary product `{1, 2} \X {1, 2} \X {0}` with `m \in B /\ m \notin R` (scalar buffer).
    let flat_triple = r#"---- MODULE FlatTriple ----
EXTENDS Naturals, FiniteSets
VARIABLES pool, rcvd
Msg == {1, 2} \X {1, 2} \X {0}
Init == pool = Msg /\ rcvd = {}
Next ==
  (\E m \in pool : ~(m \in rcvd) /\ rcvd' = rcvd \cup {m} /\ UNCHANGED pool)
  \/ UNCHANGED <<pool, rcvd>>
Inv == rcvd \in SUBSET Msg /\ Cardinality({m \in rcvd : m[1] = 1 /\ m[3] = 0}) <= 2
====
"#;
    let cfg_src = "INIT Init\nNEXT Next\nINVARIANT Inv\n";
    let (mut p, cfg) = load_spec("msg-count-flat-triple", flat_triple, cfg_src);
    let init = def_call(&mut p, "Init");
    let next = def_call(&mut p, "Next");
    let inv = [def_call(&mut p, "Inv")];
    let proj =
        message_count_projection_with_spec(&p, &cfg, &init, &next, CheckSpec::invariants_only(&inv)).expect("FlatTriple must succeed");
    assert_eq!(proj.fields, vec!["rcvd.[2]".to_string()]);
    assert!(!contains_cfg_literal(&proj.view));

    // Negative: nested Cartesian product `({1, 2} \X {1, 2}) \X {0}` (actual arity 2, not 3!).
    let nested_pair = r#"---- MODULE Pair ----
EXTENDS Naturals, FiniteSets
VARIABLES pool, rcvd
Msg == ({1, 2} \X {1, 2}) \X {0}
Init == pool = Msg /\ rcvd = {}
Next ==
  (\E m \in pool \ rcvd : rcvd' = rcvd \cup {m} /\ UNCHANGED pool)
  \/ UNCHANGED <<pool, rcvd>>
Inv == rcvd \in SUBSET Msg /\ Cardinality({m \in rcvd : m[2] = 0}) <= 4
====
"#;
    let (mut p2, cfg2) = load_spec("msg-count-nested-pair", nested_pair, cfg_src);
    let init2 = def_call(&mut p2, "Init");
    let next2 = def_call(&mut p2, "Next");
    let inv2 = [def_call(&mut p2, "Inv")];
    assert!(
        message_count_projection_with_spec(&p2, &cfg2, &init2, &next2, CheckSpec::invariants_only(&inv2)).is_none(),
        "nested non-atomic Cartesian product Pair must be refused"
    );
}

#[test]
fn refuses_observed_sender_pool_shrink_routes_modal_pool_and_sentinel() {
    let cfg_src = "INIT Init\nNEXT Next\nINVARIANT Inv\n";

    // 1. Observed sender identity (`m.sndr /= p`).
    let obs_sndr = r#"---- MODULE ObsSndr ----
EXTENDS Naturals, FiniteSets
VARIABLES bcast, rcvd
Proc == {1, 2}
Init == bcast = {[type |-> "a", sndr |-> p] : p \in Proc} /\ rcvd = [p \in Proc |-> {}]
Next == \E p \in Proc : \E m \in bcast \ rcvd[p] : m.sndr /= p /\ rcvd' = [rcvd EXCEPT ![p] = @ \cup {m}] /\ UNCHANGED bcast
Inv == \A p \in Proc : Cardinality(rcvd[p]) <= 2
====
"#;
    let (mut p, cfg) = load_spec("msg-count-obs-sndr", obs_sndr, cfg_src);
    let (i, n, v) = (def_call(&mut p, "Init"), def_call(&mut p, "Next"), def_call(&mut p, "Inv"));
    assert!(message_count_projection_with_spec(&p, &cfg, &i, &n, CheckSpec::invariants_only(&[v])).is_none());

    // 2. Pool shrink on non-`resetAll` branch (`bcast' = bcast \ {m}` while `UNCHANGED rcvd`).
    let pool_shrink = r#"---- MODULE PoolShrink ----
EXTENDS Naturals, FiniteSets
VARIABLES bcast, rcvd
Proc == {1, 2}
Init == bcast = {[type |-> "a", sndr |-> p] : p \in Proc} /\ rcvd = [p \in Proc |-> {}]
Next ==
  (\E p \in Proc : \E m \in bcast \ rcvd[p] : rcvd' = [rcvd EXCEPT ![p] = @ \cup {m}] /\ UNCHANGED bcast)
  \/ (\E m \in bcast : bcast' = bcast \ {m} /\ UNCHANGED rcvd)
Inv == \A p \in Proc : Cardinality(rcvd[p]) <= 2
====
"#;
    let (mut p, cfg) = load_spec("msg-count-pool-shrink", pool_shrink, cfg_src);
    let (i, n, v) = (def_call(&mut p, "Init"), def_call(&mut p, "Next"), def_call(&mut p, "Inv"));
    assert!(message_count_projection_with_spec(&p, &cfg, &i, &n, CheckSpec::invariants_only(&[v])).is_none());

    // 3. Binder-dependent multi-receiver route (`Routes`: `IF j = route[j] THEN ...`).
    let routes = r#"---- MODULE Routes ----
EXTENDS Naturals, FiniteSets
VARIABLES bcast, rcvd, route
Proc == {1, 2}
Init == bcast = {[type |-> "a", sndr |-> p] : p \in Proc} /\ rcvd = [p \in Proc |-> {}] /\ route = [p \in Proc |-> p]
Next ==
  \E m \in bcast :
    /\ rcvd' = [j \in Proc |-> IF j = route[j] THEN rcvd[j] \cup {m} ELSE rcvd[j]]
    /\ UNCHANGED <<bcast, route>>
Inv == \A p \in Proc : Cardinality(rcvd[p]) <= 2
====
"#;
    let (mut p, cfg) = load_spec("msg-count-routes", routes, cfg_src);
    let (i, n, v) = (def_call(&mut p, "Init"), def_call(&mut p, "Next"), def_call(&mut p, "Inv"));
    assert!(message_count_projection_with_spec(&p, &cfg, &i, &n, CheckSpec::invariants_only(&[v])).is_none());

    // 4. Modal state-dependent constant pool (`Pool`: `ENABLED ...`).
    let modal_pool = r#"---- MODULE Pool ----
EXTENDS Naturals, FiniteSets
VARIABLES flag, rcvd
Proc == {1, 2}
StepFlag == flag = 0 /\ flag' = 1
DynPool == IF ENABLED StepFlag THEN {[type |-> "a", sndr |-> p] : p \in Proc} ELSE {}
Init == flag = 0 /\ rcvd = {}
Next ==
  (\E m \in DynPool \ rcvd : rcvd' = rcvd \cup {m} /\ UNCHANGED flag)
  \/ (flag = 0 /\ flag' = 1 /\ UNCHANGED rcvd)
Inv == Cardinality(rcvd) <= 2
====
"#;
    let (mut p, cfg) = load_spec("msg-count-modal-pool", modal_pool, cfg_src);
    let (i, n, v) = (def_call(&mut p, "Init"), def_call(&mut p, "Next"), def_call(&mut p, "Inv"));
    assert!(message_count_projection_with_spec(&p, &cfg, &i, &n, CheckSpec::invariants_only(&[v])).is_none());

    // 5. Out-of-domain unguarded point update (`Sentinel`: `i \in 0..2` over `Proc = {1, 2}`).
    let sentinel = r#"---- MODULE Sentinel ----
EXTENDS Naturals, FiniteSets
VARIABLES bcast, rcvd
Proc == {1, 2}
Init == bcast = {[type |-> "a", sndr |-> p] : p \in Proc} /\ rcvd = [p \in Proc |-> {}]
Next ==
  \E i \in 0..2, m \in bcast :
    /\ rcvd' = [j \in Proc |-> IF j = i THEN rcvd[j] \cup {m} ELSE rcvd[j]]
    /\ UNCHANGED bcast
Inv == \A p \in Proc : Cardinality(rcvd[p]) <= 2
====
"#;
    let (mut p, cfg) = load_spec("msg-count-sentinel", sentinel, cfg_src);
    let (i, n, v) = (def_call(&mut p, "Init"), def_call(&mut p, "Next"), def_call(&mut p, "Inv"));
    assert!(message_count_projection_with_spec(&p, &cfg, &i, &n, CheckSpec::invariants_only(&[v])).is_none());
}

#[test]
fn build_count_map_layout_preserves_int_key_tags_from_pool_and_keeps_leaf_counts_plain() {
    let tla = r#"---- MODULE LayoutTest ----
EXTENDS Naturals, FiniteSets
CONSTANTS Proc
VARIABLES bcast, rcvd
Init == bcast = {} /\ rcvd = [p \in Proc |-> {}]
Next ==
  (\E p \in Proc, v \in Proc : bcast' = bcast \cup {[val |-> v, sndr |-> p]} /\ UNCHANGED rcvd)
  \/ (\E p \in Proc : \E m \in bcast \ rcvd[p] : rcvd' = [rcvd EXCEPT ![p] = @ \cup {m}] /\ UNCHANGED bcast)
Inv == \A p \in Proc : Cardinality({m \in rcvd[p] : m.val = p}) <= 2
====
"#;
    let cfg_src = "CONSTANTS Proc = {1, 2}\nINIT Init\nNEXT Next\nINVARIANT Inv\n";
    let (mut program, cfg) = load_spec("msg-count-layout", tla, cfg_src);
    let init_e = def_call(&mut program, "Init");
    let next_e = def_call(&mut program, "Next");
    let inv_e = def_call(&mut program, "Inv");
    let mut expand = SymNormalizer::for_phase_with_config(&program, &cfg);
    let init_norm = expand.normalize(&init_e).unwrap();
    let next_norm = expand.normalize(&next_e).unwrap();
    let inv_norm = expand.normalize(&inv_e).unwrap();
    let init_b = branches_with_if(&init_norm).unwrap();
    let step_b = branches_with_if(&next_norm).unwrap();
    let domains = Domains::infer(&program, &cfg, &init_b, &step_b).unwrap();
    let cands = analyze::discover_candidates(&program, &domains, &init_b, &step_b, init_norm.span);
    let empty_keys = MovedKeys::default();
    let const_info = collect_const_info(&program, &cfg);
    let mut totality = TotalityChecker::with_const_info(&program, &[], &empty_keys, const_info, &init_norm, &next_norm, None);
    totality.set_allow_unbounded_seq_len(true);
    let (plan, _) = verify_candidate(
        &program,
        &domains,
        Some(&totality),
        cands.into_iter().next().unwrap(),
        &next_norm,
        CheckSpec::invariants_only(std::slice::from_ref(&inv_norm)),
        None,
    )
    .unwrap();

    // Standalone (`None`) returns `Plain`.
    assert_eq!(build_count_map_layout(&program, &plan, None), ScalarsetLayout::Plain);

    // Stage 9 symmetry seam: pool has `Set(Record { sndr: IntKey(0), val: IntKey(0) })`,
    // while `rcvd` started `{}` (`Func { dom: IntKey(0), range: Set(Plain) }`).
    let pool_layout = ScalarsetLayout::Set(Box::new(ScalarsetLayout::Record(BTreeMap::from([
        (Arc::from("sndr"), ScalarsetLayout::IntKey(0)),
        (Arc::from("val"), ScalarsetLayout::IntKey(0)),
    ]))));
    let rcvd_layout = ScalarsetLayout::Func {
        dom: Box::new(ScalarsetLayout::IntKey(0)),
        range: Box::new(ScalarsetLayout::Set(Box::new(ScalarsetLayout::Plain))),
    };
    let vl = build_count_map_layout(&program, &plan, Some(&[pool_layout.clone(), rcvd_layout]));
    let expected_rcvd = ScalarsetLayout::Func {
        dom: Box::new(ScalarsetLayout::IntKey(0)),
        range: Box::new(ScalarsetLayout::Func { dom: Box::new(ScalarsetLayout::IntKey(0)), range: Box::new(ScalarsetLayout::Plain) }),
    };
    assert_eq!(vl, ScalarsetLayout::Tuple(vec![pool_layout, expected_rcvd]));

    // Verify `rewrite_to_count_expr` emits a `MapThenFoldSet` sum for `Cardinality(rcvd[p])`.
    let mut fresh = next_fresh_local(&program, std::slice::from_ref(&inv_norm));
    let pre_c = Expr::new(ExprKind::Var(plan.buf_var), inv_norm.span);
    let post_c = Expr::new(ExprKind::Builtin { op: B::Prime, args: vec![pre_c.clone()] }, inv_norm.span);
    let rw = rewrite::rewrite_to_count_expr(&plan, Some(&domains), &inv_norm, &pre_c, &post_c, &mut fresh)
        .expect("Cardinality observation must rewrite to count expression");
    assert!(format!("{rw:?}").contains("MapThenFoldSet"), "expected MapThenFoldSet in rewritten expr:\n{rw:?}");

    // Verify `observe` and `rewrite_to_count_expr` agree on constant-evaluated tuple selectors
    // (`CONST TagSlot = 2`) in computed fairness subscripts, while `domains = None` rejects non-literals.
    let const_slot_tla = r#"---- MODULE ConstSlotTuple ----
EXTENDS Naturals, FiniteSets
CONSTANTS TagSlot
VARIABLES rcvd, done
Msg == {1, 2} \X {"a", "b"}
Init == rcvd = {} /\ done = FALSE
Next ==
  \/ (\E m \in Msg \ rcvd : rcvd' = rcvd \cup {m} /\ UNCHANGED done)
  \/ (Cardinality({m \in rcvd : m[TagSlot] = "a"}) > 0 /\ ~done /\ done' = TRUE /\ UNCHANGED rcvd)
Sub == <<done, Cardinality({m \in rcvd : m[TagSlot] = "a"})>>
Done == done
====
"#;
    let const_slot_cfg = "CONSTANT TagSlot = 2\nINIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n";
    let (mut pt, ct) = load_spec("msg-count-const-slot-tuple", const_slot_tla, const_slot_cfg);
    let (it, nt, subt, dt) = (def_call(&mut pt, "Init"), def_call(&mut pt, "Next"), def_call(&mut pt, "Sub"), def_call(&mut pt, "Done"));
    let step_sub = Expr::new(ExprKind::AngleAction { action: nt.clone(), sub: subt.clone() }, it.span);
    let fair_sub = [TemporalFairness { strong: false, step: &step_sub, enabled_pred: None }];
    let ts_sub = TemporalSpec { state_atoms: std::slice::from_ref(&dt), action_atoms: &[], fairness: &fair_sub };
    let proj_sub = message_count_temporal_projection_with_spec(&pt, &ct, &it, &nt, CheckSpec::default(), ts_sub)
        .expect("computed fairness subscript with CONST tuple selector must certify across observe and rewrite");
    assert_eq!(proj_sub.fields, vec!["rcvd.[1]".to_string()]);
    // Also verify the shared field recognizer's explicit `domains = None` literal-only mode rejects CONST selectors.
    let mut exp_t = SymNormalizer::for_phase_with_config(&pt, &ct);
    let ci_t = collect_const_info(&pt, &ct);
    let init_t = simplify_pure_const_with(&exp_t.normalize(&it).unwrap(), &ci_t);
    let next_t = simplify_pure_const_with(&exp_t.normalize(&nt).unwrap(), &ci_t);
    let sub_t_raw = exp_t.normalize(&subt).unwrap();
    let ib_t = branches_with_if(&init_t).unwrap();
    let sb_t = branches_with_if(&next_t).unwrap();
    let doms_t = Domains::infer_with_bounded_choose(&pt, &ct, &ib_t, &sb_t).unwrap();
    let empty_keys = MovedKeys::default();
    let tc_t = TotalityChecker::with_const_info(&pt, &[], &empty_keys, ci_t, &init_t, &next_t, None);
    let cand_t = analyze::discover_candidates(&pt, &doms_t, &ib_t, &sb_t, it.span).into_iter().next().unwrap();
    let (plan_t, _) = verify_candidate(&pt, &doms_t, Some(&tc_t), cand_t, &next_t, CheckSpec::default(), None).unwrap();
    let mut fresh_t = next_fresh_local(&pt, std::slice::from_ref(&sub_t_raw));
    let pre_t = Expr::new(ExprKind::Var(plan_t.buf_var), sub_t_raw.span);
    let post_t = Expr::new(ExprKind::Builtin { op: B::Prime, args: vec![pre_t.clone()] }, sub_t_raw.span);
    assert!(rewrite::rewrite_to_count_expr(&plan_t, Some(&doms_t), &sub_t_raw, &pre_t, &post_t, &mut fresh_t).is_some());
    assert!(rewrite::rewrite_to_count_expr(&plan_t, None, &sub_t_raw, &pre_t, &post_t, &mut fresh_t).is_none());
}

#[test]
fn reset_all_with_pool_shrink_succeeds_while_subset_reset_with_wf_vars_and_choose_refuse() {
    // 1. Simultaneous `resetAll` + pool shrink is sound (`stepOk (.resetAll .empty) false = true`).
    let reset_shrink = r#"---- MODULE ResetShrink ----
EXTENDS Naturals, FiniteSets
VARIABLES bcast, rcvd
Proc == {1, 2}
Init == bcast = {[type |-> "a", sndr |-> p] : p \in Proc} /\ rcvd = [p \in Proc |-> {}]
Next ==
  (\E p \in Proc : \E m \in bcast \ rcvd[p] : rcvd' = [rcvd EXCEPT ![p] = @ \cup {m}] /\ UNCHANGED bcast)
  \/ (\E m \in bcast : bcast' = bcast \ {m} /\ rcvd' = [p \in Proc |-> {}])
Inv == \A p \in Proc : rcvd[p] \subseteq bcast /\ Cardinality({m \in rcvd[p] : m.type = "a"}) <= 2
====
"#;
    let cfg_src = "INIT Init\nNEXT Next\nINVARIANT Inv\n";
    let (mut p, cfg) = load_spec("msg-count-reset-shrink", reset_shrink, cfg_src);
    let (i, n, v) = (def_call(&mut p, "Init"), def_call(&mut p, "Next"), def_call(&mut p, "Inv"));
    let proj = message_count_projection_with_spec(&p, &cfg, &i, &n, CheckSpec::invariants_only(&[v]))
        .expect("resetAll with pool shrink must succeed");
    verify_lean_cert(
        "msg-count-reset-shrink-lean",
        &p,
        &cfg,
        &proj,
        &["certificate", "optimization_correct", "specification_correct", "counterexample_lifts", "deadlock_preserved"],
    );

    // 2. `WF_vars(Next)` must refuse when a `resetIdx .subsetPool` branch exists (`stepBufPreservesBufEq = false`).
    let subset_reset_fair = r#"---- MODULE SubsetResetFair ----
EXTENDS Naturals, FiniteSets
VARIABLES bcast, rcvd
vars == <<bcast, rcvd>>
Proc == {1, 2}
Init == bcast = {[type |-> "a", sndr |-> p] : p \in Proc} /\ rcvd = [p \in Proc |-> {}]
Next ==
  \E p \in Proc : \E S \in SUBSET bcast : rcvd' = [rcvd EXCEPT ![p] = S] /\ UNCHANGED bcast
Inv == \A p \in Proc : Cardinality({m \in rcvd[p] : m.type = "a"}) <= 2
====
"#;
    let (mut p2, cfg2) = load_spec("msg-count-subset-reset-fair", subset_reset_fair, cfg_src);
    let (i2, n2, v2, vars2) = (def_call(&mut p2, "Init"), def_call(&mut p2, "Next"), def_call(&mut p2, "Inv"), def_call(&mut p2, "vars"));
    let step_vars = Expr::new(ExprKind::AngleAction { action: n2.clone(), sub: vars2 }, i2.span);
    let fair = [TemporalFairness { strong: false, step: &step_vars, enabled_pred: None }];
    let tspec = TemporalSpec { state_atoms: &[], action_atoms: std::slice::from_ref(&step_vars), fairness: &fair };
    assert!(
        message_count_temporal_projection_with_spec(&p2, &cfg2, &i2, &n2, CheckSpec::invariants_only(&[v2]), tspec).is_none(),
        "WF_vars must refuse when resetIdx(subsetPool) breaks stepBufPreservesBufEq"
    );

    // 3. `CHOOSE m \in rcvd[p] : TRUE` in an invariant must be refused.
    let choose_obs = r#"---- MODULE ChooseObs ----
EXTENDS Naturals, FiniteSets
VARIABLES bcast, rcvd
Proc == {1, 2}
Init == bcast = {[type |-> "a", sndr |-> p] : p \in Proc} /\ rcvd = [p \in Proc |-> {}]
Next == \E p \in Proc : \E m \in bcast \ rcvd[p] : rcvd' = [rcvd EXCEPT ![p] = @ \cup {m}] /\ UNCHANGED bcast
Inv == rcvd[1] /= {} => (CHOOSE m \in rcvd[1] : TRUE).type = "a"
====
"#;
    let (mut p3, cfg3) = load_spec("msg-count-choose-obs", choose_obs, cfg_src);
    let (i3, n3, v3) = (def_call(&mut p3, "Init"), def_call(&mut p3, "Next"), def_call(&mut p3, "Inv"));
    assert!(
        message_count_projection_with_spec(&p3, &cfg3, &i3, &n3, CheckSpec::invariants_only(&[v3])).is_none(),
        "CHOOSE over buffer set must be refused"
    );

    // 4. Indexing `EXCEPT ![m.sndr]` observes `m.sndr`; must refuse when no other unobserved field exists.
    let target_idx_obs = r#"---- MODULE TargetIdxObs ----
EXTENDS Naturals, FiniteSets
VARIABLES bcast, rcvd
Proc == {1, 2}
Init == bcast = {[type |-> "a", sndr |-> p] : p \in Proc} /\ rcvd = [p \in Proc |-> {}]
Next == \E m \in bcast : rcvd' = [rcvd EXCEPT ![m.sndr] = @ \cup {m}] /\ UNCHANGED bcast
Inv == \A p \in Proc : Cardinality({m \in rcvd[p] : m.type = "a"}) <= 2
====
"#;
    let (mut p4, cfg4) = load_spec("msg-count-target-idx-obs", target_idx_obs, cfg_src);
    let (i4, n4, v4) = (def_call(&mut p4, "Init"), def_call(&mut p4, "Next"), def_call(&mut p4, "Inv"));
    assert!(
        message_count_projection_with_spec(&p4, &cfg4, &i4, &n4, CheckSpec::invariants_only(&[v4])).is_none(),
        "EXCEPT ![m.sndr] observes sndr and must refuse when no unobserved field remains"
    );

    // 5. Scalar `rcvd' = rcvd \cup bcast'` when `bcast` shrinks (`pool_mono = false`) must be refused.
    let scalar_shrink_cup = r#"---- MODULE ScalarShrinkCup ----
EXTENDS Naturals, FiniteSets
VARIABLES bcast, rcvd
Proc == {1, 2}
Init == bcast = {[type |-> "a", sndr |-> p] : p \in Proc} /\ rcvd = {}
Next ==
  (\E m \in bcast \ rcvd : rcvd' = rcvd \cup {m} /\ UNCHANGED bcast)
  \/ (bcast' = {} /\ rcvd' = rcvd \cup bcast')
Inv == Cardinality({m \in rcvd : m.type = "a"}) <= 2
====
"#;
    let (mut p5, cfg5) = load_spec("msg-count-scalar-shrink-cup", scalar_shrink_cup, cfg_src);
    let (i5, n5, v5) = (def_call(&mut p5, "Init"), def_call(&mut p5, "Next"), def_call(&mut p5, "Inv"));
    assert!(
        message_count_projection_with_spec(&p5, &cfg5, &i5, &n5, CheckSpec::invariants_only(&[v5])).is_none(),
        "scalar rcvd' = rcvd \\cup bcast' with shrinking bcast must be refused"
    );
}

#[test]
fn batch_routing_overflow_quantifiers_and_existential_receipt_guards() {
    let cfg_src = "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";

    // 1. Batch routing via `sb.subset_binder` in BOTH EXCEPT and comprehension writes must refuse.
    for (tag, update) in [
        ("except", "R' = [R EXCEPT ![Route(S)] = @ \\cup S]"),
        ("comp", "R' = [j \\in Proc |-> IF j = Route(S) THEN R[j] \\cup S ELSE R[j]]"),
    ] {
        let batch = format!(
            r#"---- MODULE Batch ----
EXTENDS Naturals, FiniteSets
VARIABLES R, pc
Proc == {{1, 2}}
Msg == [kind : {{"ack"}}, sndr : Proc]
Route(S) == IF [kind |-> "ack", sndr |-> 2] \in S THEN 2 ELSE 1
Init == R = [p \in Proc |-> {{}}] /\ pc = 0
Next ==
  \/ (pc = 0 /\ \E m \in Msg : R' = [R EXCEPT ![1] = @ \cup {{m}}] /\ pc' = 1)
  \/ (pc = 1 /\ \E S \in SUBSET Msg : {update} /\ pc' = 2)
Inv == Cardinality(R[1]) <= 1
====
"#
        );
        let (mut p, cfg) = load_spec(&format!("msg-count-batch-{tag}"), &batch, cfg_src);
        let (i, n, v) = (def_call(&mut p, "Init"), def_call(&mut p, "Next"), def_call(&mut p, "Inv"));
        assert!(
            message_count_projection_with_spec(&p, &cfg, &i, &n, CheckSpec::invariants_only(&[v])).is_none(),
            "batch routing via subset_binder ({tag}) must refuse"
        );
    }

    // 2. Short-circuit overflowing quantifiers & filtered buffer sets must refuse in Inv, Next guard, and temporal.
    let order_inv = r#"---- MODULE Order ----
EXTENDS Naturals, FiniteSets
VARIABLE R
Msg == {1, 2} \X {1, 2147483647}
Init == R = {}
Next == Cardinality(R) < 2 /\ \E m \in Msg \ R : R' = R \cup {m}
Inv == (\E m \in R : m[2] = 1) => (\E m \in R : m[2] + 1 > 1)
SafeInv == (\E m \in R : m[2] = 1) => (\E m \in R : m[2] >= 1)
====
"#;
    let (mut po, cfgo) = load_spec("msg-count-order-inv", order_inv, cfg_src);
    let (io, no, vo, v_safe) =
        (def_call(&mut po, "Init"), def_call(&mut po, "Next"), def_call(&mut po, "Inv"), def_call(&mut po, "SafeInv"));
    assert!(
        message_count_projection_with_spec(&po, &cfgo, &io, &no, CheckSpec::invariants_only(std::slice::from_ref(&vo))).is_none(),
        "overflowing short-circuit existential in Inv must refuse"
    );
    assert!(
        message_count_projection_with_spec(&po, &cfgo, &io, &no, CheckSpec::invariants_only(std::slice::from_ref(&v_safe))).is_some(),
        "total short-circuit existential over sparse large-int domain must succeed"
    );
    let tspec_order = TemporalSpec { state_atoms: std::slice::from_ref(&vo), action_atoms: &[], fairness: &[] };
    assert!(
        message_count_temporal_projection_with_spec(&po, &cfgo, &io, &no, CheckSpec::invariants_only(&[v_safe]), tspec_order).is_none(),
        "overflowing short-circuit existential in temporal state atom must refuse"
    );

    // 3. Overflowing hoisted existential guard in Next must refuse.
    let order_guard = r#"---- MODULE OrderGuard ----
EXTENDS Naturals, FiniteSets
VARIABLES R, done
Msg == {1, 2} \X {1, 2147483647}
Init == R = {} /\ done = FALSE
Next ==
  \/ (Cardinality(R) < 2 /\ \E m \in Msg \ R : R' = R \cup {m} /\ UNCHANGED done)
  \/ ((\E m \in R : m[2] + 1 > 1) /\ done' = TRUE /\ UNCHANGED R)
Inv == TRUE
====
"#;
    let (mut pg, cfgg) = load_spec("msg-count-order-guard", order_guard, cfg_src);
    let (ig, ng, vg) = (def_call(&mut pg, "Init"), def_call(&mut pg, "Next"), def_call(&mut pg, "Inv"));
    assert!(
        message_count_projection_with_spec(&pg, &cfgg, &ig, &ng, CheckSpec::invariants_only(&[vg])).is_none(),
        "overflowing hoisted existential guard in Next must refuse"
    );

    // 4. Ordinary existential receipt guard in Decide(p): tag-only succeeds, sender-sensitive refuses.
    let mk_exist_guard = |guard: &str| {
        format!(
            r#"---- MODULE ExistGuard ----
EXTENDS Naturals, FiniteSets
VARIABLES pc, bcast, rcvd
Proc == {{1, 2, 3}}
Msg == [type : {{"echo", "ready"}}, sndr : Proc]
Init == pc = [p \in Proc |-> "init"] /\ bcast = {{}} /\ rcvd = [p \in Proc |-> {{}}]
SendEcho(p) == pc[p] = "init" /\ bcast' = bcast \cup {{[type |-> "echo", sndr |-> p]}} /\ pc' = [pc EXCEPT ![p] = "sent"] /\ UNCHANGED rcvd
Recv(p) == (\E m \in bcast \ rcvd[p] : rcvd' = [rcvd EXCEPT ![p] = @ \cup {{m}}]) /\ UNCHANGED <<pc, bcast>>
Decide(p) == pc[p] = "sent" /\ ({guard}) /\ bcast' = bcast \cup {{[type |-> "ready", sndr |-> p]}} /\ pc' = [pc EXCEPT ![p] = "done"] /\ UNCHANGED rcvd
Next == (\E p \in Proc : SendEcho(p) \/ Recv(p) \/ Decide(p)) \/ UNCHANGED <<pc, bcast, rcvd>>
Inv == \A p \in Proc : rcvd[p] \subseteq bcast
====
"#
        )
    };
    let (mut pe1, cfge1) = load_spec("msg-count-exist-ok", &mk_exist_guard(r#"\E m \in rcvd[p] : m.type = "echo""#), cfg_src);
    let (ie1, ne1, ve1) = (def_call(&mut pe1, "Init"), def_call(&mut pe1, "Next"), def_call(&mut pe1, "Inv"));
    let proj_e1 = message_count_projection_with_spec(&pe1, &cfge1, &ie1, &ne1, CheckSpec::invariants_only(&[ve1]))
        .expect("tag-only existential receipt guard must succeed");
    assert_eq!(proj_e1.fields, vec!["rcvd.sndr"]);
    let (mut pe2, cfge2) =
        load_spec("msg-count-exist-sndr", &mk_exist_guard(r#"\E m \in rcvd[p] : m.type = "echo" /\ m.sndr = p"#), cfg_src);
    let (ie2, ne2, ve2) = (def_call(&mut pe2, "Init"), def_call(&mut pe2, "Next"), def_call(&mut pe2, "Inv"));
    assert!(
        message_count_projection_with_spec(&pe2, &cfge2, &ie2, &ne2, CheckSpec::invariants_only(&[ve2])).is_none(),
        "sender-sensitive existential receipt guard reading both type and sndr must refuse"
    );
    // When only `m.sndr` is read (and `m.type` is unread), `sndr` must remain observed (forgetting only `type`).
    let (mut pe3, cfge3) = load_spec("msg-count-exist-sndr-only", &mk_exist_guard(r#"\E m \in rcvd[p] : m.sndr = p"#), cfg_src);
    let (ie3, ne3, ve3) = (def_call(&mut pe3, "Init"), def_call(&mut pe3, "Next"), def_call(&mut pe3, "Inv"));
    let proj_e3 = message_count_projection_with_spec(&pe3, &cfge3, &ie3, &ne3, CheckSpec::invariants_only(&[ve3]))
        .expect("reading only sndr may forget unread type while preserving sndr");
    assert_eq!(proj_e3.fields, vec!["rcvd.type"]);
}

#[test]
fn record_union_choose_stutter_fairness_and_dependent_guard_binders() {
    let cfg_src = "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";

    // 1a. Same-schema tag-split record union covers TypeOK and outer receipt bound.
    let split_union = r#"---- MODULE SplitUnion ----
EXTENDS Naturals, FiniteSets
VARIABLES bcast, rcvd
Proc == {1, 2}
Msg == [type : {"echo"}, sndr : Proc] \cup [type : {"ready"}, sndr : Proc]
Init == bcast = {} /\ rcvd = [p \in Proc |-> {}]
Next ==
  (\E p \in Proc : bcast' = bcast \cup {[type |-> "echo", sndr |-> p]} /\ UNCHANGED rcvd)
  \/ (\E p \in Proc : bcast' = bcast \cup {[type |-> "ready", sndr |-> p]} /\ UNCHANGED rcvd)
  \/ (\E p \in Proc : \E m \in Msg : m \in bcast /\ m \notin rcvd[p] /\ rcvd' = [rcvd EXCEPT ![p] = @ \cup {m}] /\ UNCHANGED bcast)
Inv == rcvd \in [Proc -> SUBSET Msg] /\ \A p \in Proc : Cardinality({m \in rcvd[p] : m.type = "echo"}) <= 2
====
"#;
    let (mut p1, c1) = load_spec("msg-count-split-union", split_union, cfg_src);
    let (i1, n1, v1) = (def_call(&mut p1, "Init"), def_call(&mut p1, "Next"), def_call(&mut p1, "Inv"));
    assert!(
        message_count_projection_with_spec(&p1, &c1, &i1, &n1, CheckSpec::invariants_only(&[v1])).is_some(),
        "same-schema tag-split record union must certify"
    );

    // 1b. Correlated union with uncovered cross-product `(type="a", val=2)` must refuse.
    let correlated_union = r#"---- MODULE CorrelatedUnion ----
EXTENDS Naturals, FiniteSets
VARIABLES bcast, rcvd
Proc == {1, 2}
Msg == [type : {"a"}, val : {1}, sndr : Proc] \cup [type : {"b"}, val : {2}, sndr : Proc]
Init == bcast = {} /\ rcvd = [p \in Proc |-> {}]
Next ==
  (\E p \in Proc : bcast' = bcast \cup {[type |-> "a", val |-> 1, sndr |-> p]} /\ UNCHANGED rcvd)
  \/ (\E p \in Proc : bcast' = bcast \cup {[type |-> "b", val |-> 2, sndr |-> p]} /\ UNCHANGED rcvd)
  \/ (\E p \in Proc : \E m \in bcast \ rcvd[p] : rcvd' = [rcvd EXCEPT ![p] = @ \cup {m}] /\ UNCHANGED bcast)
Inv == rcvd \in [Proc -> SUBSET Msg] /\ \A p \in Proc : Cardinality({m \in rcvd[p] : m.type = "a"}) <= 2
====
"#;
    let (mut p2, c2) = load_spec("msg-count-corr-union", correlated_union, cfg_src);
    let (i2, n2, v2) = (def_call(&mut p2, "Init"), def_call(&mut p2, "Next"), def_call(&mut p2, "Inv"));
    assert!(
        message_count_projection_with_spec(&p2, &c2, &i2, &n2, CheckSpec::invariants_only(&[v2])).is_none(),
        "correlated record union with uncovered field combinations must refuse"
    );

    // 2. Bounded CHOOSE over retained Values preserves finite payload domain.
    let choose_val = r#"---- MODULE ChooseVal ----
EXTENDS Naturals, FiniteSets
VARIABLES v, bcast, rcvd
Proc == {1, 2}
Values == {"v1", "v2"}
Msg == [type : {"p"}, value : Values, sndr : Proc]
Init == v \in [Proc -> Values] /\ bcast = {} /\ rcvd = [p \in Proc |-> {}]
Next ==
  (\E p \in Proc : bcast' = bcast \cup {[type |-> "p", value |-> v[p], sndr |-> p]} /\ UNCHANGED <<v, rcvd>>)
  \/ (\E p \in Proc : v' = [v EXCEPT ![p] = CHOOSE tv \in Values : tv = v[p]] /\ UNCHANGED <<bcast, rcvd>>)
  \/ (\E p \in Proc : \E m \in bcast \ rcvd[p] : rcvd' = [rcvd EXCEPT ![p] = @ \cup {m}] /\ UNCHANGED <<v, bcast>>)
Inv == \A p \in Proc : Cardinality({m \in rcvd[p] : m.type = "p" /\ m.value = "v1"}) <= 2
====
"#;
    let (mut p3, c3) = load_spec("msg-count-choose-val", choose_val, cfg_src);
    let (i3, n3, v3) = (def_call(&mut p3, "Init"), def_call(&mut p3, "Next"), def_call(&mut p3, "Inv"));
    assert!(
        message_count_projection_with_spec(&p3, &c3, &i3, &n3, CheckSpec::invariants_only(&[v3])).is_some(),
        "bounded CHOOSE over retained Values must preserve finite broadcast payload domain"
    );

    // 3. Equivalent fairness `WF_vars(Work)` when `Next == Work \/ UNCHANGED vars` succeeds;
    //    omitting a non-stuttering branch (`NextWithExtra == Work \/ Extra`) refuses.
    let stutter_fair = r#"---- MODULE StutterFair ----
EXTENDS Naturals, FiniteSets
VARIABLES pc, bcast, rcvd
vars == <<pc, bcast, rcvd>>
Proc == {1, 2}
Work ==
  (\E p \in Proc : pc[p] = 0 /\ pc' = [pc EXCEPT ![p] = 1] /\ bcast' = bcast \cup {[type |-> "a", sndr |-> p]} /\ UNCHANGED rcvd)
  \/ (\E p \in Proc : \E m \in bcast \ rcvd[p] : rcvd' = [rcvd EXCEPT ![p] = @ \cup {m}] /\ UNCHANGED <<pc, bcast>>)
Extra == \E p \in Proc : pc[p] = 1 /\ pc' = [pc EXCEPT ![p] = 2] /\ UNCHANGED <<bcast, rcvd>>
Init == pc = [p \in Proc |-> 0] /\ bcast = {} /\ rcvd = [p \in Proc |-> {}]
Next == Work \/ UNCHANGED vars
NextWithExtra == Work \/ Extra
Inv == \A p \in Proc : Cardinality({m \in rcvd[p] : m.type = "a"}) <= 2
====
"#;
    let (mut p4, c4) = load_spec("msg-count-stutter-fair", stutter_fair, cfg_src);
    let (i4, n4, n4_extra, v4, w4, vars4) = (
        def_call(&mut p4, "Init"),
        def_call(&mut p4, "Next"),
        def_call(&mut p4, "NextWithExtra"),
        def_call(&mut p4, "Inv"),
        def_call(&mut p4, "Work"),
        def_call(&mut p4, "vars"),
    );
    let step_work = Expr::new(ExprKind::AngleAction { action: w4, sub: vars4 }, i4.span);
    let fair_work = [TemporalFairness { strong: false, step: &step_work, enabled_pred: None }];
    let ts_work = TemporalSpec { state_atoms: &[], action_atoms: std::slice::from_ref(&step_work), fairness: &fair_work };
    assert!(
        message_count_temporal_projection_with_spec(&p4, &c4, &i4, &n4, CheckSpec::invariants_only(std::slice::from_ref(&v4)), ts_work)
            .is_some(),
        "WF_vars(Work) must succeed when Next only adds UNCHANGED vars"
    );
    assert!(
        message_count_temporal_projection_with_spec(&p4, &c4, &i4, &n4_extra, CheckSpec::invariants_only(&[v4]), ts_work).is_none(),
        "omitting a non-stuttering branch from WF_vars(Work) must refuse"
    );

    // 4. Dependent and nested hoisted guard binders must respect strict totality.
    let mk_dep = |guard: &str| {
        format!(
            r#"---- MODULE DepGuard ----
EXTENDS Naturals, FiniteSets
VARIABLES R, done
Msg == {{1, 2}} \X {{1, 2147483647}}
Init == R = {{}} /\ done = FALSE
Next ==
  \/ (Cardinality(R) < 2 /\ \E m \in Msg \ R : R' = R \cup {{m}} /\ UNCHANGED done)
  \/ (({guard}) /\ done' = TRUE /\ UNCHANGED R)
Inv == done => Cardinality(R) > 0
====
"#
        )
    };
    for (tag, bad_guard) in [
        ("dep", r#"\E m \in R : \E v \in {m[2]} : v + 1 > 1"#),
        ("nested", r#"\E m \in R : \E v \in {1, 2147483647} : m[2] = v /\ v + 1 > 1"#),
    ] {
        let (mut pd, cd) = load_spec(&format!("msg-count-dep-{tag}"), &mk_dep(bad_guard), cfg_src);
        let (id, nd, vd) = (def_call(&mut pd, "Init"), def_call(&mut pd, "Next"), def_call(&mut pd, "Inv"));
        assert!(
            message_count_projection_with_spec(&pd, &cd, &id, &nd, CheckSpec::invariants_only(&[vd])).is_none(),
            "overflowing dependent/nested hoisted buffer guard ({tag}) must refuse"
        );
    }
    let (mut ps, cs) = load_spec("msg-count-dep-safe", &mk_dep(r#"\E m \in R : \E v \in {m[2]} : v >= 1"#), cfg_src);
    let (is, ns, vs) = (def_call(&mut ps, "Init"), def_call(&mut ps, "Next"), def_call(&mut ps, "Inv"));
    assert!(
        message_count_projection_with_spec(&ps, &cs, &is, &ns, CheckSpec::invariants_only(&[vs])).is_some(),
        "total dependent hoisted buffer guard must certify"
    );
}

#[test]
fn dropped_action_stutter_branches_require_observation_and_strict_totality() {
    let cfg_src = "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n";
    let fair_idle = r#"---- MODULE FairIdleUnit ----
EXTENDS Naturals, FiniteSets
VARIABLES R, done
vars == <<R, done>>
Msg == [sndr : {1, 2}, seq : {2147483647}]
Init == R = {} /\ done = FALSE
Receive == R = {} /\ \E m \in Msg : R' = R \cup {m} /\ UNCHANGED done
Finish == R /= {} /\ ~done /\ done' = TRUE /\ UNCHANGED R
Next == Receive \/ Finish
IdleOverflow == (\E m \in R : m.sndr = 2 /\ m.seq + 1 > 0) /\ UNCHANGED vars
IdleChoose == R /= {} /\ (CHOOSE m \in R : m.sndr = 1).seq > 0 /\ UNCHANGED vars
IdleDepBound == (\E m \in R : \E v \in {m.seq} : v + 1 > 0) /\ UNCHANGED vars
ActOverflow == IdleOverflow \/ Next
ActChoose == IdleChoose \/ Next
ActDepBound == IdleDepBound \/ Next
EventuallyDone == done
====
"#;
    let (mut prog, cfg) = load_spec("msg-count-fair-idle-unit", fair_idle, cfg_src);
    let (init, next, vars, done) =
        (def_call(&mut prog, "Init"), def_call(&mut prog, "Next"), def_call(&mut prog, "vars"), def_call(&mut prog, "EventuallyDone"));
    let next_step = Expr::new(ExprKind::AngleAction { action: next.clone(), sub: vars.clone() }, init.span);
    for act_name in ["ActOverflow", "ActChoose", "ActDepBound"] {
        let act = def_call(&mut prog, act_name);
        let step = Expr::new(ExprKind::AngleAction { action: act.clone(), sub: vars.clone() }, init.span);
        let box_act = Expr::new(ExprKind::BoxAction { action: act, sub: vars.clone() }, init.span);
        let enabled_step = Expr::new(ExprKind::Builtin { op: B::Enabled, args: vec![step.clone()] }, init.span);

        // WF/SF with graph enabledness and explicit ENABLED predicate.
        for strong in [false, true] {
            for ep in [None, Some(&enabled_step)] {
                let fair = [TemporalFairness { strong, step: &step, enabled_pred: ep }];
                let ts = TemporalSpec { state_atoms: std::slice::from_ref(&done), action_atoms: &[], fairness: &fair };
                assert!(
                    message_count_temporal_projection_with_spec(&prog, &cfg, &init, &next, CheckSpec::default(), ts).is_none(),
                    "{act_name} (strong={strong}, ep={}) must refuse fairness",
                    ep.is_some()
                );
            }
        }
        // Action atom `<<Idle \/ Next>>_vars`.
        let ts_atom = TemporalSpec { state_atoms: std::slice::from_ref(&done), action_atoms: std::slice::from_ref(&step), fairness: &[] };
        assert!(
            message_count_temporal_projection_with_spec(&prog, &cfg, &init, &next, CheckSpec::default(), ts_atom).is_none(),
            "{act_name} must refuse action atom"
        );
        // Box action property `[Idle \/ Next]_vars`.
        let spec_box = CheckSpec { action_props: std::slice::from_ref(&box_act), ..CheckSpec::default() };
        assert!(
            message_count_projection_with_spec(&prog, &cfg, &init, &next, spec_box).is_none(),
            "{act_name} must refuse BoxAction property"
        );
        // Fairness on `Next` with mismatched `enabled_pred = ENABLED <<Idle \/ Next>>_vars`.
        let fair_ep = [TemporalFairness { strong: false, step: &next_step, enabled_pred: Some(&enabled_step) }];
        let ts_ep = TemporalSpec { state_atoms: std::slice::from_ref(&done), action_atoms: &[], fairness: &fair_ep };
        assert!(
            message_count_temporal_projection_with_spec(&prog, &cfg, &init, &next, CheckSpec::default(), ts_ep).is_none(),
            "{act_name} must refuse mismatched enabled_pred"
        );
    }

    // Observation and positive controls on a 2-field message record.
    let obs_idle = r#"---- MODULE FairIdleObsUnit ----
EXTENDS Naturals, FiniteSets
VARIABLES R, done
vars == <<R, done>>
Msg == [type : {"a", "b"}, sndr : {1, 2}]
Init == R = {} /\ done = FALSE
Receive == R = {} /\ \E m \in Msg : R' = R \cup {m} /\ UNCHANGED done
Finish == Cardinality({m \in R : m.type = "a"}) > 0 /\ ~done /\ done' = TRUE /\ UNCHANGED R
Next == Receive \/ Finish
IdleHidden == (\E m \in R : m.sndr = 2) /\ UNCHANGED vars
IdleTagOnly == (\E m \in R : m.type = "a") /\ UNCHANGED vars
ActHidden == IdleHidden \/ Next
ActTagOnly == IdleTagOnly \/ Next
ActPlainUnchanged == Next \/ UNCHANGED vars
Done == done
====
"#;
    let (mut p2, c2) = load_spec("msg-count-fair-idle-obs-unit", obs_idle, cfg_src);
    let (i2, n2, vars2, d2) = (def_call(&mut p2, "Init"), def_call(&mut p2, "Next"), def_call(&mut p2, "vars"), def_call(&mut p2, "Done"));
    let step_hidden = Expr::new(ExprKind::AngleAction { action: def_call(&mut p2, "ActHidden"), sub: vars2.clone() }, i2.span);
    let fair_hidden = [TemporalFairness { strong: false, step: &step_hidden, enabled_pred: None }];
    let ts_hidden = TemporalSpec { state_atoms: std::slice::from_ref(&d2), action_atoms: &[], fairness: &fair_hidden };
    assert!(
        message_count_temporal_projection_with_spec(&p2, &c2, &i2, &n2, CheckSpec::default(), ts_hidden).is_none(),
        "dropped stuttering branch reading hidden `sndr` must mark `sndr` observed and refuse"
    );

    for pos_name in ["ActTagOnly", "ActPlainUnchanged"] {
        let step_pos = Expr::new(ExprKind::AngleAction { action: def_call(&mut p2, pos_name), sub: vars2.clone() }, i2.span);
        let fair_pos = [TemporalFairness { strong: false, step: &step_pos, enabled_pred: None }];
        let ts_pos = TemporalSpec { state_atoms: std::slice::from_ref(&d2), action_atoms: &[], fairness: &fair_pos };
        let proj = message_count_temporal_projection_with_spec(&p2, &c2, &i2, &n2, CheckSpec::default(), ts_pos)
            .unwrap_or_else(|| panic!("{pos_name} total tag-only/plain stuttering action must certify"));
        assert_eq!(proj.fields, vec!["R.sndr".to_string()]);
    }
}

#[test]
fn composed_message_count_symmetry_safety_temporal_int_scalarsets_and_refusals() {
    use crate::optimize::phase::spec::SymGroup;

    // 1. Composed safety + constrained + temporal with Model keys (`Proc` × `Values`),
    //    checking Lean verification, `WF_vars`, equivariant computed fairness subscript,
    //    and refusal on asymmetric computed fairness subscript `Cardinality(rcvd[p1])` when `p1` moves.
    let tla = r#"---- MODULE CompConsensus ----
EXTENDS Naturals, FiniteSets
CONSTANTS Proc, Values, p1
VARIABLES pc, val, bcast, rcvd
vars == <<pc, val, bcast, rcvd>>
Msg == [type : {"propose"}, v : Values, sndr : Proc]
Init ==
  /\ val \in [Proc -> Values]
  /\ pc = [p \in Proc |-> "propose"]
  /\ bcast = {}
  /\ rcvd = [p \in Proc |-> {}]
Propose(p) ==
  /\ pc[p] = "propose"
  /\ bcast' = bcast \cup {[type |-> "propose", v |-> val[p], sndr |-> p]}
  /\ pc' = [pc EXCEPT ![p] = "wait"]
  /\ UNCHANGED <<val, rcvd>>
Recv(p) ==
  /\ \E m \in bcast \ rcvd[p] : rcvd' = [rcvd EXCEPT ![p] = @ \cup {m}]
  /\ UNCHANGED <<pc, val, bcast>>
Decide(p) ==
  /\ pc[p] = "wait"
  /\ \E v \in Values : Cardinality({m \in rcvd[p] : m.type = "propose" /\ m.v = v}) >= 2
  /\ pc' = [pc EXCEPT ![p] = "done"]
  /\ UNCHANGED <<val, bcast, rcvd>>
Next == \E p \in Proc : Propose(p) \/ Recv(p) \/ Decide(p)
TypeOK ==
  /\ val \in [Proc -> Values]
  /\ pc \in [Proc -> {"propose", "wait", "done"}]
  /\ bcast \subseteq Msg
  /\ rcvd \in [Proc -> SUBSET Msg]
  /\ \A p \in Proc : rcvd[p] \subseteq bcast
StateLim == \A p \in Proc : Cardinality(rcvd[p]) <= 3
Done == \A p \in Proc : pc[p] = "done"
EquivCardSub == <<[p \in Proc |-> Cardinality(rcvd[p])]>>
AsymCardSub == <<Cardinality(rcvd[p1])>>
====
"#;
    let cfg_src = "CONSTANTS Proc = {p1, p2, p3}\n  Values = {v1, v2}\n  p1 = p1\nINIT Init\nNEXT Next\nINVARIANT TypeOK\n";
    let (mut p, cfg) = load_spec("msg-count-sym-cons", tla, cfg_src);
    let (init, next, inv, constr, vars, done, equiv_sub, asym_sub) = (
        def_call(&mut p, "Init"),
        def_call(&mut p, "Next"),
        def_call(&mut p, "TypeOK"),
        def_call(&mut p, "StateLim"),
        def_call(&mut p, "vars"),
        def_call(&mut p, "Done"),
        def_call(&mut p, "EquivCardSub"),
        def_call(&mut p, "AsymCardSub"),
    );
    let groups = vec![SymGroup::model(vec!["p1".into(), "p2".into(), "p3".into()]), SymGroup::model(vec!["v1".into(), "v2".into()])];
    let proj = message_count_projection_with_spec(&p, &cfg, &init, &next, CheckSpec::invariants_only(std::slice::from_ref(&inv)))
        .expect("standalone safety projection");

    // 1a. Composed constrained safety verifies in Lean.
    let cspec = CheckSpec {
        invariants: std::slice::from_ref(&inv),
        init_props: &[],
        constraints: std::slice::from_ref(&constr),
        action_constraints: &[],
        action_props: &[],
    };
    let ccert = sym::symmetry_projection_certificate_with_typed_groups_and_layout_with_oracle(
        &p, &cfg, &init, &next, cspec, &groups, &proj.view, None,
    )
    .expect("composed constrained safety certificate");
    assert_eq!(ccert.kind, ProofCertKind::MessageCountSymmetry);
    verify_lean_cert_ns(
        "msg-count-sym-constr-lean",
        &p,
        &cfg,
        &proj,
        (ccert.kind, &ccert.certificate),
        "GeneratedMessageCountSymmetry",
        &[
            "msg_count_certificate",
            "symmetry_certificate",
            "orbit_key_equivalent",
            "certificate",
            "optimization_correct",
            "specification_correct",
            "counterexample_lifts",
            "deadlock_preserved",
            "msg_count_constrained_certificate",
            "symmetry_constrained_certificate",
            "constrained_certificate",
            "constrained_optimization_correct",
            "constrained_init_counterexample_lifts",
            "constrained_step_counterexample_lifts",
            "admitted_deadlock_preserved",
        ],
    );

    // 1b. Composed temporal with `WF_vars(Next)` + equivariant computed subscript `WF_<<[p \in Proc |-> Cardinality(rcvd[p])]>>(Next)`.
    let wf_vars = Expr::new(ExprKind::AngleAction { action: next.clone(), sub: vars }, init.span);
    let wf_equiv = Expr::new(ExprKind::AngleAction { action: next.clone(), sub: equiv_sub }, init.span);
    let fair = [
        TemporalFairness { strong: false, step: &wf_vars, enabled_pred: None },
        TemporalFairness { strong: false, step: &wf_equiv, enabled_pred: None },
    ];
    let tspec = TemporalSpec { state_atoms: std::slice::from_ref(&done), action_atoms: &[], fairness: &fair };
    let tproj =
        message_count_temporal_projection_with_spec(&p, &cfg, &init, &next, CheckSpec::invariants_only(std::slice::from_ref(&inv)), tspec)
            .expect("standalone temporal projection");
    let tcert = sym::temporal_symmetry_projection_certificate_with_typed_groups_and_layout_with_oracle(
        &p,
        &cfg,
        &init,
        &next,
        CheckSpec::invariants_only(std::slice::from_ref(&inv)),
        tspec,
        &groups,
        &tproj.view,
        None,
    )
    .expect("composed temporal symmetry certificate");
    assert_eq!(tcert.kind, ProofCertKind::MessageCountTemporalSymmetry);
    verify_lean_cert_ns(
        "msg-count-sym-temp-lean",
        &p,
        &cfg,
        &tproj,
        (tcert.kind, &tcert.certificate),
        "GeneratedMessageCountTemporalSymmetry",
        &[
            "msg_count_certificate",
            "symmetry_certificate",
            "orbit_key_equivalent",
            "certificate",
            "trace_projects",
            "quotient_trace_lifts",
            "temporal_optimization_correct",
            "orbit_finite",
            "quotient_lasso_lifts",
        ],
    );

    // 1c. Asymmetric `WF_<<Cardinality(rcvd[p1])>>(Next)` refuses when `p1` moves,
    //     yet succeeds when only `{p2, p3}` move (fixing `p1`).
    let wf_asym = Expr::new(ExprKind::AngleAction { action: next.clone(), sub: asym_sub }, init.span);
    let fair_asym = [TemporalFairness { strong: false, step: &wf_asym, enabled_pred: None }];
    let tspec_asym = TemporalSpec { state_atoms: std::slice::from_ref(&done), action_atoms: &[], fairness: &fair_asym };
    assert!(
        sym::temporal_symmetry_projection_certificate_with_typed_groups_and_layout_with_oracle(
            &p,
            &cfg,
            &init,
            &next,
            CheckSpec::invariants_only(std::slice::from_ref(&inv)),
            tspec_asym,
            &groups,
            &tproj.view,
            None,
        )
        .is_none(),
        "asymmetric fairness subscript mentioning moved key p1 must refuse"
    );
    let fixed_p1_groups = vec![SymGroup::model(vec!["p2".into(), "p3".into()])];
    assert!(
        sym::temporal_symmetry_projection_certificate_with_typed_groups_and_layout_with_oracle(
            &p,
            &cfg,
            &init,
            &next,
            CheckSpec::invariants_only(std::slice::from_ref(&inv)),
            tspec_asym,
            &fixed_p1_groups,
            &tproj.view,
            None,
        )
        .is_some(),
        "asymmetric fairness subscript fixing p1 must certify under Permutations({{p2, p3}})"
    );

    // 1d. Mismatched `installed_view` must refuse.
    let bogus_view = Expr::new(ExprKind::Tuple(vec![Expr::new(ExprKind::Var(VarId(0)), init.span)]), init.span);
    assert!(
        sym::symmetry_projection_certificate_with_typed_groups_and_layout_with_oracle(
            &p,
            &cfg,
            &init,
            &next,
            CheckSpec::invariants_only(&[inv]),
            &groups,
            &bogus_view,
            None,
        )
        .is_none(),
        "mismatched installed_view must refuse"
    );

    // 2. Flat 3-tuple with 2 tags and `Int` scalarset (`0..N-1`) emits `sorts_valid`
    //    and preserves `IntKey` on both outer index and inner `Int` tag while keeping leaf counts `Plain`.
    let tuple_tla = r#"---- MODULE TupleZeroBased ----
EXTENDS Naturals, FiniteSets
CONSTANTS N
VARIABLES pc, bcast, rcvd
Proc == 0..(N - 1)
Msg == {"echo", "ready"} \X Proc \X Proc
Init == pc = [p \in Proc |-> "init"] /\ bcast = {} /\ rcvd = [p \in Proc |-> {}]
Next ==
  (\E p \in Proc : pc[p] = "init" /\ \E q \in Proc : bcast' = bcast \cup {<<"echo", q, p>>} /\ pc' = [pc EXCEPT ![p] = "sent"] /\ UNCHANGED rcvd)
  \/ (\E p \in Proc : \E m \in bcast \ rcvd[p] : rcvd' = [rcvd EXCEPT ![p] = @ \cup {m}] /\ UNCHANGED <<pc, bcast>>)
  \/ (\E p \in Proc : pc[p] = "sent" /\ \E q \in Proc : Cardinality({m \in rcvd[p] : m[1] = "echo" /\ m[2] = q}) >= 2 /\ pc' = [pc EXCEPT ![p] = "done"] /\ UNCHANGED <<bcast, rcvd>>)
  \/ UNCHANGED <<<<bcast, rcvd>>, pc>>
TypeOK == pc \in [Proc -> {"init", "sent", "done"}] /\ bcast \subseteq Msg /\ rcvd \in [Proc -> SUBSET Msg] /\ \A p \in Proc : rcvd[p] \subseteq bcast
====
"#;
    let tuple_cfg = "CONSTANTS N = 2\nINIT Init\nNEXT Next\nINVARIANT TypeOK\n";
    let (mut tp, tcfg) = load_spec("msg-count-sym-tuple0", tuple_tla, tuple_cfg);
    let (ti, tn, tinv) = (def_call(&mut tp, "Init"), def_call(&mut tp, "Next"), def_call(&mut tp, "TypeOK"));
    let t_proj = message_count_projection_with_spec(&tp, &tcfg, &ti, &tn, CheckSpec::invariants_only(std::slice::from_ref(&tinv)))
        .expect("TupleZeroBased standalone projection");
    let int_group = vec![SymGroup::int_def("Proc", vec![0, 1])];
    let t_sym = sym::symmetry_projection_certificate_with_typed_groups_and_layout_with_oracle(
        &tp,
        &tcfg,
        &ti,
        &tn,
        CheckSpec::invariants_only(&[tinv]),
        &int_group,
        &t_proj.view,
        None,
    )
    .expect("TupleZeroBased Int scalarset composed certificate");
    assert_eq!(t_sym.kind, ProofCertKind::MessageCountSymmetry);
    assert!(t_sym.var_layouts.is_some(), "Int scalarset must return concrete var_layouts");
    let expected_count_layout = ScalarsetLayout::Func {
        dom: Box::new(ScalarsetLayout::IntKey(0)),
        range: Box::new(ScalarsetLayout::Func {
            dom: Box::new(ScalarsetLayout::Plain),
            range: Box::new(ScalarsetLayout::Func { dom: Box::new(ScalarsetLayout::IntKey(0)), range: Box::new(ScalarsetLayout::Plain) }),
        }),
    };
    let Some(ScalarsetLayout::Tuple(slots)) = &t_sym.view_layout else {
        panic!("expected Tuple view_layout, got {:?}", t_sym.view_layout);
    };
    assert_eq!(slots[2], expected_count_layout, "view_layout must canonicalize IntKey index+tag and keep leaf counts Plain");
    verify_lean_cert_ns(
        "msg-count-sym-tuple0-lean",
        &tp,
        &tcfg,
        &t_proj,
        (t_sym.kind, &t_sym.certificate),
        "GeneratedMessageCountSymmetry",
        &["sorts_valid", "msg_count_certificate", "symmetry_certificate", "orbit_key_equivalent", "certificate", "optimization_correct"],
    );
}

#[test]
fn composed_filtered_receive_and_subset_spellings() {
    use crate::optimize::phase::spec::SymGroup;

    let cases: &[(&str, &str)] = &[
        ("guard-filter", r#"\E m \in bcast \ rcvd[p] : m.type = "echo" /\ rcvd' = [rcvd EXCEPT ![p] = @ \cup {m}]"#),
        ("diff-setfilter", r#"\E m \in {x \in bcast \ rcvd[p] : x.type = "echo"} : rcvd' = [rcvd EXCEPT ![p] = @ \cup {m}]"#),
        ("pool-setfilter-diff", r#"\E m \in {x \in bcast : x.type = "echo"} \ rcvd[p] : rcvd' = [rcvd EXCEPT ![p] = @ \cup {m}]"#),
        (
            "outer-msg-setfilter",
            r#"\E m \in {x \in Msg : x.type = "echo"} : m \in bcast \ rcvd[p] /\ rcvd' = [rcvd EXCEPT ![p] = @ \cup {m}]"#,
        ),
        ("subset-setfilter", r#"\E S \in SUBSET {x \in bcast \ rcvd[p] : x.type = "echo"} : rcvd' = [rcvd EXCEPT ![p] = @ \cup S]"#),
    ];
    let cfg_src = "CONSTANTS Proc = {p1, p2}\nINIT Init\nNEXT Next\nINVARIANT TypeOK\n";
    let groups = vec![SymGroup::model(vec!["p1".into(), "p2".into()])];

    let mut baseline_single_cert: Option<String> = None;
    for &(label, recv_line) in cases {
        let tla = format!(
            r#"---- MODULE FilteredRecvSym ----
EXTENDS Naturals, FiniteSets
CONSTANTS Proc
VARIABLES pc, bcast, rcvd
Msg == [type : {{"echo", "ready"}}, sndr : Proc]
Init == pc = [p \in Proc |-> "init"] /\ bcast = {{}} /\ rcvd = [p \in Proc |-> {{}}]
Send(p) == pc[p] = "init" /\ bcast' = bcast \cup {{[type |-> "echo", sndr |-> p]}} /\ pc' = [pc EXCEPT ![p] = "sent"] /\ UNCHANGED rcvd
Recv(p) == ({recv_line}) /\ UNCHANGED <<pc, bcast>>
Decide(p) ==
  /\ pc[p] = "sent"
  /\ Cardinality({{m \in rcvd[p] : m.type = "echo"}}) >= 2
  /\ bcast' = bcast \cup {{[type |-> "ready", sndr |-> p]}}
  /\ pc' = [pc EXCEPT ![p] = "done"]
  /\ UNCHANGED rcvd
Next == (\E p \in Proc : Send(p) \/ Recv(p) \/ Decide(p)) \/ UNCHANGED <<<<bcast, rcvd>>, pc>>
TypeOK == pc \in [Proc -> {{"init", "sent", "done"}}] /\ bcast \subseteq Msg /\ rcvd \in [Proc -> SUBSET Msg] /\ \A p \in Proc : rcvd[p] \subseteq bcast
====
"#
        );
        let (mut prog, cfg) = load_spec(&format!("msg-count-sym-filt-{label}"), &tla, cfg_src);
        let (init, next, inv) = (def_call(&mut prog, "Init"), def_call(&mut prog, "Next"), def_call(&mut prog, "TypeOK"));
        let cspec = CheckSpec::invariants_only(std::slice::from_ref(&inv));
        let proj = message_count_projection_with_spec(&prog, &cfg, &init, &next, cspec)
            .unwrap_or_else(|| panic!("{label}: standalone message-count projection must succeed"));
        let cert = sym::symmetry_projection_certificate_with_typed_groups_and_layout_with_oracle(
            &prog, &cfg, &init, &next, cspec, &groups, &proj.view, None,
        )
        .unwrap_or_else(|| panic!("{label}: composed message-count symmetry certificate must succeed"));
        assert_eq!(cert.kind, ProofCertKind::MessageCountSymmetry, "{label}");
        if label != "subset-setfilter" {
            if let Some(ref exp) = baseline_single_cert {
                assert_eq!(&cert.certificate, exp, "{label}: single-insert filtered spellings must lower to identical Lean cert");
            } else {
                baseline_single_cert = Some(cert.certificate.clone());
            }
        }
        if matches!(label, "diff-setfilter" | "subset-setfilter") {
            verify_lean_cert_ns(
                &format!("msg-count-sym-filt-lean-{label}"),
                &prog,
                &cfg,
                &proj,
                (cert.kind, &cert.certificate),
                "GeneratedMessageCountSymmetry",
                &["msg_count_certificate", "symmetry_certificate", "orbit_key_equivalent", "certificate", "optimization_correct"],
            );
        }
    }
}
