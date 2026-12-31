//! Unit tests for guard-based stubborn-set and BFS sleep-set POR synthesis,
//! `SetUnion` + `SetHasTag` NES precision, symmetry orbit equivariance across
//! `Model`/`Str`/`Int`, constrained specs, syntactic perturbations, and refusals.

use super::*;
use crate::hir::{ExprKind, LocalId, OpRef, RootSymbol};
use crate::optimize::SymGroup;
use tlx_front::cfg::{parse_cfg, CfgValue};

fn build_ground_actions(program: &mut Program, defs: &[(&str, Vec<(LocalId, CfgValue)>)]) -> Vec<ConfluenceActionInput> {
    defs.iter()
        .map(|(op, bindings)| {
            let Some(RootSymbol::Def(id)) = program.lookup_root(op) else {
                panic!("missing operator {op}");
            };
            let def = &program.defs[id.idx()];
            let expr = if bindings.is_empty() {
                Expr::new(ExprKind::Apply { op: OpRef::Def(id), args: vec![] }, def.span)
            } else {
                let args: Vec<Expr> = bindings.iter().map(|(lid, _)| Expr::new(ExprKind::Local(*lid), def.span)).collect();
                Expr::new(ExprKind::Apply { op: OpRef::Def(id), args }, def.span)
            };
            ConfluenceActionInput { name: (*op).to_owned(), expr, bindings: bindings.clone() }
        })
        .collect()
}

fn synth_por(
    name: &str,
    spec: &str,
    cfg_src: &str,
    make_actions: impl FnOnce(&mut Program) -> Vec<ConfluenceActionInput>,
    sym: &SymContext,
) -> Option<PorPlan> {
    let dir = tlx_testkit::TempDir::new(name);
    let path = dir.write(&format!("{name}.tla"), spec);
    let mut program = Program::load(&path, &[]).expect("load spec");
    program.resolve_all_root();
    let cfg = parse_cfg(cfg_src).expect("parse cfg");
    let mut resolve = |op: &str| {
        let Some(RootSymbol::Def(id)) = program.lookup_root(op) else {
            panic!("missing operator {op}");
        };
        Expr::new(ExprKind::Apply { op: OpRef::Def(id), args: vec![] }, program.defs[id.idx()].span)
    };
    let init = resolve("Init");
    let next = resolve("Next");
    let invs: Vec<Expr> = cfg.invariants.iter().map(|i| resolve(i)).collect();
    let constraints: Vec<Expr> = cfg.constraints.iter().map(|c| resolve(c)).collect();
    let action_constraints: Vec<Expr> = cfg.action_constraints.iter().map(|c| resolve(c)).collect();
    let check = CheckSpec {
        invariants: &invs,
        init_props: &[],
        constraints: &constraints,
        action_constraints: &action_constraints,
        action_props: &[],
    };
    let actions = make_actions(&mut program);
    synthesize_por_plan(&program, &cfg, &init, &next, &actions, check, sym, None)
}

#[test]
fn synthesizes_2d_disk_diamond_and_invisible_stubborn_sets() {
    let spec = r#"---- MODULE DiskDiamond ----
EXTENDS Naturals
CONSTANTS Proc, Disk
VARIABLES pc, disk, output

Init ==
  /\ pc = [p \in Proc |-> "idle"]
  /\ disk = [d \in Disk |-> [p \in Proc |-> 0]]
  /\ output = [p \in Proc |-> 0]

WriteDisk(p, d) ==
  /\ pc[p] = "idle"
  /\ disk' = [disk EXCEPT ![d][p] = 1]
  /\ pc' = [pc EXCEPT ![p] = "wrote"]
  /\ UNCHANGED output

Decide(p) ==
  /\ pc[p] = "wrote"
  /\ pc' = [pc EXCEPT ![p] = "done"]
  /\ output' = [output EXCEPT ![p] = 1]
  /\ UNCHANGED disk

Next == \E p \in Proc : (\E d \in Disk : WriteDisk(p, d)) \/ Decide(p)
Agreement == \A p, q \in Proc : (output[p] /= 0 /\ output[q] /= 0) => output[p] = output[q]
====
"#;
    let cfg = "CONSTANTS Proc = {p1, p2}\n  Disk = {d1, d2}\nINIT Init\nNEXT Next\nINVARIANT Agreement\nCHECK_DEADLOCK FALSE\n";
    let p_lid = LocalId(900);
    let d_lid = LocalId(901);
    let plan = synth_por(
        "DiskDiamond",
        spec,
        cfg,
        |prog| {
            build_ground_actions(
                prog,
                &[
                    ("WriteDisk", vec![(p_lid, CfgValue::ModelValue("p1".into())), (d_lid, CfgValue::ModelValue("d1".into()))]),
                    ("WriteDisk", vec![(p_lid, CfgValue::ModelValue("p1".into())), (d_lid, CfgValue::ModelValue("d2".into()))]),
                    ("Decide", vec![(p_lid, CfgValue::ModelValue("p1".into()))]),
                    ("WriteDisk", vec![(p_lid, CfgValue::ModelValue("p2".into())), (d_lid, CfgValue::ModelValue("d1".into()))]),
                    ("WriteDisk", vec![(p_lid, CfgValue::ModelValue("p2".into())), (d_lid, CfgValue::ModelValue("d2".into()))]),
                    ("Decide", vec![(p_lid, CfgValue::ModelValue("p2".into()))]),
                ],
            )
        },
        &SymContext::default(),
    )
    .expect("2D disk diamond must synthesize POR");

    assert_eq!(plan.cert_kind, ProofCertKind::StubbornPor);
    assert!(plan.has_stubborn, "WriteDisk actions are invisible to Agreement");
    // WriteDisk(p1, d1) (idx 0) and WriteDisk(p2, d1) (idx 3) touch disjoint disk[d][p] and pc[p] slots.
    assert_ne!(plan.independent_masks[0] & (1 << 3), 0);
    assert_ne!(plan.independent_masks[0] & (1 << 4), 0);
    // WriteDisk(p1, d1) (0) and WriteDisk(p1, d2) (1) both write pc[p1], so NOT independent.
    assert_eq!(plan.independent_masks[0] & (1 << 1), 0);
    // WriteDisk actions (0, 1, 3, 4) are invisible to Agreement; Decide (2, 5) write output -> visible.
    assert_eq!(plan.invisible_mask, (1 << 0) | (1 << 1) | (1 << 3) | (1 << 4));
    assert!(plan.certificate.contains("namespace TlxOptimization.GeneratedStubbornPor"));
    assert!(plan.certificate.contains("theorem sleep_sets_preserve_reachable_and_deadlock"));
    assert!(plan.certificate.contains("theorem stubborn_gsea_preserves_safety_and_deadlock"));
    assert!(!plan.certificate.contains("sorry"));
}

#[test]
fn set_union_commutativity_and_tagged_nes_precision() {
    let spec = r#"---- MODULE MsgDiamond ----
EXTENDS Naturals
CONSTANTS Proc
VARIABLES pc, msgs, decided

Init ==
  /\ pc = [p \in Proc |-> "a"]
  /\ msgs = {}
  /\ decided = FALSE

Send1a(p) ==
  /\ pc[p] = "a"
  /\ pc' = [pc EXCEPT ![p] = "b"]
  /\ msgs' = msgs \cup {[type |-> "1a", src |-> p]}
  /\ UNCHANGED decided

Recv2a(p) ==
  /\ pc[p] = "b"
  /\ \E m \in msgs : m.type = "2a"
  /\ pc' = [pc EXCEPT ![p] = "c"]
  /\ decided' = TRUE
  /\ UNCHANGED msgs

Send2a(p) ==
  /\ pc[p] = "b"
  /\ pc' = [pc EXCEPT ![p] = "d"]
  /\ msgs' = msgs \cup {[type |-> "2a", src |-> p]}
  /\ UNCHANGED decided

Next == \E p \in Proc : Send1a(p) \/ Recv2a(p) \/ Send2a(p)
Safe == decided \in BOOLEAN
====
"#;
    let cfg = "CONSTANTS Proc = {p1, p2}\nINIT Init\nNEXT Next\nINVARIANT Safe\nCHECK_DEADLOCK FALSE\n";
    let p_lid = LocalId(900);
    let plan = synth_por(
        "MsgDiamond",
        spec,
        cfg,
        |prog| {
            build_ground_actions(
                prog,
                &[
                    ("Send1a", vec![(p_lid, CfgValue::ModelValue("p1".into()))]),
                    ("Recv2a", vec![(p_lid, CfgValue::ModelValue("p1".into()))]),
                    ("Send2a", vec![(p_lid, CfgValue::ModelValue("p1".into()))]),
                    ("Send1a", vec![(p_lid, CfgValue::ModelValue("p2".into()))]),
                    ("Recv2a", vec![(p_lid, CfgValue::ModelValue("p2".into()))]),
                    ("Send2a", vec![(p_lid, CfgValue::ModelValue("p2".into()))]),
                ],
            )
        },
        &SymContext::default(),
    )
    .expect("SetUnion senders must commute");

    // Send1a(p1) (0) and Send1a(p2) (3) both append to `msgs` via `SetUnion` without reading `msgs`.
    assert_ne!(plan.independent_masks[0] & (1 << 3), 0, "pure SetUnion appends must be independent");
    // Send1a(p1) (0) and Send2a(p2) (5) also both pure SetUnion append to `msgs`.
    assert_ne!(plan.independent_masks[0] & (1 << 5), 0);
    // Recv2a(p1) (1) reads `msgs` with tag "2a": Send1a(p2) (3) ONLY adds tag "1a", so must NOT be in NES of tag "2a"!
    let tag_guard_idx = plan.action_guards[1]
        .iter()
        .position(|g| matches!(&g.pred, PorGuardPred::SetHasRecordTag(CfgValue::Str(s)) if s == "2a"))
        .expect("Recv2a must extract SetHasRecordTag(\"2a\")");
    let nes = plan.nes_masks[1][tag_guard_idx];
    assert_eq!(nes & (1 << 3), 0, "Send1a(p2) adding type \"1a\" must not be in NES of \"2a\" guard");
    assert_ne!(nes & (1 << 5), 0, "Send2a(p2) adding type \"2a\" must be in NES of \"2a\" guard");
}

#[test]
fn orbit_equivariant_across_model_str_and_int_symmetry_groups() {
    let spec = r#"---- MODULE SymPor ----
EXTENDS Naturals
CONSTANTS Proc
VARIABLES pc, done

Init ==
  /\ pc = [p \in Proc |-> 0]
  /\ done = FALSE

Step(p) ==
  /\ pc[p] = 0
  /\ pc' = [pc EXCEPT ![p] = 1]
  /\ UNCHANGED done

Finish(p) ==
  /\ pc[p] = 1
  /\ pc' = [pc EXCEPT ![p] = 2]
  /\ done' = TRUE

Next == \E p \in Proc : Step(p) \/ Finish(p)
Safe == done \in BOOLEAN
====
"#;
    let p_lid = LocalId(900);
    let cases = [
        (
            "model",
            "CONSTANTS Proc = {p1, p2, p3}\nINIT Init\nNEXT Next\nINVARIANT Safe\nCHECK_DEADLOCK FALSE\n",
            vec![CfgValue::ModelValue("p1".into()), CfgValue::ModelValue("p2".into()), CfgValue::ModelValue("p3".into())],
            SymGroup::model(vec!["p1".into(), "p2".into(), "p3".into()]),
        ),
        (
            "str",
            "CONSTANTS Proc = {\"a\", \"b\", \"c\"}\nINIT Init\nNEXT Next\nINVARIANT Safe\nCHECK_DEADLOCK FALSE\n",
            vec![CfgValue::Str("a".into()), CfgValue::Str("b".into()), CfgValue::Str("c".into())],
            SymGroup::str(vec!["a".into(), "b".into(), "c".into()]),
        ),
        (
            "int",
            "CONSTANTS Proc = {1, 2, 3}\nINIT Init\nNEXT Next\nINVARIANT Safe\nCHECK_DEADLOCK FALSE\n",
            vec![CfgValue::Int(1), CfgValue::Int(2), CfgValue::Int(3)],
            SymGroup::int(vec![1, 2, 3]),
        ),
    ];

    for (tag, cfg, vals, group) in cases {
        let sym = SymContext { groups: vec![group], ..SymContext::default() };
        let plan = synth_por(
            "SymPor",
            spec,
            cfg,
            |prog| {
                let mut defs = Vec::new();
                for v in &vals {
                    defs.push(("Step", vec![(p_lid, v.clone())]));
                    defs.push(("Finish", vec![(p_lid, v.clone())]));
                }
                build_ground_actions(prog, &defs)
            },
            &sym,
        )
        .unwrap_or_else(|| panic!("{tag} symmetry POR must synthesize"));
        assert!(plan.has_stubborn, "{tag}: Step actions invisible to Safe");
        assert!(!plan.actions_symmetry_invariant, "{tag}: Proc generators permute actions");
        assert!(plan.certificate.contains("def actPerm"), "{tag}");
        assert!(plan.certificate.contains("indepEquiv := by decide"), "{tag}");
    }
}

#[test]
fn generated_stubborn_por_certificates_typecheck_in_lean_when_available() {
    let lean_bin = std::env::var_os("LEAN").unwrap_or_else(|| "lean".into());
    if std::process::Command::new(&lean_bin).arg("--version").output().is_err() {
        return;
    }
    let spec = r#"---- MODULE LeanPorCheck ----
EXTENDS Naturals
CONSTANTS Proc
VARIABLES pc, msgs, done

Init ==
  /\ pc = [p \in Proc |-> "a"]
  /\ msgs = {}
  /\ done = FALSE

Send1a(p) ==
  /\ pc[p] = "a"
  /\ pc' = [pc EXCEPT ![p] = "b"]
  /\ msgs' = msgs \cup {[type |-> "1a", src |-> p]}
  /\ UNCHANGED done

Finish(p) ==
  /\ pc[p] = "b"
  /\ \E m \in msgs : m.type = "1a"
  /\ pc' = [pc EXCEPT ![p] = "c"]
  /\ done' = TRUE
  /\ UNCHANGED msgs

Next == \E p \in Proc : Send1a(p) \/ Finish(p)
Safe == done \in BOOLEAN
Cons == done \in BOOLEAN
====
"#;
    let p_lid = LocalId(900);
    let make = |prog: &mut Program| {
        build_ground_actions(
            prog,
            &[
                ("Send1a", vec![(p_lid, CfgValue::ModelValue("p1".into()))]),
                ("Finish", vec![(p_lid, CfgValue::ModelValue("p1".into()))]),
                ("Send1a", vec![(p_lid, CfgValue::ModelValue("p2".into()))]),
                ("Finish", vec![(p_lid, CfgValue::ModelValue("p2".into()))]),
            ],
        )
    };
    let sym = SymContext { groups: vec![SymGroup::model(vec!["p1".into(), "p2".into()])], ..SymContext::default() };
    let cases = [
        ("unconstrained", "CONSTANTS Proc = {p1, p2}\nINIT Init\nNEXT Next\nINVARIANT Safe\n", SymContext::default()),
        ("symmetry", "CONSTANTS Proc = {p1, p2}\nINIT Init\nNEXT Next\nINVARIANT Safe\n", sym),
        ("constrained", "CONSTANTS Proc = {p1, p2}\nINIT Init\nNEXT Next\nINVARIANT Safe\nCONSTRAINT Cons\n", SymContext::default()),
    ];
    for (label, cfg, s) in cases {
        let plan = synth_por("LeanPorCheck", spec, cfg, make, &s).unwrap_or_else(|| panic!("{label}: expected POR plan"));
        assert!(plan.certificate.contains("theorem combined_stubborn_sleep_gsea_preserves_safety_and_deadlock"), "{label}");
        if label == "constrained" {
            assert!(plan.certificate.contains("theorem constrained_combined_stubborn_sleep_gsea_preserves_safety_and_deadlock"), "{label}");
        }
        let mut full = String::from(include_str!("../../Rules.lean"));
        full.push('\n');
        full.push_str(&plan.certificate);
        let dir = tlx_testkit::TempDir::new(&format!("lean-por-{label}"));
        let f = dir.write("cert.lean", &full);
        let out = std::process::Command::new(&lean_bin).args(["-t0", "-DwarningAsError=true"]).arg(&f).output().expect("run lean");
        assert!(
            out.status.success(),
            "{label} Lean certificate failed:\nstdout:\n{}\nstderr:\n{}\ncert:\n{}",
            String::from_utf8_lossy(&out.stdout),
            String::from_utf8_lossy(&out.stderr),
            plan.certificate
        );
    }
}

#[test]
fn set_union_frame_conflict_retains_read_and_refuses_independence() {
    for (tag, frame_clause) in [("rev_eq", "msgs = msgs'"), ("fwd_eq", "msgs' = msgs"), ("unchanged", "UNCHANGED msgs")] {
        let spec = format!(
            r#"---- MODULE Frame_{tag} ----
EXTENDS Naturals
VARIABLES msgs, bad
Init == msgs = {{}} /\ bad = FALSE
Receive == msgs' = msgs \cup {{1}} /\ {frame_clause} /\ bad' = TRUE
Send == msgs' = msgs \cup {{1}} /\ UNCHANGED bad
Reset == msgs /= {{}} /\ msgs' = {{}} /\ UNCHANGED bad
Next == Receive \/ Send \/ Reset
Safe == ~bad /\ msgs \subseteq {{1}}
====
"#
        );
        let cfg = "INIT Init\nNEXT Next\nINVARIANT Safe\nCHECK_DEADLOCK FALSE\n";
        let plan = synth_por(
            &format!("Frame_{tag}"),
            &spec,
            cfg,
            |prog| build_ground_actions(prog, &[("Receive", vec![]), ("Send", vec![]), ("Reset", vec![])]),
            &SymContext::default(),
        );
        assert!(plan.is_none(), "{tag}: Receive ({frame_clause}) and Send must not be independent");
    }
}

#[test]
fn boundary_64_action_certificate_typechecks_in_lean_when_available() {
    let lean_bin = std::env::var_os("LEAN").unwrap_or_else(|| "lean".into());
    if std::process::Command::new(&lean_bin).arg("--version").output().is_err() {
        return;
    }
    let spec = r#"---- MODULE Disk64Boundary ----
EXTENDS Naturals
CONSTANTS Proc, Disk
VARIABLES pc, disk, output
Init ==
  /\ pc = [p \in Proc |-> "idle"]
  /\ disk = [d \in Disk |-> [p \in Proc |-> 0]]
  /\ output = [p \in Proc |-> 0]
WriteDisk(p, d) ==
  /\ pc[p] = "idle"
  /\ disk' = [disk EXCEPT ![d][p] = 1]
  /\ pc' = [pc EXCEPT ![p] = "wrote"]
  /\ UNCHANGED output
ReadDisk(p, d) ==
  /\ pc[p] = "wrote"
  /\ disk[d][p] = 1
  /\ pc' = [pc EXCEPT ![p] = "ready"]
  /\ UNCHANGED <<disk, output>>
Decide1(p) ==
  /\ pc[p] = "ready"
  /\ pc' = [pc EXCEPT ![p] = "done"]
  /\ output' = [output EXCEPT ![p] = 1]
  /\ UNCHANGED disk
Decide2(p) ==
  /\ pc[p] = "done"
  /\ pc' = [pc EXCEPT ![p] = "final"]
  /\ output' = [output EXCEPT ![p] = 2]
  /\ UNCHANGED disk
Next == \E p \in Proc : (\E d \in Disk : WriteDisk(p, d) \/ ReadDisk(p, d)) \/ Decide1(p) \/ Decide2(p)
Safe == \A p \in Proc : output[p] \in 0..2
====
"#;
    let cfg = "CONSTANTS\n  Proc = {p1, p2, p3, p4, p5, p6, p7, p8}\n  Disk = {d1, d2, d3}\nINIT Init\nNEXT Next\nINVARIANT Safe\nCHECK_DEADLOCK FALSE\n";
    let p_lid = LocalId(900);
    let d_lid = LocalId(901);
    let plan = synth_por(
        "Disk64Boundary",
        spec,
        cfg,
        |prog| {
            let mut defs = Vec::with_capacity(64);
            for pi in 1..=8 {
                let pv = CfgValue::ModelValue(format!("p{pi}"));
                for di in 1..=3 {
                    let dv = CfgValue::ModelValue(format!("d{di}"));
                    defs.push(("WriteDisk", vec![(p_lid, pv.clone()), (d_lid, dv.clone())]));
                    defs.push(("ReadDisk", vec![(p_lid, pv.clone()), (d_lid, dv)]));
                }
                defs.push(("Decide1", vec![(p_lid, pv.clone())]));
                defs.push(("Decide2", vec![(p_lid, pv)]));
            }
            build_ground_actions(prog, &defs)
        },
        &SymContext::default(),
    )
    .expect("64-action boundary POR plan must synthesize");
    assert_eq!(plan.action_count, 64);
    let mut full = String::from(include_str!("../../Rules.lean"));
    full.push('\n');
    full.push_str(&plan.certificate);
    let dir = tlx_testkit::TempDir::new("lean-por-64");
    let f = dir.write("cert64.lean", &full);
    let out = std::process::Command::new(&lean_bin).args(["-t0", "-DwarningAsError=true"]).arg(&f).output().expect("run lean");
    assert!(
        out.status.success(),
        "64-action Lean certificate failed:\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr),
    );
}

#[test]
fn uniform_guard_free_certificate_typechecks_in_lean_when_available() {
    let spec = r#"---- MODULE ToggleUniform ----
EXTENDS Naturals
VARIABLES x, y
Init == x = FALSE /\ y = FALSE
A == x' = ~x /\ UNCHANGED y
B == y' = ~y /\ UNCHANGED x
Next == A \/ B
TypeOK == x \in BOOLEAN /\ y \in BOOLEAN
====
"#;
    let cfg = "INIT Init\nNEXT Next\nINVARIANT TypeOK\nCHECK_DEADLOCK FALSE\n";
    let plan =
        synth_por("ToggleUniform", spec, cfg, |prog| build_ground_actions(prog, &[("A", vec![]), ("B", vec![])]), &SymContext::default())
            .expect("guard-free independent toggles must synthesize POR");
    assert!(plan.certificate.contains("def actGuards (_a : Fin ActCount) : List (PorGuard PCount PhaseCount NCount SCount) :=\n  []"));
    assert!(plan.certificate.contains("def nesMask (_a : Fin ActCount) (_gi : Nat) : Nat :=\n  0"));
    assert!(plan.certificate.contains("(model sem).nes_sound (a := a) (b := b) (gi := gi) hgi hstep hfalse htrue"));
    let lean_bin = std::env::var_os("LEAN").unwrap_or_else(|| "lean".into());
    if std::process::Command::new(&lean_bin).arg("--version").output().is_err() {
        return;
    }
    let mut full = String::from(include_str!("../../Rules.lean"));
    full.push('\n');
    full.push_str(&plan.certificate);
    let dir = tlx_testkit::TempDir::new("lean-por-uniform");
    let f = dir.write("cert_toggle.lean", &full);
    let out = std::process::Command::new(&lean_bin).args(["-t0", "-DwarningAsError=true"]).arg(&f).output().expect("run lean");
    assert!(
        out.status.success(),
        "uniform guard-free Lean certificate failed:\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr),
    );
    let stdout = String::from_utf8_lossy(&out.stdout);
    assert!(!stdout.contains("sorryAx"), "uniform certificate must not depend on sorryAx:\n{stdout}");
}

#[test]
fn refuses_conflicting_writers_and_non_stuttering_action_constraint() {
    let conflict_spec = r#"---- MODULE Conflict ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
A == x < 3 /\ x' = x + 1
B == x > 0 /\ x' = x - 1
Next == A \/ B
Inv == x \in 0..3
====
"#;
    let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";
    let none = synth_por(
        "Conflict",
        conflict_spec,
        cfg,
        |prog| build_ground_actions(prog, &[("A", vec![]), ("B", vec![])]),
        &SymContext::default(),
    );
    assert!(none.is_none(), "conflicting shared writers must refuse POR");

    // Non-stuttering ACTION_CONSTRAINT (`x' /= x`) must refuse POR.
    let ac_spec = r#"---- MODULE NonStutterAC ----
EXTENDS Naturals
VARIABLES x, y
Init == x = 0 /\ y = 0
A == x < 1 /\ x' = x + 1 /\ UNCHANGED y
B == y < 1 /\ y' = y + 1 /\ UNCHANGED x
Next == A \/ B
AC == x' /= x
Inv == x \in 0..1
====
"#;
    let ac_cfg = "INIT Init\nNEXT Next\nACTION_CONSTRAINT AC\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";
    let none_ac = synth_por(
        "NonStutterAC",
        ac_spec,
        ac_cfg,
        |prog| build_ground_actions(prog, &[("A", vec![]), ("B", vec![])]),
        &SymContext::default(),
    );
    assert!(none_ac.is_none(), "non-stuttering ACTION_CONSTRAINT must refuse POR");
}
