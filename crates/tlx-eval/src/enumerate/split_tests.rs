use std::sync::Arc;

use super::*;
use crate::interp::Interp;
use tlx_sema::hir::{Expr, ExprKind, OpRef, Span};
use tlx_value::Value;

fn build_interp(name: &str, body: &str, tlc: bool) -> Arc<Interp> {
    let dir = tlx_testkit::TempDir::new(&format!("split-{name}"));
    let path = dir.write(&format!("{name}.tla"), &tlx_testkit::module(name, body));
    let prog = tlx_sema::Program::load(&path, &[]).unwrap();
    let ip = Interp::new(prog, Default::default()).unwrap();
    ip.set_compatibility(tlc);
    ip
}

fn call_expr(ip: &Interp, name: &str) -> Expr {
    let d = ip.root_def(name).unwrap_or_else(|| panic!("missing def {name}"));
    Expr::new(ExprKind::Apply { op: OpRef::Def(d), args: Vec::new() }, Span::default())
}

fn all_successors(ip: &Arc<Interp>, s0: &[Value], actions: &[Action]) -> Vec<Vec<Value>> {
    let mut out = Vec::new();
    for a in actions {
        let mut emit = |s1: &[Option<Value>]| -> EResult<bool> {
            out.push(s1.iter().map(|v| v.clone().unwrap()).collect());
            Ok(true)
        };
        ip.successors(s0, 1, a, &mut emit).unwrap();
    }
    out
}

#[test]
fn guarded_leading_disjunction_splits_in_default_mode_and_stays_unsplit_in_tlc() {
    let body = "\
EXTENDS Integers
VARIABLES x, y, z
A(p) == x = 0 /\\ x' = p
B(p) == x = 0 /\\ x' = p + 10
Next == \\E p \\in 1..3 : A(p) \\/ B(p)
Post1 == y' = x' + 1
Post2 == z' = y' + 1
HNext == Next /\\ Post1 /\\ Post2
Chained == ((A(1) \\/ B(1)) /\\ Post1) /\\ Post2
";
    let ip_def = build_interp("GuardedSplit", body, false);
    let ip_tlc = build_interp("GuardedSplitTlc", body, true);

    let def_actions = ip_def.split_actions(&call_expr(&ip_def, "HNext"), None);
    let tlc_actions = ip_tlc.split_actions(&call_expr(&ip_tlc, "HNext"), None);
    assert_eq!(def_actions.len(), 6, "default mode must split HNext into 6 actions");
    assert_eq!(tlc_actions.len(), 1, "-tlc mode must keep HNext as 1 action");

    // Identical branch bodies wrapped with the same tail share their Arc<ExprKind>
    // so templates.rs groups parameterized families cleanly.
    assert!(Arc::ptr_eq(&def_actions[0].expr.kind, &def_actions[2].expr.kind));
    assert!(Arc::ptr_eq(&def_actions[0].expr.kind, &def_actions[4].expr.kind));
    assert!(Arc::ptr_eq(&def_actions[1].expr.kind, &def_actions[3].expr.kind));
    assert!(Arc::ptr_eq(&def_actions[1].expr.kind, &def_actions[5].expr.kind));

    // Exact successor parity between split default mode and unsplit -tlc mode.
    let s0 = [Value::Int(0), Value::Int(0), Value::Int(0)];
    assert_eq!(all_successors(&ip_def, &s0, &def_actions), all_successors(&ip_tlc, &s0, &tlc_actions));

    // Chained leading Ands also split cleanly in default mode and stay 1 in -tlc.
    let chained_def = ip_def.split_actions(&call_expr(&ip_def, "Chained"), None);
    let chained_tlc = ip_tlc.split_actions(&call_expr(&ip_tlc, "Chained"), None);
    assert_eq!(chained_def.len(), 2);
    assert_eq!(chained_tlc.len(), 1);
    assert_eq!(all_successors(&ip_def, &s0, &chained_def), all_successors(&ip_tlc, &s0, &chained_tlc));
}

#[test]
fn non_leading_disjunction_is_never_split_preserving_side_effect_count() {
    let body = "\
EXTENDS Integers, TLC
VARIABLE x
Seed == TLCSet(1, 0)
PreGuard == PrintT(\"pre-guard\") /\\ TLCSet(1, TLCGet(1) + 1)
Next == PreGuard /\\ (x' = 1 \\/ x' = 2)
";
    let ip = build_interp("NonLeadingGuard", body, false);
    assert_eq!(ip.eval(&call_expr(&ip, "Seed"), &Env::default(), &Ctx::NONE).unwrap(), Value::TRUE);
    let actions = ip.split_actions(&call_expr(&ip, "Next"), None);
    assert_eq!(actions.len(), 1, "disjunction in non-leading conjunct must NOT be split");

    let s0 = [Value::Int(0)];
    let (succs, lines) = Interp::hold_output(|| all_successors(&ip, &s0, &actions));
    assert_eq!(succs, vec![vec![Value::Int(1)], vec![Value::Int(2)]]);
    assert_eq!(lines, vec!["\"pre-guard\""], "PreGuard must execute exactly once, not once per disjunct");
    assert_eq!(ip.get_register(1), Some(Value::Int(1)));
}

#[test]
fn guarded_split_merges_outer_bindings_and_blocks_capture_instance_and_cap_overflow() {
    let dir = tlx_testkit::TempDir::new("split-guards");
    let sub_body = "\
EXTENDS Integers
VARIABLE x
Step == x' = 1 \\/ x' = 2
";
    dir.write("Sub.tla", &tlx_testkit::module("Sub", sub_body));
    let main_body = "\
EXTENDS Integers, TLC
VARIABLES x, y
I == INSTANCE Sub
A(p) == x' = p
B(p) == x' = p + 10
OuterBind == \\E p \\in 1..2 : (A(p) \\/ B(p)) /\\ y' = p
OuterLetBind == \\E p \\in 1..2 : LET Tail == y' = p IN (A(p) \\/ B(p)) /\\ Tail
RECURSIVE ShadowOp(_)
ShadowOp(p) == ((\\E q \\in (IF p > 1 THEN {1} ELSE {}) : ShadowOp(q)) \\/ (p = 1 /\\ (x' = 1 \\/ x' = 2))) /\\ (p = 1 \\/ y' = p)
ShadowNext == ShadowOp(2)
InstGuard == (I!Step \\/ (x' = 3)) /\\ y' = 0
AtCap == (\\E p \\in 1..64 : x' = p) /\\ y' = 1
OverCapImpure == (\\E p \\in (IF PrintT(\"over-cap\") /\\ TLCSet(7, 99) THEN 1..65 ELSE {}) : x' = p) /\\ y' = 1
";
    let path = dir.write("Main.tla", &tlx_testkit::module("Main", main_body));
    let load = |tlc: bool| -> Arc<Interp> {
        let prog = tlx_sema::Program::load(&path, &[]).unwrap();
        let ip = Interp::new(prog, Default::default()).unwrap();
        ip.set_compatibility(tlc);
        ip
    };

    let ip_def = load(false);
    let ip_tlc = load(true);
    let s0 = [Value::Int(0), Value::Int(0)];

    // 1. Outer \E binding referenced directly and via enclosing LET in tail merges cleanly.
    for name in ["OuterBind", "OuterLetBind"] {
        let acts_def = ip_def.split_actions(&call_expr(&ip_def, name), None);
        let acts_tlc = ip_tlc.split_actions(&call_expr(&ip_tlc, name), None);
        assert_eq!(acts_def.len(), 4, "{name} should split into 4 actions");
        assert_eq!(all_successors(&ip_def, &s0, &acts_def), all_successors(&ip_tlc, &s0, &acts_tlc));
    }

    // 2. Shadowed parameter LocalId between recursive ShadowOp(1) and outer ShadowOp(2)
    //    must decline the outer split so `y' = p` still reads `p = 2` (not `p = 1`).
    let shadow_def = ip_def.split_actions(&call_expr(&ip_def, "ShadowNext"), None);
    let shadow_tlc = ip_tlc.split_actions(&call_expr(&ip_tlc, "ShadowNext"), None);
    assert_eq!(shadow_def.len(), 1, "capture conflict must decline guarded split");
    assert_eq!(all_successors(&ip_def, &s0, &shadow_def), vec![vec![Value::Int(1), Value::Int(2)], vec![Value::Int(2), Value::Int(2)]]);
    assert_eq!(all_successors(&ip_def, &s0, &shadow_def), all_successors(&ip_tlc, &s0, &shadow_tlc));

    // 3. Instance boundary (a.at.is_some()) declines guarded split.
    let inst_def = ip_def.split_actions(&call_expr(&ip_def, "InstGuard"), None);
    assert_eq!(inst_def.len(), 1, "instance-bounded branch must decline guarded split");

    // 4. Branch cap: 64 splits cleanly; 65 (> MAX_GUARDED_SPLIT_BRANCHES) declines and rolls back effects.
    let at_cap = ip_def.split_actions(&call_expr(&ip_def, "AtCap"), None);
    assert_eq!(at_cap.len(), MAX_GUARDED_SPLIT_BRANCHES);
    let (over_cap, lines) = Interp::hold_output(|| ip_def.split_actions(&call_expr(&ip_def, "OverCapImpure"), None));
    assert_eq!(over_cap.len(), 1, "exceeding MAX_GUARDED_SPLIT_BRANCHES must decline split");
    assert!(lines.is_empty(), "declined guarded split leaked PrintT output: {lines:?}");
    assert_eq!(ip_def.get_register(7), None, "declined guarded split leaked TLCSet register");
}

#[test]
fn state_level_leading_conjunct_is_never_split() {
    let body = "\
EXTENDS Integers
VARIABLE x
StateExists == (\\E u \\in 1..3 : x = u) /\\ x' = x + 1
StateOr == (x = 0 \\/ x = 1) /\\ x' = x + 1
";
    let ip = build_interp("StateLeadingGuard", body, false);
    for name in ["StateExists", "StateOr"] {
        let actions = ip.split_actions(&call_expr(&ip, name), None);
        assert_eq!(actions.len(), 1, "state-level leading conjunct in {name} must stay unsplit");
    }
}

#[test]
fn guarded_split_retains_unused_binder_when_pending_tail_has_effects() {
    let body = "\
EXTENDS Integers, TLC
VARIABLES x, y
Seed == TLCSet(1, 0)
Tail == TLCSet(1, TLCGet(1) + 1) /\\ x' = TLCGet(1)
StateNext == (\\E unused \\in 1..2 : x = 0 \\/ x = 1) /\\ Tail /\\ y' = y
ActNext == (\\E unused \\in 1..2 : (x = 0 /\\ y' = 1) \\/ (x = 1 /\\ y' = 2)) /\\ Tail
ActNestedNext == ((\\E unused \\in 1..2 : (x = 0 /\\ y' = 1) \\/ (x = 99 /\\ y' = 2)) /\\ x >= 0) /\\ Tail
";
    let s0 = [Value::Int(0), Value::Int(0)];
    for (action_name, expected_def_len, expected_succs) in [
        ("StateNext", 1usize, vec![vec![Value::Int(1), Value::Int(0)], vec![Value::Int(2), Value::Int(0)]]),
        ("ActNext", 4, vec![vec![Value::Int(1), Value::Int(1)], vec![Value::Int(2), Value::Int(1)]]),
        ("ActNestedNext", 4, vec![vec![Value::Int(1), Value::Int(1)], vec![Value::Int(2), Value::Int(1)]]),
    ] {
        let ip_def = build_interp("EffectTailDef", body, false);
        let ip_tlc = build_interp("EffectTailTlc", body, true);
        assert_eq!(ip_def.eval(&call_expr(&ip_def, "Seed"), &Env::default(), &Ctx::NONE).unwrap(), Value::TRUE);
        assert_eq!(ip_tlc.eval(&call_expr(&ip_tlc, "Seed"), &Env::default(), &Ctx::NONE).unwrap(), Value::TRUE);

        let acts_def = ip_def.split_actions(&call_expr(&ip_def, action_name), None);
        let acts_tlc = ip_tlc.split_actions(&call_expr(&ip_tlc, action_name), None);
        assert_eq!(acts_def.len(), expected_def_len, "{action_name} default action count");
        assert_eq!(acts_tlc.len(), 1, "{action_name} stays unsplit in -tlc");

        let succ_def = all_successors(&ip_def, &s0, &acts_def);
        let succ_tlc = all_successors(&ip_tlc, &s0, &acts_tlc);
        assert_eq!(succ_def, expected_succs, "{action_name} lost successor in default mode");
        assert_eq!(succ_def, succ_tlc, "{action_name} default vs -tlc successor mismatch");
    }
}

#[test]
fn guarded_split_keeps_effectful_domains_and_op_args_at_runtime_after_init() {
    let body = "\
EXTENDS Integers, TLC
VARIABLE x
Init == TLCSet(1, 0) /\\ x = 0
Op(v) == x' = v \\/ x' = v + 1
NextDomain == (\\E p \\in (IF TLCSet(1, 42) THEN 1..2 ELSE {}) : x' = p) /\\ TLCGet(1) = 42
NextNestedDomain == ((\\E p \\in (IF TLCSet(1, 42) THEN 1..2 ELSE {}) : x' = p) /\\ x = 0) /\\ TLCGet(1) = 42
NextOpArg == Op(IF TLCSet(1, 42) THEN 1 ELSE 0) /\\ TLCGet(1) = 42
NextDisjDomain == (x' = 9 \\/ (\\E p \\in (IF TLCSet(1, 42) THEN 1..2 ELSE {}) : x' = p)) /\\ (x' = 9 \\/ TLCGet(1) = 42)
";
    let run_order = |action_name: &str, tlc: bool| -> (usize, Vec<Vec<Value>>) {
        let ip = build_interp("EffectStartup", body, tlc);
        // Exact model execution order: split_actions -> init_states -> successors.
        let actions = ip.split_actions(&call_expr(&ip, action_name), None);
        let mut inits = Vec::new();
        let mut emit_init = |s0: &[Option<Value>]| -> EResult<bool> {
            inits.push(s0.iter().map(|v| v.clone().unwrap()).collect::<Vec<_>>());
            Ok(true)
        };
        ip.init_states(&call_expr(&ip, "Init"), &mut emit_init).unwrap();
        assert_eq!(inits, vec![vec![Value::Int(0)]]);
        let succs = all_successors(&ip, &inits[0], &actions);
        (actions.len(), succs)
    };

    for (name, expected_def_len, expected_succs) in [
        ("NextDomain", 1usize, vec![vec![Value::Int(1)], vec![Value::Int(2)]]),
        ("NextNestedDomain", 1, vec![vec![Value::Int(1)], vec![Value::Int(2)]]),
        ("NextOpArg", 1, vec![vec![Value::Int(1)], vec![Value::Int(2)]]),
        ("NextDisjDomain", 2, vec![vec![Value::Int(9)], vec![Value::Int(1)], vec![Value::Int(2)]]),
    ] {
        let (len_def, succ_def) = run_order(name, false);
        let (len_tlc, succ_tlc) = run_order(name, true);
        assert_eq!(len_def, expected_def_len, "{name} default action count");
        assert_eq!(len_tlc, 1, "{name} -tlc action count");
        assert_eq!(succ_def, expected_succs, "{name} default mode lost runtime effect/successor");
        assert_eq!(succ_def, succ_tlc, "{name} default vs -tlc mismatch");
    }
}

#[test]
fn guarded_split_shared_let_dag_and_walk_budget_stay_bounded() {
    let mut body = String::from(
        "EXTENDS Integers\n\
         VARIABLE x\n\
         NextLetDag ==\n\
           LET D0 == x = 1\n",
    );
    for k in 1..=32 {
        let prev = k - 1;
        body.push_str(&format!("               D{k} == D{prev} /\\ D{prev}\n"));
    }
    body.push_str("           IN (x' = 1 \\/ x' = 2) /\\ D32\n");

    // Non-shared tail exceeding MAX_SPLIT_WALK_VISITS nodes must decline the split quickly.
    fn balanced_conj(depth: u32) -> String {
        if depth == 0 {
            "x >= 0".into()
        } else {
            let half = balanced_conj(depth - 1);
            format!("({half} /\\ {half})")
        }
    }
    let big_tail = balanced_conj(11);
    body.push_str(&format!("NextHugeTail == (x' = 1 \\/ x' = 2) /\\ {big_tail}\n"));

    let ip = build_interp("LetDagTail", &body, false);

    let t0 = std::time::Instant::now();
    let dag_actions = ip.split_actions(&call_expr(&ip, "NextLetDag"), None);
    assert!(t0.elapsed() < std::time::Duration::from_secs(1), "NextLetDag split took {:?}", t0.elapsed());
    assert_eq!(dag_actions.len(), 2, "memoized LET DAG tail must still split into 2 actions");

    let t1 = std::time::Instant::now();
    let huge_actions = ip.split_actions(&call_expr(&ip, "NextHugeTail"), None);
    assert!(t1.elapsed() < std::time::Duration::from_secs(1), "NextHugeTail split took {:?}", t1.elapsed());
    assert_eq!(huge_actions.len(), 1, "tail exceeding MAX_SPLIT_WALK_VISITS must decline guarded split");
}

#[test]
fn guarded_split_handles_cyclic_cfg_redirect_and_infinite_recursive_op_without_overflow() {
    let dir = tlx_testkit::TempDir::new("split-cycle");
    let body = "\
EXTENDS Integers
VARIABLE x
Init == x = FALSE
A(n) == x' = ~x
Next == \\E i \\in {1, 2} : A(i)
ReDefNext == Next /\\ ~A(1)
RECURSIVE Loop(_)
Loop(n) == Loop(n + 1) /\\ x' = TRUE
RecNext == Loop(0)
";
    let path = dir.write("M.tla", &tlx_testkit::module("M", body));
    let cfg = tlx_front::cfg::parse_cfg("INIT Init\nNEXT Next\nCONSTANT Next <- ReDefNext\n").unwrap();
    for tlc in [false, true] {
        let prog = tlx_sema::Program::load(&path, &[]).unwrap();
        let ip = Interp::new(prog, cfg.clone()).unwrap();
        ip.set_compatibility(tlc);
        let actions = ip.split_actions(&call_expr(&ip, "Next"), None);
        assert_eq!(actions.len(), 1, "cyclic Next <- ReDefNext (tlc={tlc}) must stay 1 unsplit action");
        let rec_actions = ip.split_actions(&call_expr(&ip, "RecNext"), None);
        assert_eq!(rec_actions.len(), 1, "infinite recursive guarded op (tlc={tlc}) must stay 1 unsplit action");
    }
}

#[test]
fn singleton_and_split_failure_rolls_back_and_preserves_successors_and_siblings() {
    let body = "\
EXTENDS Integers
VARIABLE x
RECURSIVE RLet(_)
RLet(n) == LET Step == \\E i \\in (IF n > 0 THEN {n - 1} ELSE {}) : RLet(i)
           IN Step \\/ (n = 0 /\\ x' = 1)
NextLet == /\\ (x' = 0 \\/ RLet(2))
NextLetSiblings == (x' = 9) \\/ (/\\ (x' = 0 \\/ RLet(2))) \\/ (x' = 8)
NextLetBound == \\E p \\in {10, 20} : /\\ (x' = p \\/ RLet(2))
RECURSIVE RDeep(_)
RDeep(n) == (\\E i \\in (IF n > 0 THEN {n - 1} ELSE {}) : RDeep(i)) \\/ (n = 0 /\\ x' = 1)
NextDeep == /\\ (x' = 0 \\/ RDeep(100))
NextDeepSiblings == (x' = 9) \\/ (/\\ (x' = 0 \\/ RDeep(100))) \\/ (x' = 8)
";
    let ip_def = build_interp("SingletonRollbackDef", body, false);
    let ip_tlc = build_interp("SingletonRollbackTlc", body, true);
    let s0 = [Value::Int(0)];

    for (name, expected_def_len, expected_succs) in [
        ("NextLet", 1usize, vec![vec![Value::Int(0)], vec![Value::Int(1)]]),
        ("NextLetSiblings", 3, vec![vec![Value::Int(9)], vec![Value::Int(0)], vec![Value::Int(1)], vec![Value::Int(8)]]),
        ("NextLetBound", 2, vec![vec![Value::Int(10)], vec![Value::Int(1)], vec![Value::Int(20)], vec![Value::Int(1)]]),
        ("NextDeep", 1, vec![vec![Value::Int(0)], vec![Value::Int(1)]]),
        ("NextDeepSiblings", 3, vec![vec![Value::Int(9)], vec![Value::Int(0)], vec![Value::Int(1)], vec![Value::Int(8)]]),
    ] {
        let acts_def = ip_def.split_actions(&call_expr(&ip_def, name), None);
        let acts_tlc = ip_tlc.split_actions(&call_expr(&ip_tlc, name), None);
        assert_eq!(acts_def.len(), expected_def_len, "{name} default action count");
        let succ_def = all_successors(&ip_def, &s0, &acts_def);
        let succ_tlc = all_successors(&ip_tlc, &s0, &acts_tlc);
        assert_eq!(succ_def, expected_succs, "{name} default mode lost reachable successor");
        assert_eq!(succ_def, succ_tlc, "{name} default vs -tlc successor mismatch");
    }
}
