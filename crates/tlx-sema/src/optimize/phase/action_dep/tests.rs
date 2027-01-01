//! Unit tests for multi-dimensional `SlotTree` layout, algebraic semilattice
//! `SlotEffect` inference, short-circuit-safe `GuardAtom` extraction, NES/NDS
//! dependency queries, syntactic-perturbation invariance, and `SymGroup`
//! metadata helpers.

use std::collections::{BTreeMap, BTreeSet};

use tlx_front::cfg::{parse_cfg, Config};

use crate::builtins::Builtin as B;
use crate::hir::*;
use crate::optimize::phase::domain::{Atom, Domains};
use crate::optimize::phase::sym_norm::SymNormalizer;
use crate::optimize::phase::{
    branches, branches_with_if, confluence_reduction_avoiding, CheckSpec, ConfluenceActionInput, EvalCtx, SymGroup, SymGroupKind,
};
use crate::Program;

use super::*;

struct Fixture {
    program: Program,
    domains: Domains,
    init_branches: Vec<crate::optimize::phase::Branch>,
    defs: BTreeMap<String, Expr>,
}

impl Fixture {
    fn load(tag: &str, tla: &str, cfg_src: &str, op_names: &[&str]) -> Self {
        let dir = tlx_testkit::TempDir::with_spec(tag, tla, cfg_src);
        let mod_name =
            tla.lines().find_map(|l| l.split("MODULE ").nth(1)).and_then(|r| r.split_whitespace().next()).expect("MODULE header");
        let program = Program::load(&dir.join(format!("{mod_name}.tla")), &[]).expect("load spec");
        let cfg: Config = parse_cfg(cfg_src).expect("parse cfg");
        let mut norm = SymNormalizer::for_phase_with_config(&program, &cfg);

        let resolve_op = |name: &str| -> Expr {
            let RootSymbol::Def(did) = program.lookup_resolved_root(name).unwrap_or_else(|| panic!("missing op {name}")) else {
                panic!("{name} is not a Def");
            };
            Expr::new(ExprKind::Apply { op: OpRef::Def(did), args: vec![] }, program.defs[did.idx()].span)
        };

        let init_norm = norm.normalize(&resolve_op("Init")).expect("normalize Init");
        let next_norm = norm.normalize(&resolve_op("Next")).expect("normalize Next");
        let init_branches = branches_with_if(&init_norm).or_else(|| branches(&init_norm)).expect("init branches");
        let next_branches = branches_with_if(&next_norm).or_else(|| branches(&next_norm)).expect("next branches");
        let domains = Domains::infer(&program, &cfg, &init_branches, &next_branches).expect("infer domains");

        let mut defs = BTreeMap::new();
        for &name in op_names {
            let expr = norm.normalize(&resolve_op(name)).unwrap_or_else(|| panic!("normalize {name}"));
            defs.insert(name.to_owned(), expr);
        }
        Self { program, domains, init_branches, defs }
    }

    fn ctx(&self) -> EvalCtx<'_> {
        EvalCtx::new(&self.domains, None)
    }

    fn var_id(&self, name: &str) -> VarId {
        let idx = self.program.vars.iter().position(|v| v.name.as_ref() == name).unwrap_or_else(|| panic!("missing var {name}"));
        VarId(idx as u32)
    }

    fn layout(&self, cfg: SlotLayoutConfig) -> SlotLayout {
        let empty = BTreeMap::new();
        let actions: Vec<(&Expr, &BTreeMap<LocalId, Atom>)> = self.defs.values().map(|e| (e, &empty)).collect();
        SlotLayout::build(&self.program, self.ctx(), &self.init_branches, &actions, None, cfg).expect("build SlotLayout")
    }

    fn footprint(&self, layout: &SlotLayout, op: &str) -> ActionFootprint {
        analyze_action_footprint(&self.program, self.ctx(), layout, &self.defs[op], &BTreeMap::new())
    }
}

#[test]
fn multi_dim_map_and_record_slot_resolution_and_except_precision() {
    let tla = r#"
---- MODULE MultiDim ----
EXTENDS Naturals
CONSTANTS D1, D2, P1, P2
VARIABLES disk, blocksRead, rec, liveVar

Disk == {D1, D2}
Proc == {P1, P2}

Init ==
  /\ disk = [d \in Disk |-> [p \in Proc |-> 0]]
  /\ blocksRead = [p \in Proc |-> [d \in Disk |-> {}]]
  /\ rec = [pc |-> "idle", count |-> 0, msgs |-> {}]
  /\ liveVar \in Proc

WriteDisk ==
  /\ disk' = [disk EXCEPT ![D1][P1] = 1]
  /\ UNCHANGED <<blocksRead, rec, liveVar>>

ReadBlock ==
  /\ blocksRead' = [blocksRead EXCEPT ![P1][D2] = @ \cup {[type |-> "1a", val |-> 1]}]
  /\ UNCHANGED <<disk, rec, liveVar>>

UpdateRec ==
  /\ rec.pc = "idle"
  /\ rec' = [rec EXCEPT !.pc = "done", !.count = @ + 2, !.msgs = {[type |-> "2a", v |-> 0]} \cup @]
  /\ UNCHANGED <<disk, blocksRead, liveVar>>

UpdateRecByStrIndex ==
  /\ rec' = [rec EXCEPT !["msgs"] = {[type |-> "2b", v |-> 1]} \cup @]
  /\ UNCHANGED <<disk, blocksRead, liveVar>>

DynamicDiskWrite ==
  /\ disk' = [disk EXCEPT ![D1][liveVar] = 2]
  /\ UNCHANGED <<blocksRead, rec, liveVar>>

DynamicDiskRead ==
  /\ disk[D1][liveVar] = 0
  /\ UNCHANGED <<disk, blocksRead, rec, liveVar>>

Next == WriteDisk \/ ReadBlock \/ UpdateRec \/ DynamicDiskWrite \/ DynamicDiskRead
====
"#;
    let cfg = "INIT Init\nNEXT Next\nCONSTANTS D1 = D1 D2 = D2 P1 = P1 P2 = P2\n";
    let fix = Fixture::load(
        "action-dep-multidim",
        tla,
        cfg,
        &["WriteDisk", "ReadBlock", "UpdateRec", "UpdateRecByStrIndex", "DynamicDiskWrite", "DynamicDiskRead"],
    );
    let layout = fix.layout(SlotLayoutConfig::multi_dim());

    let v_disk = fix.var_id("disk");
    let v_blocks = fix.var_id("blocksRead");
    let v_rec = fix.var_id("rec");
    let v_live = fix.var_id("liveVar");

    // 1. 2D map subtree resolution for `disk[D1][P1]` and `disk[D1]`.
    let d1_slots = layout.subtree_slots(v_disk, &[SlotStep::Index(Atom::Model("D1".into()))]).expect("disk[D1] subtree");
    let d2_slots = layout.subtree_slots(v_disk, &[SlotStep::Index(Atom::Model("D2".into()))]).expect("disk[D2] subtree");
    assert_eq!(d1_slots.len(), 2);
    assert_eq!(d2_slots.len(), 2);
    let d1_p1 = layout
        .subtree_slots(v_disk, &[SlotStep::Index(Atom::Model("D1".into())), SlotStep::Index(Atom::Model("P1".into()))])
        .expect("disk[D1][P1]")[0];
    let d1_p2 = layout
        .subtree_slots(v_disk, &[SlotStep::Index(Atom::Model("D1".into())), SlotStep::Index(Atom::Model("P2".into()))])
        .expect("disk[D1][P2]")[0];
    assert_ne!(d1_p1, d1_p2);

    // `WriteDisk` touches ONLY `disk[D1][P1]` (`Assign`), leaving `disk[D1][P2]` and `disk[D2][*]` untouched.
    let fp_write = fix.footprint(&layout, "WriteDisk");
    assert_eq!(fp_write.effect(d1_p1), &SlotEffect::Assign);
    assert_eq!(fp_write.effect(d1_p2), &SlotEffect::Unchanged);
    for &s in &d2_slots {
        assert_eq!(fp_write.effect(s), &SlotEffect::Unchanged);
        assert!(!fp_write.reads(s));
    }

    // 2. 2D set-union `EXCEPT` on `blocksRead[P1][D2]`.
    let br_p1_d2 = layout
        .subtree_slots(v_blocks, &[SlotStep::Index(Atom::Model("P1".into())), SlotStep::Index(Atom::Model("D2".into()))])
        .expect("blocksRead[P1][D2]")[0];
    let br_p1_d1 = layout
        .subtree_slots(v_blocks, &[SlotStep::Index(Atom::Model("P1".into())), SlotStep::Index(Atom::Model("D1".into()))])
        .expect("blocksRead[P1][D1]")[0];
    assert!(matches!(br_p1_d2, SlotRef::Set(_)));
    let fp_read_block = fix.footprint(&layout, "ReadBlock");
    assert_eq!(
        fp_read_block.effect(br_p1_d2),
        &SlotEffect::SetUnion { added_record_type_tags: Some(BTreeSet::from([Atom::Str("1a".into())])) }
    );
    assert!(fp_read_block.reads(br_p1_d2));
    assert_eq!(fp_read_block.effect(br_p1_d1), &SlotEffect::Unchanged);
    assert!(!fp_read_block.reads(br_p1_d1));

    // 3. Record field slot resolution (`rec.pc`, `rec.count`, `rec["msgs"]`).
    let rec_pc = layout.subtree_slots(v_rec, &[SlotStep::Field("pc".into())]).expect("rec.pc")[0];
    let rec_count = layout.subtree_slots(v_rec, &[SlotStep::Field("count".into())]).expect("rec.count")[0];
    let rec_msgs = layout.subtree_slots(v_rec, &[SlotStep::Index(Atom::Str("msgs".into()))]).expect("rec[\"msgs\"]")[0];
    assert!(matches!(rec_pc, SlotRef::Phase(_)));
    assert!(matches!(rec_count, SlotRef::Nat(_)));
    assert!(matches!(rec_msgs, SlotRef::Set(_)));

    let fp_rec = fix.footprint(&layout, "UpdateRec");
    assert_eq!(fp_rec.effect(rec_pc), &SlotEffect::Assign);
    assert_eq!(fp_rec.effect(rec_count), &SlotEffect::NatDelta { min_delta: 2, max_delta: 2 });
    assert!(fp_rec.reads(rec_count));
    assert_eq!(fp_rec.effect(rec_msgs), &SlotEffect::SetUnion { added_record_type_tags: Some(BTreeSet::from([Atom::Str("2a".into())])) });
    assert!(fp_rec.reads(rec_msgs));
    if let SlotRef::Phase(p_idx) = rec_pc {
        let idle = layout.atom_index(p_idx, &Atom::Str("idle".into())).unwrap();
        assert_eq!(fp_rec.phase_eq_guard(p_idx), Some(idle));
    }

    let fp_rec_str = fix.footprint(&layout, "UpdateRecByStrIndex");
    assert_eq!(
        fp_rec_str.effect(rec_msgs),
        &SlotEffect::SetUnion { added_record_type_tags: Some(BTreeSet::from([Atom::Str("2b".into())])) }
    );
    assert!(fp_rec_str.reads(rec_msgs));
    assert_eq!(fp_rec_str.effect(rec_pc), &SlotEffect::Unchanged);
    assert_eq!(fp_rec_str.effect(rec_count), &SlotEffect::Unchanged);

    // 4. Negative fail-closed: dynamic index `disk[D1][liveVar]` widens ONLY `disk[D1]` subtree
    //    to read + `OpaqueWrite` (and marks `liveVar` read), leaving `disk[D2]` untouched.
    let live_slot = layout.all_slots_of(v_live)[0];
    let fp_dyn_write = fix.footprint(&layout, "DynamicDiskWrite");
    assert!(fp_dyn_write.reads(live_slot));
    for &s in &d1_slots {
        assert!(fp_dyn_write.reads(s), "disk[D1] leaf must be marked read on dynamic inner index");
        assert_eq!(fp_dyn_write.effect(s), &SlotEffect::OpaqueWrite, "disk[D1] leaf must widen to OpaqueWrite");
    }
    for &s in &d2_slots {
        assert!(!fp_dyn_write.reads(s), "unrelated disk[D2] leaf must stay unread");
        assert_eq!(fp_dyn_write.effect(s), &SlotEffect::Unchanged, "unrelated disk[D2] leaf must stay Unchanged");
    }

    let fp_dyn_read = fix.footprint(&layout, "DynamicDiskRead");
    assert!(fp_dyn_read.reads(live_slot));
    for &s in &d1_slots {
        assert!(fp_dyn_read.reads(s), "disk[D1] leaf must be marked read");
        assert_eq!(fp_dyn_read.effect(s), &SlotEffect::Unchanged);
    }
    for &s in &d2_slots {
        assert!(!fp_dyn_read.reads(s), "unrelated disk[D2] leaf must stay unread");
    }
}

#[test]
fn short_circuit_guard_barrier_drops_post_error_conjuncts() {
    let tla = r#"
---- MODULE GuardBarrier ----
EXTENDS Integers
CONSTANTS P1, P2
VARIABLES pc, x

Proc == {P1, P2}

Init ==
  /\ pc = [p \in Proc |-> "init"]
  /\ x = 0

RiskyFirst ==
  /\ (1 \div x) > 0
  /\ pc[P1] = "ready"
  /\ UNCHANGED <<pc, x>>

SafeThenRiskyThenSafe ==
  /\ "ready" = pc[P1]
  /\ (1 \div x) > 0
  /\ pc[P2] = "done"
  /\ UNCHANGED <<pc, x>>

SafeChain ==
  /\ x >= 1
  /\ 5 > x
  /\ pc[P1] /= "done"
  /\ pc[P2] \in {"init", "ready"}
  /\ UNCHANGED <<pc, x>>

Next == RiskyFirst \/ SafeThenRiskyThenSafe \/ SafeChain \/ (pc' = [pc EXCEPT ![P1] = "ready", ![P2] = "done"] /\ x' = x + 1)
====
"#;
    let cfg = "INIT Init\nNEXT Next\nCONSTANTS P1 = P1 P2 = P2\n";
    let fix = Fixture::load("action-dep-guard-barrier", tla, cfg, &["RiskyFirst", "SafeThenRiskyThenSafe", "SafeChain"]);
    let layout = fix.layout(SlotLayoutConfig::multi_dim());

    let v_pc = fix.var_id("pc");
    let SlotRef::Phase(pc_p1) = layout.subtree_slots(v_pc, &[SlotStep::Index(Atom::Model("P1".into()))]).unwrap()[0] else {
        panic!("expected Phase slot for pc[P1]");
    };
    let SlotRef::Phase(pc_p2) = layout.subtree_slots(v_pc, &[SlotStep::Index(Atom::Model("P2".into()))]).unwrap()[0] else {
        panic!("expected Phase slot for pc[P2]");
    };
    let ready_idx = layout.atom_index(pc_p1, &Atom::Str("ready".into())).unwrap();
    let done_idx = layout.atom_index(pc_p1, &Atom::Str("done".into())).unwrap();

    // Conjunct after `1 \div x > 0` MUST NOT be extracted.
    let fp_risky = fix.footprint(&layout, "RiskyFirst");
    assert!(fp_risky.guards.is_empty(), "guard after division barrier must be dropped: {:?}", fp_risky.guards);

    // Conjunct before `1 \div x > 0` IS extracted (even reversed `"ready" = pc[P1]`),
    // while conjunct after it is dropped.
    let fp_mixed = fix.footprint(&layout, "SafeThenRiskyThenSafe");
    assert_eq!(fp_mixed.guards, vec![GuardAtom::PhaseEq { slot: pc_p1, phase_idx: ready_idx }]);
    assert_eq!(fp_mixed.phase_eq_guard(pc_p2), None);

    // Total chain extracts `NatCmp` (both normal and reversed), `PhaseNe`, and `PhaseIn`.
    let fp_chain = fix.footprint(&layout, "SafeChain");
    assert!(fp_chain.guards.contains(&GuardAtom::NatCmp { slot: 0, op: CmpOp::Ge, bound: 1 }));
    assert!(fp_chain.guards.contains(&GuardAtom::NatCmp { slot: 0, op: CmpOp::Lt, bound: 5 }));
    assert!(fp_chain.guards.contains(&GuardAtom::PhaseNe { slot: pc_p1, phase_idx: done_idx }));
    let init_idx2 = layout.atom_index(pc_p2, &Atom::Str("init".into())).unwrap();
    let ready_idx2 = layout.atom_index(pc_p2, &Atom::Str("ready".into())).unwrap();
    let expected_mask = (1u64 << init_idx2) | (1u64 << ready_idx2);
    assert!(fp_chain.guards.contains(&GuardAtom::PhaseIn { slot: pc_p2, mask: expected_mask }));
}

#[test]
fn algebraic_set_union_and_nat_delta_syntactic_perturbations() {
    let tla = r#"
---- MODULE EffectsPerturb ----
EXTENDS Naturals
VARIABLES msgs, cnt, flag

HelperAdd(m) == msgs \cup {m}

Init ==
  /\ msgs = {}
  /\ cnt = 0
  /\ flag = "a"

Send1aLeft ==
  /\ msgs' = msgs \cup {[type |-> "1a", val |-> 1]}
  /\ UNCHANGED <<cnt, flag>>

Send1aRight ==
  /\ msgs' = {[type |-> "1a", val |-> 1]} \cup msgs
  /\ UNCHANGED <<cnt, flag>>

Send1aViaHelper ==
  /\ msgs' = HelperAdd([type |-> "1a", val |-> 2])
  /\ UNCHANGED <<cnt, flag>>

Send1bComp ==
  /\ msgs' = msgs \cup {[type |-> "1b", b |-> b] : b \in {1, 2}}
  /\ UNCHANGED <<cnt, flag>>

SendUntagged ==
  /\ msgs' = msgs \cup {[other |-> 1]}
  /\ UNCHANGED <<cnt, flag>>

IncLeft ==
  /\ cnt' = cnt + 2
  /\ UNCHANGED <<msgs, flag>>

IncRight ==
  /\ cnt' = 2 + cnt
  /\ UNCHANGED <<msgs, flag>>

DecOne ==
  /\ cnt >= 1
  /\ cnt' = cnt - 1
  /\ UNCHANGED <<msgs, flag>>

MaybeInc ==
  /\ (flag = "a" /\ cnt' = cnt + 1) \/ (flag = "b" /\ UNCHANGED cnt)
  /\ UNCHANGED <<msgs, flag>>

Next ==
  \/ Send1aLeft \/ Send1aRight \/ Send1aViaHelper \/ Send1bComp \/ SendUntagged
  \/ IncLeft \/ IncRight \/ DecOne \/ MaybeInc
  \/ (flag' = "b" /\ UNCHANGED <<msgs, cnt>>)
====
"#;
    let ops = ["Send1aLeft", "Send1aRight", "Send1aViaHelper", "Send1bComp", "SendUntagged", "IncLeft", "IncRight", "DecOne", "MaybeInc"];
    let fix = Fixture::load("action-dep-effects-perturb", tla, "INIT Init\nNEXT Next\n", &ops);
    let layout = fix.layout(SlotLayoutConfig::multi_dim());

    let s_msgs = layout.all_slots_of(fix.var_id("msgs"))[0];
    let s_cnt = layout.all_slots_of(fix.var_id("cnt"))[0];
    assert!(matches!(s_msgs, SlotRef::Set(0)));
    assert!(matches!(s_cnt, SlotRef::Nat(0)));

    let fp_1a_l = fix.footprint(&layout, "Send1aLeft");
    let fp_1a_r = fix.footprint(&layout, "Send1aRight");
    let fp_1a_h = fix.footprint(&layout, "Send1aViaHelper");
    let eff_1a = SlotEffect::SetUnion { added_record_type_tags: Some(BTreeSet::from([Atom::Str("1a".into())])) };
    assert_eq!(fp_1a_l.effect(s_msgs), &eff_1a);
    assert_eq!(fp_1a_r.effect(s_msgs), &eff_1a);
    assert_eq!(fp_1a_h.effect(s_msgs), &eff_1a);
    assert_eq!(fp_1a_l.reads_set, fp_1a_r.reads_set);
    assert_eq!(fp_1a_l.reads_set, fp_1a_h.reads_set);

    let fp_1b = fix.footprint(&layout, "Send1bComp");
    assert_eq!(fp_1b.effect(s_msgs), &SlotEffect::SetUnion { added_record_type_tags: Some(BTreeSet::from([Atom::Str("1b".into())])) });
    let fp_untagged = fix.footprint(&layout, "SendUntagged");
    assert_eq!(fp_untagged.effect(s_msgs), &SlotEffect::SetUnion { added_record_type_tags: None });

    let fp_inc_l = fix.footprint(&layout, "IncLeft");
    let fp_inc_r = fix.footprint(&layout, "IncRight");
    assert_eq!(fp_inc_l.effect(s_cnt), &SlotEffect::NatDelta { min_delta: 2, max_delta: 2 });
    assert_eq!(fp_inc_r.effect(s_cnt), &SlotEffect::NatDelta { min_delta: 2, max_delta: 2 });
    assert_eq!(fix.footprint(&layout, "DecOne").effect(s_cnt), &SlotEffect::NatDelta { min_delta: -1, max_delta: -1 });

    let fp_maybe = fix.footprint(&layout, "MaybeInc");
    assert_eq!(fp_maybe.effect(s_cnt), &SlotEffect::NatDelta { min_delta: 0, max_delta: 1 });
    assert!(fp_maybe.effect(s_cnt).is_monotone_non_decreasing());
    assert!(fp_maybe.reads(s_cnt), "multi-branch frame rule must mark cnt read");
}

#[test]
fn nes_nds_queries_and_semilattice_join_laws() {
    let tla = r#"
---- MODULE NesNds ----
EXTENDS Naturals, FiniteSets
VARIABLES msgs, cnt, kind

Init == msgs = {} /\ cnt = 0 /\ kind \in {"1a", "2b"}

Send1a == msgs' = msgs \cup {[type |-> "1a", val |-> 1]} /\ UNCHANGED <<cnt, kind>>
SendDynTag == msgs' = msgs \cup {[type |-> kind, val |-> 2]} /\ UNCHANGED <<cnt, kind>>
IncCnt == cnt' = cnt + 2 /\ UNCHANGED <<msgs, kind>>
DecCnt == cnt >= 1 /\ cnt' = cnt - 1 /\ UNCHANGED <<msgs, kind>>
Wait2b == {m \in msgs : m.type = "2b"} /= {} /\ UNCHANGED <<msgs, cnt, kind>>
Wait1aMem == [type |-> "1a", val |-> 1] \in msgs /\ UNCHANGED <<msgs, cnt, kind>>
Wait1aExists == (\E m \in msgs : m.type = "1a" /\ m.val = 1) /\ UNCHANGED <<msgs, cnt, kind>>
WaitAnyMsg == {} /= msgs /\ UNCHANGED <<msgs, cnt, kind>>
WaitCard == Cardinality(msgs) > 0 /\ UNCHANGED <<msgs, cnt, kind>>

Next == Send1a \/ SendDynTag \/ IncCnt \/ DecCnt \/ Wait2b \/ Wait1aMem \/ Wait1aExists \/ WaitAnyMsg \/ WaitCard
====
"#;
    let ops = ["Send1a", "SendDynTag", "IncCnt", "DecCnt", "Wait2b", "Wait1aMem", "Wait1aExists", "WaitAnyMsg", "WaitCard"];
    let fix = Fixture::load("action-dep-nes-nds", tla, "INIT Init\nNEXT Next\n", &ops);
    let layout = fix.layout(SlotLayoutConfig::multi_dim());

    let fp_1a = fix.footprint(&layout, "Send1a");
    let fp_dyn = fix.footprint(&layout, "SendDynTag");
    let fp_inc = fix.footprint(&layout, "IncCnt");
    let fp_dec = fix.footprint(&layout, "DecCnt");
    assert_eq!(fp_dyn.effect(SlotRef::Set(0)), &SlotEffect::SetUnion { added_record_type_tags: None });

    let g_wait_2b = &fix.footprint(&layout, "Wait2b").guards[0];
    let g_wait_1a = &fix.footprint(&layout, "Wait1aMem").guards[0];
    let g_wait_ex = &fix.footprint(&layout, "Wait1aExists").guards[0];
    let g_wait_any = &fix.footprint(&layout, "WaitAnyMsg").guards[0];
    let g_wait_card = &fix.footprint(&layout, "WaitCard").guards[0];
    assert_eq!(g_wait_2b, &GuardAtom::SetNonEmpty { slot: 0, tag_filter: Some(Atom::Str("2b".into())) });
    assert_eq!(g_wait_1a, &GuardAtom::SetMemTag { slot: 0, tag: Atom::Str("1a".into()) });
    assert_eq!(g_wait_ex, &GuardAtom::SetMemTag { slot: 0, tag: Atom::Str("1a".into()) });
    assert_eq!(g_wait_any, &GuardAtom::SetNonEmpty { slot: 0, tag_filter: None });
    assert_eq!(g_wait_card, &GuardAtom::SetNonEmpty { slot: 0, tag_filter: None });

    assert!(!effect_can_enable(g_wait_2b, &fp_1a));
    assert!(effect_can_enable(g_wait_1a, &fp_1a));
    assert!(effect_can_enable(g_wait_any, &fp_1a));
    assert!(!effect_can_disable(g_wait_2b, &fp_1a));
    assert!(!effect_can_disable(g_wait_1a, &fp_1a));
    assert!(!effect_can_disable(g_wait_any, &fp_1a));

    assert!(effect_can_enable(g_wait_2b, &fp_dyn));
    assert!(!effect_can_disable(g_wait_2b, &fp_dyn));
    assert!(!effect_can_enable(g_wait_2b, &fp_inc));
    assert!(!effect_can_disable(g_wait_2b, &fp_inc));

    let g_cnt_ge_5 = GuardAtom::NatCmp { slot: 0, op: CmpOp::Ge, bound: 5 };
    let g_cnt_lt_5 = GuardAtom::NatCmp { slot: 0, op: CmpOp::Lt, bound: 5 };
    assert!(effect_can_enable(&g_cnt_ge_5, &fp_inc) && !effect_can_disable(&g_cnt_ge_5, &fp_inc));
    assert!(!effect_can_enable(&g_cnt_ge_5, &fp_dec) && effect_can_disable(&g_cnt_ge_5, &fp_dec));
    assert!(!effect_can_enable(&g_cnt_lt_5, &fp_inc) && effect_can_disable(&g_cnt_lt_5, &fp_inc));
    assert!(effect_can_enable(&g_cnt_lt_5, &fp_dec) && !effect_can_disable(&g_cnt_lt_5, &fp_dec));

    let d1 = SlotEffect::NatDelta { min_delta: 1, max_delta: 2 };
    let d2 = SlotEffect::NatDelta { min_delta: -3, max_delta: 1 };
    let eff_1a = SlotEffect::SetUnion { added_record_type_tags: Some(BTreeSet::from([Atom::Str("1a".into())])) };
    let eff_1b = SlotEffect::SetUnion { added_record_type_tags: Some(BTreeSet::from([Atom::Str("1b".into())])) };
    assert_eq!(d1.join(&d2), SlotEffect::NatDelta { min_delta: -3, max_delta: 2 });
    assert_eq!(d1.join(&d2), d2.join(&d1));
    assert_eq!(SlotEffect::Unchanged.join(&d1), SlotEffect::NatDelta { min_delta: 0, max_delta: 2 });
    assert_eq!(
        eff_1a.join(&eff_1b),
        SlotEffect::SetUnion { added_record_type_tags: Some(BTreeSet::from([Atom::Str("1a".into()), Atom::Str("1b".into())])) }
    );
    assert_eq!(eff_1a.join(&SlotEffect::SetUnion { added_record_type_tags: None }), SlotEffect::SetUnion { added_record_type_tags: None });
    assert_eq!(d1.join(&eff_1a), SlotEffect::OpaqueWrite);
    assert_eq!(d1.join(&SlotEffect::Assign), SlotEffect::OpaqueWrite);
}

#[test]
fn three_dim_map_record_partial_leaf_and_raw_at_except() {
    let tla = r#"
---- MODULE ThreeDim ----
EXTENDS Naturals
CONSTANTS D1, D2, P1, P2
VARIABLES disk

Disk == {D1, D2}
Proc == {P1, P2}

Init == disk = [d \in Disk |-> [p \in Proc |-> [mbal |-> 0, bal |-> 0]]]

BumpMbal == disk' = [disk EXCEPT ![D1][P1].mbal = @ + 1]

Next == BumpMbal
====
"#;
    let cfg = "INIT Init\nNEXT Next\nCONSTANTS D1 = D1 D2 = D2 P1 = P1 P2 = P2\n";
    let fix = Fixture::load("action-dep-3d", tla, cfg, &["BumpMbal"]);

    let layout_3d = fix.layout(SlotLayoutConfig::multi_dim());
    let v_disk = fix.var_id("disk");
    let mbal_d1_p1 = layout_3d
        .subtree_slots(
            v_disk,
            &[SlotStep::Index(Atom::Model("D1".into())), SlotStep::Index(Atom::Model("P1".into())), SlotStep::Field("mbal".into())],
        )
        .expect("3D disk[D1][P1].mbal")[0];
    let bal_d1_p1 = layout_3d
        .subtree_slots(
            v_disk,
            &[SlotStep::Index(Atom::Model("D1".into())), SlotStep::Index(Atom::Model("P1".into())), SlotStep::Field("bal".into())],
        )
        .expect("3D disk[D1][P1].bal")[0];
    let d2_slots = layout_3d.subtree_slots(v_disk, &[SlotStep::Index(Atom::Model("D2".into()))]).expect("disk[D2]");

    let fp_3d = fix.footprint(&layout_3d, "BumpMbal");
    assert_eq!(fp_3d.effect(mbal_d1_p1), &SlotEffect::NatDelta { min_delta: 1, max_delta: 1 });
    assert!(fp_3d.reads(mbal_d1_p1));
    assert_eq!(fp_3d.effect(bal_d1_p1), &SlotEffect::Unchanged);
    assert!(!fp_3d.reads(bal_d1_p1));
    for &s in &d2_slots {
        assert_eq!(fp_3d.effect(s), &SlotEffect::Unchanged);
        assert!(!fp_3d.reads(s));
    }

    // Raw un-desugared `ExprKind::At` yields the exact same `NatDelta`.
    let RootSymbol::Def(did) = fix.program.lookup_resolved_root("BumpMbal").unwrap() else { unreachable!() };
    let DefKind::Op(raw_bump) = &fix.program.defs[did.idx()].kind else { unreachable!() };
    let fp_raw = analyze_action_footprint(&fix.program, fix.ctx(), &layout_3d, raw_bump, &BTreeMap::new());
    assert_eq!(fp_raw.effect(mbal_d1_p1), &SlotEffect::NatDelta { min_delta: 1, max_delta: 1 });
    assert!(fp_raw.reads(mbal_d1_p1));
    assert_eq!(fp_raw.effect(bal_d1_p1), &SlotEffect::Unchanged);

    // Depth-1 layout treats `![D1][P1].mbal` as a partial update beyond leaf `disk[D1]`.
    let layout_1d =
        fix.layout(SlotLayoutConfig { max_depth: 1, expand_records: false, classify_sets: false, ..SlotLayoutConfig::multi_dim() });
    let d1_leaf = layout_1d.subtree_slots(v_disk, &[SlotStep::Index(Atom::Model("D1".into()))]).expect("1D disk[D1]")[0];
    let d2_leaf = layout_1d.subtree_slots(v_disk, &[SlotStep::Index(Atom::Model("D2".into()))]).expect("1D disk[D2]")[0];
    let fp_1d = fix.footprint(&layout_1d, "BumpMbal");
    assert!(fp_1d.reads(d1_leaf));
    assert_eq!(fp_1d.effect(d1_leaf), &SlotEffect::OpaqueWrite);
    assert!(!fp_1d.reads(d2_leaf));
    assert_eq!(fp_1d.effect(d2_leaf), &SlotEffect::Unchanged);
}

#[test]
fn guards_mutually_exclusive_covers_phase_and_nat_contradictions() {
    let p_eq0 = GuardAtom::PhaseEq { slot: 0, phase_idx: 0 };
    let p_eq1 = GuardAtom::PhaseEq { slot: 0, phase_idx: 1 };
    let p_ne0 = GuardAtom::PhaseNe { slot: 0, phase_idx: 0 };
    let p_in12 = GuardAtom::PhaseIn { slot: 0, mask: (1 << 1) | (1 << 2) };
    let p_in03 = GuardAtom::PhaseIn { slot: 0, mask: (1 << 0) | (1 << 3) };

    let mutex = |a: &GuardAtom, b: &GuardAtom| guards_mutually_exclusive(std::slice::from_ref(a), std::slice::from_ref(b));
    assert!(mutex(&p_eq0, &p_eq1));
    assert!(mutex(&p_eq0, &p_ne0));
    assert!(mutex(&p_eq0, &p_in12));
    assert!(mutex(&p_in12, &p_in03));
    assert!(!mutex(&p_eq1, &p_in12));
    assert!(!mutex(&p_eq0, &p_in03));

    let n_lt5 = GuardAtom::NatCmp { slot: 0, op: CmpOp::Lt, bound: 5 };
    let n_ge5 = GuardAtom::NatCmp { slot: 0, op: CmpOp::Ge, bound: 5 };
    let n_eq3 = GuardAtom::NatCmp { slot: 0, op: CmpOp::Eq, bound: 3 };
    let n_ne3 = GuardAtom::NatCmp { slot: 0, op: CmpOp::Neq, bound: 3 };
    let n_le5 = GuardAtom::NatCmp { slot: 0, op: CmpOp::Le, bound: 5 };
    assert!(mutex(&n_lt5, &n_ge5));
    assert!(mutex(&n_eq3, &n_ne3));
    assert!(!mutex(&n_le5, &n_ge5));
    assert_eq!(CmpOp::Lt.negate(), CmpOp::Ge);
    assert_eq!(CmpOp::Le.negate(), CmpOp::Gt);
    assert_eq!(CmpOp::Eq.negate(), CmpOp::Neq);
}

#[test]
fn read_budget_exhaustion_fails_closed_to_all_read_and_opaque_write() {
    let sp = Span::default();
    let tla = "---- MODULE Budget ----\nEXTENDS Naturals\nVARIABLES a, b\nInit == a = 0 /\\ b = 0\nNext == UNCHANGED <<a, b>>\n====\n";
    let fix = Fixture::load("action-dep-budget", tla, "INIT Init\nNEXT Next\n", &[]);
    let layout = fix.layout(SlotLayoutConfig::multi_dim());

    // Build an `And` with > MAX_READ_WORK trivial conjuncts plus `UNCHANGED <<a, b>>`.
    let mut terms = Vec::with_capacity(MAX_READ_WORK + 8);
    for _ in 0..(MAX_READ_WORK + 4) {
        terms.push(Expr::new(ExprKind::Bool(true), sp));
    }
    terms.push(Expr::new(
        ExprKind::Builtin {
            op: B::Unchanged,
            args: vec![Expr::new(
                ExprKind::Tuple(vec![Expr::new(ExprKind::Var(VarId(0)), sp), Expr::new(ExprKind::Var(VarId(1)), sp)]),
                sp,
            )],
        },
        sp,
    ));
    let huge = Expr::new(ExprKind::And(terms), sp);
    let fp = analyze_action_footprint(&fix.program, fix.ctx(), &layout, &huge, &BTreeMap::new());
    let sa = layout.all_slots_of(fix.var_id("a"))[0];
    let sb = layout.all_slots_of(fix.var_id("b"))[0];
    assert!(fp.reads(sa) && fp.reads(sb));
    assert_eq!(fp.effect(sa), &SlotEffect::OpaqueWrite);
    assert_eq!(fp.effect(sb), &SlotEffect::OpaqueWrite);
}

#[test]
fn sym_group_metadata_helpers_validate_model_str_and_int() {
    let m = SymGroup::model(vec!["p1".into(), "p2".into()]);
    assert_eq!(m.atom_count(), 2);
    assert!(m.has_valid_keys());
    assert_eq!(m.parsed_int_keys(), None);
    assert_eq!(m.to_atoms(), Some(vec![Atom::Model("p1".into()), Atom::Model("p2".into())]));

    let s = SymGroup::str(vec!["a".into(), "b".into()]);
    assert!(s.has_valid_keys());
    assert_eq!(s.parsed_int_keys(), None);
    assert_eq!(s.to_atoms(), Some(vec![Atom::Str("a".into()), Atom::Str("b".into())]));

    let i = SymGroup::int_def("Proc", vec![1, 2, 3]);
    assert_eq!(i.atom_count(), 3);
    assert!(i.has_valid_keys());
    assert_eq!(i.parsed_int_keys(), Some(vec![1, 2, 3]));
    assert_eq!(i.to_atoms(), Some(vec![Atom::Num(1), Atom::Num(2), Atom::Num(3)]));

    // Duplicate integer values with different spellings must be rejected.
    let dup_int = SymGroup { kind: SymGroupKind::Int, keys: vec!["1".into(), "01".into()], source_def: None };
    assert_eq!(dup_int.parsed_int_keys(), None);
    assert!(!dup_int.has_valid_keys());

    // Non-integer key in Int group rejected.
    let bad_int = SymGroup { kind: SymGroupKind::Int, keys: vec!["1".into(), "x".into()], source_def: None };
    assert_eq!(bad_int.parsed_int_keys(), None);
    assert!(!bad_int.has_valid_keys());

    // `source_def` forbidden on Model/Str and empty `source_def` forbidden on Int.
    let bad_model_def = SymGroup { kind: SymGroupKind::Model, keys: vec!["p1".into(), "p2".into()], source_def: Some("P".into()) };
    assert!(!bad_model_def.has_valid_keys());
    let empty_int_def = SymGroup { kind: SymGroupKind::Int, keys: vec!["1".into(), "2".into()], source_def: Some(String::new()) };
    assert!(!empty_int_def.has_valid_keys());
}

#[test]
fn unsafe_partial_membership_and_untagged_set_guards_fail_closed() {
    // 1. Partial LHS record (`Head(q)` with empty `q = <<>>` and `msgs = {}`) must NOT
    //    publish `SetMemTag`, while total literal record membership DOES publish it.
    let tla_head = r#"
---- MODULE HeadMemGuard ----
EXTENDS Sequences
VARIABLES q, msgs

Init == q = <<>> /\ msgs = {}

SafeMem == [type |-> "ack", val |-> 1] \in msgs /\ UNCHANGED <<q, msgs>>
PartialMem == [type |-> "ack", val |-> Head(q)] \in msgs /\ UNCHANGED <<q, msgs>>
SendAck == msgs' = msgs \cup {[type |-> "ack", val |-> 1]} /\ UNCHANGED q

Next == SafeMem \/ PartialMem \/ SendAck
====
"#;
    let fix = Fixture::load("action-dep-head-mem", tla_head, "INIT Init\nNEXT Next\n", &["SafeMem", "PartialMem"]);
    let layout = fix.layout(SlotLayoutConfig::multi_dim());
    assert_eq!(fix.footprint(&layout, "SafeMem").guards, vec![GuardAtom::SetMemTag { slot: 0, tag: Atom::Str("ack".into()) }]);
    assert!(fix.footprint(&layout, "PartialMem").guards.is_empty(), "partial Head(q) membership must not publish SetMemTag");

    // 2. Untagged or incomparable elements in `msgs` must suppress tag-filtered `SetFilter`/
    //    `\E` guards (falling back to safe `SetNonEmpty { tag_filter: None }`) and reject
    //    incomparable record membership.
    let tla_untagged = r#"
---- MODULE UntaggedSetGuard ----
VARIABLES msgs

Init == msgs = {}

SendStrVal == msgs' = msgs \cup {[type |-> "ack", val |-> "s"]}
SendUntagged == msgs' = msgs \cup {[other |-> 1]}
IncompMem == [type |-> "ack", val |-> 1] \in msgs /\ UNCHANGED msgs
Filter2b == {m \in msgs : m.type = "2b"} /= {} /\ UNCHANGED msgs
Exists1a == (\E m \in msgs : m.type = "1a") /\ UNCHANGED msgs

Next == SendStrVal \/ SendUntagged \/ IncompMem \/ Filter2b \/ Exists1a
====
"#;
    let fix2 = Fixture::load("action-dep-untagged-mem", tla_untagged, "INIT Init\nNEXT Next\n", &["IncompMem", "Filter2b", "Exists1a"]);
    let layout2 = fix2.layout(SlotLayoutConfig::multi_dim());
    assert!(fix2.footprint(&layout2, "IncompMem").guards.is_empty(), "incomparable record field must suppress SetMemTag");
    assert_eq!(
        fix2.footprint(&layout2, "Filter2b").guards,
        vec![GuardAtom::SetNonEmpty { slot: 0, tag_filter: None }],
        "untagged element in msgs must fall back from Some(\"2b\") to None"
    );
    assert_eq!(
        fix2.footprint(&layout2, "Exists1a").guards,
        vec![GuardAtom::SetNonEmpty { slot: 0, tag_filter: None }],
        "untagged element in msgs must fall back from SetMemTag to SetNonEmpty"
    );
}

#[test]
fn confluence_1d_parity_preserves_legacy_eligibility_and_masks() {
    let run_confluence = |tag: &str, tla: &str| {
        let dir = tlx_testkit::TempDir::with_spec(tag, tla, "INIT Init\nNEXT Next\n");
        let mod_name = tla.lines().find_map(|l| l.split("MODULE ").nth(1)).and_then(|r| r.split_whitespace().next()).unwrap();
        let prog = Program::load(&dir.join(format!("{mod_name}.tla")), &[]).expect("load spec");
        let cfg = parse_cfg("INIT Init\nNEXT Next\n").expect("cfg");
        let op_expr = |name: &str| {
            let RootSymbol::Def(did) = prog.lookup_resolved_root(name).unwrap() else { unreachable!() };
            Expr::new(ExprKind::Apply { op: OpRef::Def(did), args: vec![] }, prog.defs[did.idx()].span)
        };
        let init = op_expr("Init");
        let next = op_expr("Next");
        let actions = vec![
            ConfluenceActionInput { name: "Step".into(), expr: op_expr("Step"), bindings: vec![] },
            ConfluenceActionInput { name: "Flip".into(), expr: op_expr("Flip"), bindings: vec![] },
        ];
        confluence_reduction_avoiding(&prog, &cfg, &init, &next, &actions, CheckSpec::default(), None, &BTreeSet::new())
    };

    // 1. Direct `pc = "a"` is eligible, while negated inequality `~(pc /= "a")` stays ineligible.
    let tla_direct = r#"
---- MODULE ConfDirect ----
VARIABLES pc, x
Init == pc = "a" /\ x = FALSE
Step == pc = "a" /\ pc' = "b" /\ UNCHANGED x
Flip == x' = ~x /\ UNCHANGED pc
Next == Step \/ Flip
====
"#;
    let tla_neg = r#"
---- MODULE ConfNeg ----
VARIABLES pc, x
Init == pc = "a" /\ x = FALSE
Step == ~(pc /= "a") /\ pc' = "b" /\ UNCHANGED x
Flip == x' = ~x /\ UNCHANGED pc
Next == Step \/ Flip
====
"#;
    assert!(run_confluence("conf-parity-direct", tla_direct).is_some());
    assert!(run_confluence("conf-parity-neg", tla_neg).is_none());

    // 2. Three 32-key Boolean maps declared before `pc` and `x` reserve leaf slots for later
    //    variables under `multi_dim()` so `Step` and `Flip` certify cleanly.
    let tla_maps = r#"
---- MODULE Conf96Maps ----
EXTENDS Naturals
VARIABLES m1, m2, m3, pc, x
Init ==
  /\ m1 = [i \in 1..32 |-> FALSE]
  /\ m2 = [i \in 1..32 |-> FALSE]
  /\ m3 = [i \in 1..32 |-> FALSE]
  /\ pc = "a"
  /\ x = FALSE
Step == pc = "a" /\ pc' = "b" /\ UNCHANGED <<m1, m2, m3, x>>
Flip == x' = ~x /\ UNCHANGED <<m1, m2, m3, pc>>
Next == Step \/ Flip
====
"#;
    assert!(run_confluence("conf-parity-96maps", tla_maps).is_some());

    // 3. Identity EXCEPT update `[m EXCEPT ![1] = m[1]]` reports `Unchanged` in `multi_dim()`.
    let tla_id = r#"
---- MODULE IdExcept ----
EXTENDS Naturals
VARIABLES m
Init == m = [i \in {1, 2} |-> 0]
IdUpdate == m' = [m EXCEPT ![1] = m[1]]
Next == IdUpdate
====
"#;
    let fix_id = Fixture::load("action-dep-id-except", tla_id, "INIT Init\nNEXT Next\n", &["IdUpdate"]);
    let layout_md = fix_id.layout(SlotLayoutConfig::multi_dim());
    let m1_md = layout_md.subtree_slots(fix_id.var_id("m"), &[SlotStep::Index(Atom::Num(1))]).unwrap()[0];
    assert_eq!(fix_id.footprint(&layout_md, "IdUpdate").effect(m1_md), &SlotEffect::Unchanged);

    // 4. Exhausting the cumulative read budget fails closed to all-read + `OpaqueWrite`.
    let sp = Span::default();
    let mut terms = Vec::with_capacity(MAX_READ_WORK + 8);
    for _ in 0..(MAX_READ_WORK + 4) {
        terms.push(Expr::new(ExprKind::Bool(true), sp));
    }
    terms.push(Expr::new(ExprKind::Builtin { op: B::Unchanged, args: vec![Expr::new(ExprKind::Var(VarId(0)), sp)] }, sp));
    let huge = Expr::new(ExprKind::And(terms), sp);
    let fp_md = analyze_action_footprint(&fix_id.program, fix_id.ctx(), &layout_md, &huge, &BTreeMap::new());
    assert!(fp_md.writes(m1_md) && fp_md.reads(m1_md));
}

#[test]
fn guard_restriction_set_normalizes_exclusions_and_projects_nat_bounds() {
    // `x /= 0` lifts `lo` to 1; combining with `x <= 0` is unsatisfiable `(1, Some(0))`.
    let g_ne0 = [GuardAtom::NatCmp { slot: 0, op: CmpOp::Neq, bound: 0 }];
    let r_ne0 = GuardRestrictionSet::from_guards(&g_ne0);
    assert_eq!(r_ne0.nat[&0].project_nat_bounds(), (1, None));

    let g_le0 = [GuardAtom::NatCmp { slot: 0, op: CmpOp::Le, bound: 0 }];
    assert!(guards_mutually_exclusive(&g_ne0, &g_le0));

    // Interior exclusion (`x >= 2 /\ x <= 5 /\ x /= 3`) stays mutex against `x = 3` in the
    // general query while projecting conservatively to `(2, Some(5))` for Lean interval tables.
    let g_interior = [
        GuardAtom::NatCmp { slot: 0, op: CmpOp::Ge, bound: 2 },
        GuardAtom::NatCmp { slot: 0, op: CmpOp::Le, bound: 5 },
        GuardAtom::NatCmp { slot: 0, op: CmpOp::Neq, bound: 3 },
    ];
    let g_eq3 = [GuardAtom::NatCmp { slot: 0, op: CmpOp::Eq, bound: 3 }];
    assert!(guards_mutually_exclusive(&g_interior, &g_eq3));
    let r_int = GuardRestrictionSet::from_guards(&g_interior);
    assert_eq!(r_int.nat[&0].project_nat_bounds(), (2, Some(5)));

    // Negative upper bound projects cleanly to unsatisfiable `(1, Some(0))`.
    let g_lt0 = [GuardAtom::NatCmp { slot: 0, op: CmpOp::Lt, bound: 0 }];
    assert_eq!(GuardRestrictionSet::from_guards(&g_lt0).nat[&0].project_nat_bounds(), (1, Some(0)));

    // Phase mask intersection + exclusion.
    let g_phase = [GuardAtom::PhaseIn { slot: 0, mask: 0b110 }, GuardAtom::PhaseNe { slot: 0, phase_idx: 1 }];
    let r_phase = GuardRestrictionSet::from_guards(&g_phase).phase[&0];
    assert!(r_phase.is_narrowed());
    assert!(!r_phase.allows(0) && !r_phase.allows(1) && r_phase.allows(2));
    assert!(guards_mutually_exclusive(&g_phase, &[GuardAtom::PhaseEq { slot: 0, phase_idx: 1 }]));
    assert!(!guards_mutually_exclusive(&g_phase, &[GuardAtom::PhaseEq { slot: 0, phase_idx: 2 }]));
}

#[test]
fn shared_walk_except_prefix_and_scoped_leaf_hook_reads() {
    let tla = r#"
---- MODULE ScopedHook ----
EXTENDS Naturals
VARIABLES s, x
Init ==
  /\ s = [i \in {1, 2} |-> {}]
  /\ x = 0
UnionOne == s' = [s EXCEPT ![1] = @ \cup {x}] /\ UNCHANGED x
NestedAt == s' = [s EXCEPT ![1] = @ \cup {1}] /\ x' = x
Next == UnionOne \/ NestedAt
====
"#;
    let fix = Fixture::load("action-dep-scoped-hook", tla, "INIT Init\nNEXT Next\n", &["UnionOne"]);
    let layout = fix.layout(SlotLayoutConfig::multi_dim());
    let v_s = fix.var_id("s");
    let v_x = fix.var_id("x");
    let s1 = layout.subtree_slots(v_s, &[SlotStep::Index(Atom::Num(1))]).unwrap()[0];
    let s2 = layout.subtree_slots(v_s, &[SlotStep::Index(Atom::Num(2))]).unwrap()[0];
    let sx = layout.subtree_slots(v_x, &[]).unwrap()[0];

    let sp = Span::default();
    let exact = [ExceptKey::Index(vec![Expr::new(ExprKind::Num(1), sp)])];
    let (node, steps) = layout.var_slots[v_s.idx()].walk_except_prefix(fix.ctx(), &exact, &BTreeMap::new());
    assert_eq!(node, &SlotTree::Scalar(s1));
    assert_eq!(steps, vec![SlotStep::Index(Atom::Num(1))]);

    let mut fp = ActionFootprint::empty(&layout);
    let act_expr = &fix.defs["UnionOne"];
    record_action_reads_with_leaf_hook(
        fix.ctx(),
        &layout,
        act_expr,
        &BTreeMap::new(),
        &mut fp,
        |slot, allow_at, rhs, aliases, fp, budget| {
            if slot == s1 {
                let added = extract_static_set_union_added(fix.ctx(), &layout, slot, allow_at, rhs, aliases)?;
                let slot_slice = [slot];
                let at_scope = allow_at.then_some(&slot_slice[..]);
                let mut ok = true;
                for a in added {
                    ok &= record_expr_reads_scoped(fix.ctx(), &layout, a, aliases, at_scope, fp, budget);
                }
                return Some(ok);
            }
            None
        },
    );
    assert!(!fp.reads(s1), "union hook should skip target LHS @ read on s[1]");
    assert!(!fp.reads(s2), "unrelated sibling s[2] must not be marked read");
    assert!(fp.reads(sx), "added payload x must be recorded as read");
}

#[test]
fn three_index_tlceval_and_primed_slot_reads_follow_shared_projection_policy() {
    let tla = r#"
---- MODULE ThreeDim ----
EXTENDS Naturals
VARIABLES cube, rec
Init ==
  /\ cube = [a \in {1, 2} |-> [b \in {1, 2} |-> [c \in {1, 2} |-> 0]]]
  /\ rec = [x |-> 0, y |-> 0]
Step ==
  /\ cube' = [cube EXCEPT ![1][2][1] = 1]
  /\ rec' = [rec EXCEPT !.x = 1]
Next == Step
====
"#;
    let fix = Fixture::load("action-dep-3d-proj", tla, "INIT Init\nNEXT Next\n", &["Step"]);
    let layout = fix.layout(SlotLayoutConfig::multi_dim());
    let v_cube = fix.var_id("cube");
    let v_rec = fix.var_id("rec");
    let sp = Span::default();
    let ex = |kind| Expr::new(kind, sp);
    let idx = |f: Expr, n: i128| ex(ExprKind::FnApp { func: f, args: vec![ex(ExprKind::Num(n))] });
    let tlc_eval = |inner: Expr| ex(ExprKind::Builtin { op: B::TLCEval, args: vec![inner] });
    let prime = |inner: Expr| ex(ExprKind::Builtin { op: B::Prime, args: vec![inner] });

    let leaf_121 = layout
        .subtree_slots(v_cube, &[SlotStep::Index(Atom::Num(1)), SlotStep::Index(Atom::Num(2)), SlotStep::Index(Atom::Num(1))])
        .expect("cube[1][2][1]")[0];
    let leaf_211 = layout
        .subtree_slots(v_cube, &[SlotStep::Index(Atom::Num(2)), SlotStep::Index(Atom::Num(1)), SlotStep::Index(Atom::Num(1))])
        .expect("cube[2][1][1]")[0];
    assert_ne!(leaf_121, leaf_211);

    // 3-index path and `TLCEval`-wrapped 3-index path resolve identically, in root-outward order.
    let e_121 = idx(idx(idx(ex(ExprKind::Var(v_cube)), 1), 2), 1);
    let e_121_wrapped = tlc_eval(idx(tlc_eval(idx(idx(tlc_eval(ex(ExprKind::Var(v_cube))), 1), 2)), 1));
    assert_eq!(layout.resolve_leaf_slot(fix.ctx(), &e_121, &BTreeMap::new()), Some(leaf_121));
    assert_eq!(layout.resolve_leaf_slot(fix.ctx(), &e_121_wrapped, &BTreeMap::new()), Some(leaf_121));

    // `resolve_leaf_slot` forbids primed roots, while `record_expr_reads` accepts primed root slots precisely.
    let e_121_primed = idx(idx(idx(prime(ex(ExprKind::Var(v_cube))), 1), 2), 1);
    assert!(layout.resolve_leaf_slot(fix.ctx(), &e_121_primed, &BTreeMap::new()).is_none());
    let mut fp = ActionFootprint::empty(&layout);
    record_expr_reads(fix.ctx(), &layout, &e_121_primed, &BTreeMap::new(), &mut fp);
    assert!(fp.reads(leaf_121));
    assert!(!fp.reads(leaf_211));

    // String-key spelling `rec["x"]` resolves identically to `rec.x`.
    let rec_x = layout.subtree_slots(v_rec, &[SlotStep::Field("x".into())]).expect("rec.x")[0];
    let e_str = ex(ExprKind::FnApp { func: ex(ExprKind::Var(v_rec)), args: vec![ex(ExprKind::Str("x".into()))] });
    assert_eq!(layout.resolve_leaf_slot(fix.ctx(), &e_str, &BTreeMap::new()), Some(rec_x));
}
