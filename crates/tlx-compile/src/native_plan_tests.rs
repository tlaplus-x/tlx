use std::sync::Arc;

use tlx_layout::{Layout, Shape};
use tlx_value::Value;

use super::*;
use crate::enc::mixed::{RegionCtx, RegionInfo};

fn typing() -> Typing {
    Typing::new(Arc::new(Layout::new(vec![Shape::Int { lo: 0, hi: 2 }])))
}

fn region(e: &Expr) -> Region {
    Region {
        expr: e.clone(),
        temps: Arc::from([]),
        inputs: Vec::new(),
        ctx: RegionCtx::StatePred,
        assigned: Arc::from([]),
        info: RegionInfo::default(),
    }
}

fn konst(b: bool) -> Expr {
    Expr::new(Ty::Bool, ExprKind::Const(Value::Bool(b)))
}

#[test]
fn sites_tell_the_node_and_its_conversion_apart() {
    let e = konst(true);
    assert_eq!(site(&e, false) & 1, 0, "IR nodes are aligned");
    assert_eq!(site(&e, true), site(&e, false) | 1);
    assert_ne!(site(&e, false), site(&konst(true), false));
}

#[test]
fn native_set_any_and_equality() {
    let mut n = NativeSet { actions: vec![false, false], invariants: vec![false], ..Default::default() };
    assert!(!n.any());
    let m = n.clone();
    n.invariants[0] = true;
    assert!(n.any() && n != m);
    assert!(NativeSet { init: true, ..Default::default() }.any());
}

struct Volatile(bool);

impl RegionOracle for Volatile {
    fn reads(&self, _: &Expr) -> Option<Reads> {
        None
    }
    fn stmt_volatile(&self, _: &Stmt) -> bool {
        self.0
    }
    fn expr_volatile(&self, _: &Expr) -> bool {
        self.0
    }
}

#[test]
fn volatile_functions_are_not_mixed() {
    let f = ActionFn { name: "A".into(), params: Vec::new(), temps: Vec::new(), body: Stmt::Stop };
    let p = PredFn { name: "P".into(), temps: Vec::new(), body: konst(true) };
    assert!(Volatile(false).mixes_action(&f) && Volatile(false).mixes_pred(&p));
    assert!(!Volatile(true).mixes_action(&f) && !Volatile(true).mixes_pred(&p));
}

/// The builder keeps regions and call sites in step; the cursor hands out
/// the regions of a site in id order and checks that all were taken.
#[test]
fn regions_are_called_once_at_their_sites() {
    let (a, b, c) = (konst(true), konst(false), konst(true));
    let mut rb = RegionBuilder::default();
    assert_eq!(rb.push(region(&a), site(&a, false)), 0);
    let mark = rb.len();
    rb.push(region(&c), site(&c, true));
    rb.truncate(mark);
    assert_eq!(rb.push(region(&b), site(&b, false)), 1);
    assert_eq!(rb.push(region(&a), site(&a, false)), 2);
    let (table, sites) = rb.finish(&typing());
    assert_eq!((table.len(), rb.len()), (3, 0));
    assert_eq!(sites, [site(&a, false), site(&b, false), site(&a, false)]);

    let plan = NativePlan {
        native: NativeSet::default(),
        template_native: Vec::new(),
        template_mixed: Vec::new(),
        regions: table,
        sites,
        fn_native: Vec::new(),
        init_mixing: false,
        action_mixing: Vec::new(),
        inv_modes: Vec::new(),
        aprop_modes: Vec::new(),
        program: None,
    };
    let mut cur = plan.cursor().unwrap();
    assert!(cur.has_at(&a) && cur.has(site(&b, false)) && !cur.has(site(&c, true)) && !cur.has_at(&c));
    let mark = cur.checkpoint();
    assert_eq!(cur.take(site(&a, false)), 0);
    assert_eq!(cur.finish("JIT").unwrap_err(), "the JIT code calls 1 of the 3 planned host regions");
    // Rollback restores popped regions to the front of their site queues.
    cur.rollback(mark);
    assert_eq!(cur.calls(), 0);
    assert_eq!(cur.take(site(&a, false)), 0);
    assert_eq!(cur.take(site(&b, false)), 1);
    assert_eq!(cur.take(site(&a, false)), 2);
    assert!(!cur.has_at(&a));
    assert_eq!(cur.calls(), 3);
    assert!(cur.finish_exact_order("C").is_ok());
    // Out-of-order consumption (region 2 before region 1) is accepted by site-scoped
    // `finish` (used by JIT, which emits loop headers before bodies) but rejected by
    // `finish_exact_order` (used by CGen).
    let mut out_of_order = plan.cursor().unwrap();
    assert_eq!(out_of_order.take(site(&a, false)), 0);
    assert_eq!(out_of_order.take(site(&a, false)), 2);
    assert_eq!(out_of_order.take(site(&b, false)), 1);
    assert!(out_of_order.finish("JIT").is_ok());
    assert_eq!(out_of_order.finish_exact_order("C").unwrap_err(), "the C code called planned host region 2 where region 1 was expected");
}

#[test]
fn pred_prefix_cutoff_is_recorded_and_enforced_by_both_backends() {
    let ty = typing();
    let boxed_bool = Expr::new(Ty::Bool, ExprKind::Convert(Expr::new(Ty::Val, ExprKind::Const(Value::Bool(true)))));
    let body = Expr::new(
        Ty::Bool,
        ExprKind::Let {
            temp: 0,
            value: Expr::new(Ty::Int, ExprKind::Const(Value::Int(1))),
            body: Expr::new(
                Ty::Bool,
                ExprKind::And(vec![
                    konst(true),
                    Expr::new(
                        Ty::Bool,
                        ExprKind::IntCmp(
                            CmpOp::Ge,
                            Expr::new(Ty::Int, ExprKind::Temp(0)),
                            Expr::new(Ty::Int, ExprKind::Const(Value::Int(0))),
                        ),
                    ),
                    boxed_bool,
                ]),
            ),
        },
    );
    let inv = PredFn { name: Arc::from("PrefixInv"), temps: vec![Ty::Int], body };
    let invs = vec![inv];
    let verified = crate::verify::Program::new(&ty, None, &[], &invs, &[]).expect("valid IR");
    let mut plan = build_plan(&verified, None, None);

    assert_eq!(
        plan.inv_modes,
        vec![PredMode::Prefix(PredPrefix { let_depth: 1, cutoff: PrefixCutoff::Leading(2) })],
        "planner must preserve LET depth and leading-operand cutoff"
    );
    assert!(crate::cgen::CGen::new(&verified).library(&plan, &[], &["PrefixInv".into()]).is_ok());
    #[cfg(feature = "jit")]
    assert!(crate::jit::library_with_plan(&verified, &plan, None, &[], &["PrefixInv".into()]).is_ok());

    // Tampering with the planned cutoff so backends cannot honor it must fail
    // emission in both CGen and JIT rather than silently emitting a different cutoff.
    for bad_mode in [PredMode::Prefix(PredPrefix { let_depth: 1, cutoff: PrefixCutoff::Leading(3) }), PredMode::Whole] {
        plan.inv_modes[0] = bad_mode;
        assert!(
            crate::cgen::CGen::new(&verified).library(&plan, &[], &["PrefixInv".into()]).is_err(),
            "CGen must fail when it cannot honor {bad_mode:?}"
        );
        #[cfg(feature = "jit")]
        assert!(
            crate::jit::library_with_plan(&verified, &plan, None, &[], &["PrefixInv".into()]).is_err(),
            "JIT must fail when it cannot honor {bad_mode:?}"
        );
    }
}

#[test]
fn plan_unrank_classifies_nested_fields_and_scratch_words() {
    let packed_pair = Shape::Tuple(Arc::from([Shape::Bool, Shape::Bool]));
    let zero_width = Shape::Int { lo: 0, hi: 0 };
    let word_bitset = tlx_layout::shape::set_shape(Shape::Int { lo: 0, hi: 3 }, 4);
    // Non-flat because `word_bitset` is a set (not scalar), while `packed_pair`
    // is a composite tuple packed into `FieldLoc::Bits` (needs 1 scratch word).
    let elem = Shape::Tuple(Arc::from([packed_pair, zero_width, word_bitset.clone(), Shape::Bool]));
    let ty = Typing::new(Arc::new(Layout::new(vec![elem.clone(), word_bitset])));

    let plan = plan_unrank(&ty, &elem).expect("rankable composite tuple");
    assert_eq!(plan.scratch_words, 1, "one packed composite bitfield requires one scratch word");
    assert!(plan.buf_words() >= 1);
    let UnrankKind::Nested(UnrankNode::Product(fields)) = plan.kind else {
        panic!("expected Nested(Product)");
    };
    // Reversed field order: Bool, word_bitset, zero_width, packed_pair.
    assert_eq!(fields.len(), 4);
    assert!(matches!(fields[0].target, UnrankFieldTarget::BitsDirect(_)));
    assert!(matches!(fields[1].target, UnrankFieldTarget::BitsDirect(_) | UnrankFieldTarget::Words { .. }));
    assert!(matches!(fields[3].target, UnrankFieldTarget::BitsScratch { .. }));
}
