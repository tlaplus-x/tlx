use super::*;
use tlx_layout::Shape;

#[test]
fn native_operand_classification_preserves_boxed_boundaries() {
    let boxed = Expr::new(Ty::Val, ExprKind::Const(Value::Int(1)));
    let int = Expr::new(Ty::Int, ExprKind::Const(Value::Int(1)));
    let condition = Expr::new(Ty::Bool, ExprKind::Const(Value::Bool(true)));
    let bin = |left, right| Expr::new(Ty::Int, ExprKind::IntBin(IntOp::Add, left, right));
    assert!(bin(boxed.clone(), int.clone()).has_boxed_operand());
    assert!(bin(int.clone(), boxed.clone()).has_boxed_operand());
    assert!(!bin(int.clone(), int.clone()).has_boxed_operand());
    for kind in [
        ExprKind::Let { temp: 0, value: boxed.clone(), body: int.clone() },
        ExprKind::If(condition.clone(), boxed.clone(), boxed.clone()),
        ExprKind::Eq(boxed.clone(), boxed.clone()),
        ExprKind::Convert(boxed.clone()),
        ExprKind::Enabled(Box::new(Stmt::Guard { cond: boxed.clone(), then: Box::new(Stmt::Stop) })),
        ExprKind::Fail("failure".into()),
        ExprKind::Temp(0),
    ] {
        assert!(!Expr::new(Ty::Val, kind).has_boxed_operand());
    }
    for kind in [
        ExprKind::ConstElems { elem: 0, words: Arc::from([0]), count: 1 },
        ExprKind::IntRange(int.clone(), int.clone()),
        ExprKind::Subsets { set: Expr::new(Ty::Enc(0), ExprKind::ConstWords(Arc::from([1]))), min_card: 0, max_card: u32::MAX },
    ] {
        let set = Expr::new(Ty::Val, kind);
        let quantifier = Expr::new(Ty::Bool, ExprKind::Exists { bind: 0, set, body: condition.clone() });
        assert!(!quantifier.has_boxed_operand());
    }
    let quantifier = Expr::new(Ty::Bool, ExprKind::Exists { bind: 0, set: boxed, body: condition });
    assert!(quantifier.has_boxed_operand());
}

#[test]
fn scalar_union_arm_uses_the_first_matching_representation() {
    let arms = [Shape::Bool, Shape::Int { lo: -2, hi: 3 }, Shape::Int { lo: 4, hi: 5 }];
    assert_eq!(crate::types::scalar_arm(&arms, Ty::Bool), Some((0, 0, 1)));
    assert_eq!(crate::types::scalar_arm(&arms, Ty::Int), Some((1, -2, 3)));
    assert_eq!(crate::types::scalar_arm(&arms, Ty::Val), None);
    assert_eq!(crate::types::scalar_arm(&arms, Ty::Enc(0)), None);
    assert_eq!(crate::types::scalar_arm(&[], Ty::Int), None);
}

#[test]
fn stmt_kind_names_match_every_variant() {
    use std::collections::HashSet;

    let b = || Expr::new(Ty::Bool, ExprKind::Const(Value::Bool(true)));
    let i = || Expr::new(Ty::Int, ExprKind::Const(Value::Int(0)));
    let stmts: Vec<(&'static str, Stmt)> = vec![
        ("Stop", Stmt::Stop),
        ("Emit", Stmt::Emit),
        ("Branches", Stmt::Branches(vec![])),
        ("Guard", Stmt::Guard { cond: b(), then: Box::new(Stmt::Emit) }),
        ("IfStmt", Stmt::If { cond: b(), then: Box::new(Stmt::Emit), els: Box::new(Stmt::Stop) }),
        ("Then", Stmt::Then { first: Box::new(Stmt::Emit), paths: vec![] }),
        ("LetStmt", Stmt::Let { temp: 0, value: i(), body: Box::new(Stmt::Emit) }),
        ("ForEach", Stmt::ForEach { bind: 0, set: b(), iter: IterMode::Bound, body: Box::new(Stmt::Emit) }),
        ("Assign", Stmt::Assign { var: 0, value: i(), body: Box::new(Stmt::Emit) }),
        ("Error", Stmt::Error("err".into())),
        ("Repeat", Stmt::Repeat { id: 0, bind: 0, set: b(), body: Box::new(Stmt::Count(0)), rest: Box::new(Stmt::Emit) }),
        ("Compose", Stmt::Compose { first: Box::new(Stmt::Emit), second: Box::new(Stmt::Emit), paths: vec![], count: false }),
        ("Count", Stmt::Count(0)),
    ];
    let mut stmt_names = HashSet::new();
    for (expected, stmt) in &stmts {
        assert_eq!(stmt.kind_name(), *expected);
        assert!(stmt_names.insert(stmt.kind_name()), "duplicate Stmt::kind_name {}", stmt.kind_name());
        let dbg_head = format!("{stmt:?}");
        let dbg_variant = dbg_head.split([' ', '(', '{']).next().unwrap();
        match stmt {
            Stmt::If { .. } => assert_eq!(stmt.kind_name(), "IfStmt"),
            Stmt::Let { .. } => assert_eq!(stmt.kind_name(), "LetStmt"),
            Stmt::Stop
            | Stmt::Emit
            | Stmt::Branches(_)
            | Stmt::Guard { .. }
            | Stmt::Then { .. }
            | Stmt::ForEach { .. }
            | Stmt::Assign { .. }
            | Stmt::Error(_)
            | Stmt::Repeat { .. }
            | Stmt::Compose { .. }
            | Stmt::Count(_) => assert_eq!(stmt.kind_name(), dbg_variant),
        }
    }
    assert_eq!(stmt_names.len(), 13);
}

fn sample_expr_kinds() -> Vec<ExprKind> {
    use tlx_sema::builtins::Builtin;
    use tlx_value::plan::Absent;
    use tlx_value::Sym;

    let b = || Expr::new(Ty::Bool, ExprKind::Const(Value::Bool(true)));
    let i = || Expr::new(Ty::Int, ExprKind::Const(Value::Int(0)));
    let loc = FieldLoc::Words(0);
    let slot = SlotLayout::Words(1);
    let idx_map = IndexMap::IntRange { lo: 0, n: 1 };
    let map_plan = MapPutPlan {
        absent: Absent::Unchanged,
        insert_witness: None,
        reject_when_empty: Arc::from([]),
        reject_when_canonical: Arc::from([]),
    };
    let sorted_plan = SortedMapPutPlan {
        absent: Absent::Unchanged,
        overwrite: false,
        insert_witness: None,
        reject_when_empty: false,
        reject_when_canonical: false,
    };
    vec![
        ExprKind::Const(Value::Bool(true)),
        ExprKind::ConstWords(Arc::from([0])),
        ExprKind::Var(0),
        ExprKind::NextVar(0),
        ExprKind::Temp(0),
        ExprKind::Not(b()),
        ExprKind::And(vec![]),
        ExprKind::Or(vec![]),
        ExprKind::BoolLut { mask: 0, inputs: Box::new([]) },
        ExprKind::If(b(), i(), i()),
        ExprKind::IntBin(IntOp::Add, i(), i()),
        ExprKind::IntCmp(CmpOp::Lt, i(), i()),
        ExprKind::Neg(i()),
        ExprKind::Eq(i(), i()),
        ExprKind::Convert(i()),
        ExprKind::Exists { bind: 0, set: b(), body: b() },
        ExprKind::Forall { bind: 0, set: b(), body: b() },
        ExprKind::Choose { bind: 0, set: b(), body: b() },
        ExprKind::Let { temp: 0, value: i(), body: i() },
        ExprKind::Apply(i(), i()),
        ExprKind::ValField(i(), Sym::new("f")),
        ExprKind::Slice { base: i(), loc },
        ExprKind::Index { base: i(), arg: i(), map: idx_map.clone(), slot },
        ExprKind::ExceptAt { base: i(), loc, value: i() },
        ExprKind::ExceptIndex { base: i(), arg: i(), map: idx_map, slot, value: i() },
        ExprKind::BitMember { set: i(), rank: i() },
        ExprKind::BitSetOp(SetOp::Union, i(), i()),
        ExprKind::BitCard(i()),
        ExprKind::Rank(i()),
        ExprKind::Concat(vec![]),
        ExprKind::Pack { locs: Arc::from([]), parts: vec![] },
        ExprKind::BitSet(vec![]),
        ExprKind::SeqLen(i()),
        ExprKind::SeqIndex { base: i(), arg: i(), slot },
        ExprKind::SeqTail { base: i(), slot },
        ExprKind::SeqAppend { base: i(), value: i(), slot, max_len: 1 },
        ExprKind::SeqSub { base: i(), lo: i(), hi: i(), slot },
        ExprKind::SortedOp { op: SetOp::Union, a: i(), b: i(), elem_words: 1, max_card: 1 },
        ExprKind::SeqFilter { bind: 0, seq: i(), pred: b(), slot },
        ExprKind::SeqConcat { a: i(), b: i(), slot, max_len: 1 },
        ExprKind::UnionField { base: i(), locs: Arc::from([]) },
        ExprKind::UnionFieldInt { base: i(), entries: Arc::from([]) },
        ExprKind::OrderedSet { set: i(), plan: Arc::from([]) },
        ExprKind::ConstElems { elem: 0, words: Arc::from([]), count: 0 },
        ExprKind::IntRange(i(), i()),
        ExprKind::Subsets { set: i(), min_card: 0, max_card: 0 },
        ExprKind::Fail("f".into()),
        ExprKind::Filter { bind: 0, set: i(), pred: b() },
        ExprKind::MapSet { bind: 0, set: i(), elem: i(), cond: None },
        ExprKind::Collect { bind: 0, set: i(), elem: i() },
        ExprKind::Fold { product: false, bind: 0, set: i(), body: i() },
        ExprKind::IterFold { acc: 0, init: i(), bind: 1, set: i(), body: i() },
        ExprKind::UnionFold { bind: 0, set: i(), body: i() },
        ExprKind::RankFlat { x: i(), radices: Arc::from([]) },
        ExprKind::Recode { x: i(), arm_base: Arc::from([]), table: Arc::from([]), words: 1 },
        ExprKind::RankUnion { x: i(), arms: Arc::from([]) },
        ExprKind::Lookup { x: i(), table: Arc::from([]) },
        ExprKind::SortedMember { set: i(), elem: i(), elem_words: 1 },
        ExprKind::SortedInsert { set: i(), elem: i(), elem_words: 1, max_card: 1 },
        ExprKind::MapGet { base: i(), rank: i() },
        ExprKind::MapPut { base: i(), rank: i(), value: i(), plan: map_plan },
        ExprKind::MapBuild { bind: 0, set: i(), rank: i(), value: i(), witness: None },
        ExprKind::MapMerge(i(), i()),
        ExprKind::MapDel { base: i(), rank: i(), witness: None },
        ExprKind::SortedMapGet { base: i(), key: i() },
        ExprKind::SortedMapMember { base: i(), key: i() },
        ExprKind::SortedMapPut { base: i(), key: i(), value: i(), plan: sorted_plan },
        ExprKind::SortedMapDel { base: i(), key: i(), witness: None },
        ExprKind::SortedMapBuild { bind: 0, set: i(), key: i(), value: i(), witness: None },
        ExprKind::SortedMapMerge(i(), i()),
        ExprKind::SortedMapDom(i()),
        ExprKind::SortedMapKeys { map: i(), plan: None },
        ExprKind::Enabled(Box::new(Stmt::Emit)),
        ExprKind::Tuple(vec![]),
        ExprKind::Call { func: 0, args: vec![] },
        ExprKind::RefOp { op: RefOp::Domain, args: vec![] },
        ExprKind::RefElems(i()),
        ExprKind::ValOp { op: Builtin::Cup, args: vec![] },
        ExprKind::Interp {
            expr: hir::Expr::new(hir::ExprKind::Bool(true), hir::Span::default()),
            binds: vec![],
            deferred: vec![],
            env: Env::default(),
        },
    ]
}

#[test]
fn expr_kind_names_match_every_variant() {
    use std::collections::HashSet;

    let exprs = sample_expr_kinds();
    let mut expr_names = HashSet::new();
    for kind in &exprs {
        let dbg_head = format!("{kind:?}");
        let dbg_variant = dbg_head.split([' ', '(', '{']).next().unwrap();
        assert_eq!(kind.kind_name(), dbg_variant, "ExprKind::kind_name mismatch for {dbg_variant}");
        assert!(expr_names.insert(kind.kind_name()), "duplicate ExprKind::kind_name {}", kind.kind_name());
        // Exhaustive match so adding an ExprKind variant without updating `sample_expr_kinds` fails compilation.
        match kind {
            ExprKind::Const(_)
            | ExprKind::ConstWords(_)
            | ExprKind::Var(_)
            | ExprKind::NextVar(_)
            | ExprKind::Temp(_)
            | ExprKind::Not(_)
            | ExprKind::And(_)
            | ExprKind::Or(_)
            | ExprKind::BoolLut { .. }
            | ExprKind::If(..)
            | ExprKind::IntBin(..)
            | ExprKind::IntCmp(..)
            | ExprKind::Neg(_)
            | ExprKind::Eq(..)
            | ExprKind::Convert(_)
            | ExprKind::Exists { .. }
            | ExprKind::Forall { .. }
            | ExprKind::Choose { .. }
            | ExprKind::Let { .. }
            | ExprKind::Apply(..)
            | ExprKind::ValField(..)
            | ExprKind::Slice { .. }
            | ExprKind::Index { .. }
            | ExprKind::ExceptAt { .. }
            | ExprKind::ExceptIndex { .. }
            | ExprKind::BitMember { .. }
            | ExprKind::BitSetOp(..)
            | ExprKind::BitCard(_)
            | ExprKind::Rank(_)
            | ExprKind::Concat(_)
            | ExprKind::Pack { .. }
            | ExprKind::BitSet(_)
            | ExprKind::SeqLen(_)
            | ExprKind::SeqIndex { .. }
            | ExprKind::SeqTail { .. }
            | ExprKind::SeqAppend { .. }
            | ExprKind::SeqSub { .. }
            | ExprKind::SortedOp { .. }
            | ExprKind::SeqFilter { .. }
            | ExprKind::SeqConcat { .. }
            | ExprKind::UnionField { .. }
            | ExprKind::UnionFieldInt { .. }
            | ExprKind::OrderedSet { .. }
            | ExprKind::ConstElems { .. }
            | ExprKind::IntRange(..)
            | ExprKind::Subsets { .. }
            | ExprKind::Fail(_)
            | ExprKind::Filter { .. }
            | ExprKind::MapSet { .. }
            | ExprKind::Collect { .. }
            | ExprKind::Fold { .. }
            | ExprKind::IterFold { .. }
            | ExprKind::UnionFold { .. }
            | ExprKind::RankFlat { .. }
            | ExprKind::Recode { .. }
            | ExprKind::RankUnion { .. }
            | ExprKind::Lookup { .. }
            | ExprKind::SortedMember { .. }
            | ExprKind::SortedInsert { .. }
            | ExprKind::MapGet { .. }
            | ExprKind::MapPut { .. }
            | ExprKind::MapBuild { .. }
            | ExprKind::MapMerge(..)
            | ExprKind::MapDel { .. }
            | ExprKind::SortedMapGet { .. }
            | ExprKind::SortedMapMember { .. }
            | ExprKind::SortedMapPut { .. }
            | ExprKind::SortedMapDel { .. }
            | ExprKind::SortedMapBuild { .. }
            | ExprKind::SortedMapMerge(..)
            | ExprKind::SortedMapDom(_)
            | ExprKind::SortedMapKeys { .. }
            | ExprKind::Enabled(_)
            | ExprKind::Tuple(_)
            | ExprKind::Call { .. }
            | ExprKind::RefOp { .. }
            | ExprKind::RefElems(_)
            | ExprKind::ValOp { .. }
            | ExprKind::Interp { .. } => {}
        }
    }
    assert_eq!(expr_names.len(), 79);
}

#[test]
fn for_each_scoped_child_reports_exact_binders_for_every_binder_variant() {
    let sentinel = |id: u32| Expr::new(Ty::Int, ExprKind::Temp(id));
    let collect = |e: &Expr| -> Vec<(u32, Vec<Temp>)> {
        let mut out = Vec::new();
        e.for_each_scoped_child(&mut |child, bound| {
            let ExprKind::Temp(id) = *child.kind else { panic!("expected temp sentinel") };
            out.push((id, bound.to_vec()));
        });
        out
    };
    let collect_mut = |e: &mut Expr| -> Vec<(u32, Vec<Temp>)> {
        let mut out = Vec::new();
        e.for_each_scoped_child_mut(&mut |child, bound| {
            let ExprKind::Temp(id) = *child.kind else { panic!("expected temp sentinel") };
            out.push((id, bound.to_vec()));
        });
        out
    };

    let cases: Vec<(&str, Expr, Vec<(u32, Vec<Temp>)>)> = vec![
        ("Let", Expr::new(Ty::Int, ExprKind::Let { temp: 7, value: sentinel(1), body: sentinel(2) }), vec![(1, vec![]), (2, vec![7])]),
        ("Exists", Expr::new(Ty::Bool, ExprKind::Exists { bind: 7, set: sentinel(1), body: sentinel(2) }), vec![(1, vec![]), (2, vec![7])]),
        ("Forall", Expr::new(Ty::Bool, ExprKind::Forall { bind: 7, set: sentinel(1), body: sentinel(2) }), vec![(1, vec![]), (2, vec![7])]),
        ("Choose", Expr::new(Ty::Int, ExprKind::Choose { bind: 7, set: sentinel(1), body: sentinel(2) }), vec![(1, vec![]), (2, vec![7])]),
        ("Filter", Expr::new(Ty::Int, ExprKind::Filter { bind: 7, set: sentinel(1), pred: sentinel(2) }), vec![(1, vec![]), (2, vec![7])]),
        (
            "SeqFilter",
            Expr::new(Ty::Int, ExprKind::SeqFilter { bind: 7, seq: sentinel(1), pred: sentinel(2), slot: SlotLayout::Words(1) }),
            vec![(1, vec![]), (2, vec![7])],
        ),
        (
            "Collect",
            Expr::new(Ty::Int, ExprKind::Collect { bind: 7, set: sentinel(1), elem: sentinel(2) }),
            vec![(1, vec![]), (2, vec![7])],
        ),
        (
            "Fold",
            Expr::new(Ty::Int, ExprKind::Fold { product: false, bind: 7, set: sentinel(1), body: sentinel(2) }),
            vec![(1, vec![]), (2, vec![7])],
        ),
        (
            "UnionFold",
            Expr::new(Ty::Int, ExprKind::UnionFold { bind: 7, set: sentinel(1), body: sentinel(2) }),
            vec![(1, vec![]), (2, vec![7])],
        ),
        (
            "IterFold",
            Expr::new(Ty::Int, ExprKind::IterFold { acc: 8, init: sentinel(1), bind: 7, set: sentinel(2), body: sentinel(3) }),
            vec![(1, vec![]), (2, vec![]), (3, vec![8, 7])],
        ),
        (
            "MapSet(no cond)",
            Expr::new(Ty::Int, ExprKind::MapSet { bind: 7, set: sentinel(1), elem: sentinel(2), cond: None }),
            vec![(1, vec![]), (2, vec![7])],
        ),
        (
            "MapSet(cond)",
            Expr::new(Ty::Int, ExprKind::MapSet { bind: 7, set: sentinel(1), elem: sentinel(3), cond: Some(sentinel(2)) }),
            vec![(1, vec![]), (2, vec![7]), (3, vec![7])],
        ),
        (
            "MapBuild",
            Expr::new(Ty::Int, ExprKind::MapBuild { bind: 7, set: sentinel(1), rank: sentinel(2), value: sentinel(3), witness: None }),
            vec![(1, vec![]), (2, vec![7]), (3, vec![7])],
        ),
        (
            "SortedMapBuild",
            Expr::new(Ty::Int, ExprKind::SortedMapBuild { bind: 7, set: sentinel(1), key: sentinel(2), value: sentinel(3), witness: None }),
            vec![(1, vec![]), (2, vec![7]), (3, vec![7])],
        ),
        (
            "Enabled(Let+ForEach+Repeat)",
            Expr::new(
                Ty::Bool,
                ExprKind::Enabled(Box::new(Stmt::Let {
                    temp: 10,
                    value: sentinel(1),
                    body: Box::new(Stmt::ForEach {
                        bind: 11,
                        set: sentinel(2),
                        iter: IterMode::Bound,
                        body: Box::new(Stmt::Repeat {
                            id: 0,
                            bind: 12,
                            set: sentinel(3),
                            body: Box::new(Stmt::Guard { cond: sentinel(4), then: Box::new(Stmt::Count(0)) }),
                            rest: Box::new(Stmt::Guard { cond: sentinel(5), then: Box::new(Stmt::Emit) }),
                        }),
                    }),
                })),
            ),
            vec![(1, vec![]), (2, vec![10]), (3, vec![10, 11]), (4, vec![10, 11, 12]), (5, vec![10, 11])],
        ),
    ];

    for (name, mut expr, expected) in cases {
        assert_eq!(collect(&expr), expected, "for_each_scoped_child mismatch on {name}");
        assert_eq!(collect_mut(&mut expr), expected, "for_each_scoped_child_mut mismatch on {name}");
    }
}

#[test]
fn same_structural_pairs_binders_and_checks_binder_metadata() {
    let t = |id: u32| Expr::new(Ty::Int, ExprKind::Temp(id));
    let pair_eq = |a: &Expr, b: &Expr, expected_binds: &[(Temp, Temp)]| -> Option<bool> {
        let mut seen = Vec::new();
        let res = crate::ir::eq::same_structural(a, b, |x, y, binds| {
            seen.push((x.clone(), y.clone(), binds.to_vec()));
            true
        });
        if res == Some(true) {
            let last_binds = seen.last().map(|(_, _, b)| b.as_slice()).unwrap_or(&[]);
            assert_eq!(last_binds, expected_binds);
        }
        res
    };

    // IterFold pairs (acc1, acc2) then (bind1, bind2), keeping init and set outside.
    let if1 = Expr::new(Ty::Int, ExprKind::IterFold { acc: 1, init: t(0), bind: 2, set: t(3), body: t(2) });
    let if2 = Expr::new(Ty::Int, ExprKind::IterFold { acc: 10, init: t(0), bind: 20, set: t(3), body: t(20) });
    assert_eq!(pair_eq(&if1, &if2, &[(1, 10), (2, 20)]), Some(true));

    // MapSet with cond vs without cond must compare false.
    let ms_cond = Expr::new(Ty::Int, ExprKind::MapSet { bind: 1, set: t(0), elem: t(1), cond: Some(t(2)) });
    let ms_none = Expr::new(Ty::Int, ExprKind::MapSet { bind: 2, set: t(0), elem: t(2), cond: None });
    assert_eq!(crate::ir::eq::same_structural(&ms_cond, &ms_none, |_, _, _| true), Some(false));
    assert_eq!(pair_eq(&ms_cond, &ms_cond, &[(1, 1)]), Some(true));

    // Metadata mismatches on Fold, SeqFilter, MapBuild, SortedMapBuild.
    let fold_sum = Expr::new(Ty::Int, ExprKind::Fold { product: false, bind: 1, set: t(0), body: t(1) });
    let fold_prod = Expr::new(Ty::Int, ExprKind::Fold { product: true, bind: 1, set: t(0), body: t(1) });
    assert_eq!(crate::ir::eq::same_structural(&fold_sum, &fold_prod, |_, _, _| true), Some(false));

    let sf1 = Expr::new(Ty::Int, ExprKind::SeqFilter { bind: 1, seq: t(0), pred: t(1), slot: SlotLayout::Words(1) });
    let sf2 = Expr::new(Ty::Int, ExprKind::SeqFilter { bind: 1, seq: t(0), pred: t(1), slot: SlotLayout::Words(2) });
    assert_eq!(crate::ir::eq::same_structural(&sf1, &sf2, |_, _, _| true), Some(false));

    let mb1 = Expr::new(Ty::Int, ExprKind::MapBuild { bind: 1, set: t(0), rank: t(1), value: t(1), witness: Some(0) });
    let mb2 = Expr::new(Ty::Int, ExprKind::MapBuild { bind: 2, set: t(0), rank: t(2), value: t(2), witness: Some(1) });
    assert_eq!(crate::ir::eq::same_structural(&mb1, &mb2, |_, _, _| true), Some(false));
    assert_eq!(pair_eq(&mb1, &mb1, &[(1, 1)]), Some(true));
}
