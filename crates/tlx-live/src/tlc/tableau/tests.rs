use super::*;

#[test]
fn check_trie_preserves_order_and_rejects_limit_overflow_cleanly() {
    let guarded = F::Even(Box::new(F::And(vec![
        F::All(Box::new(F::Lit { action: false, atom: 0, pos: true })),
        F::All(Box::new(F::Lit { action: false, atom: 1, pos: false })),
    ])));
    let g_row: [&F; 1] = [&guarded];

    let mut trie_builder = TrieBuilder::new();
    let mut actions = Vec::new();
    let mut seen_actions = FxSet::default();
    let mut action_sink = ActionCheckSink::new(&mut actions, &mut seen_actions);
    let mut budget = CheckBudget::default();
    collect_row_checks(&g_row, &mut trie_builder, &mut action_sink, &mut budget).unwrap();
    let trie = trie_builder.finish();
    assert_eq!(trie.len(), 2);
    assert!(actions.is_empty());

    // When atom 0 is false, atom 1 is short-circuited.
    let mut seen = Vec::new();
    trie.eval(|atom, pos| -> Result<bool, ()> {
        seen.push((atom, pos));
        Ok(false)
    })
    .unwrap();
    assert_eq!(seen, vec![(0, true)]);

    // When atom 0 is true, atom 1 is evaluated next.
    seen.clear();
    trie.eval(|atom, pos| -> Result<bool, ()> {
        seen.push((atom, pos));
        Ok(atom == 0)
    })
    .unwrap();
    assert_eq!(seen, vec![(0, true), (1, false)]);

    // Exceeding node, step, or byte-storage limits returns `Err(LiveLimitError)`
    // cleanly before cloning or retaining unbounded particles.
    let mut tiny_nodes = TrieBuilder::with_limit(1);
    let mut budget_ok = CheckBudget::default();
    let (mut a1, mut s1) = (Vec::new(), FxSet::default());
    assert_eq!(
        collect_row_checks(&g_row, &mut tiny_nodes, &mut ActionCheckSink::new(&mut a1, &mut s1), &mut budget_ok),
        Err(LiveLimitError)
    );

    let mut ok_nodes = TrieBuilder::new();
    let mut zero_steps = CheckBudget { steps_left: 0, ..CheckBudget::default() };
    let (mut a2, mut s2) = (Vec::new(), FxSet::default());
    assert_eq!(
        collect_row_checks(&g_row, &mut ok_nodes, &mut ActionCheckSink::new(&mut a2, &mut s2), &mut zero_steps),
        Err(LiveLimitError)
    );

    let mut ar = Arena::default();
    let root = ar.binary_conj_row(&g_row);
    let prepared = ar.prepare(root);
    let mut tiny_bytes = CheckBudget { row_bytes_left: 16, ..CheckBudget::default() };
    let (mut a3, mut s3) = (Vec::new(), FxSet::default());
    assert_eq!(
        prepared.collect_checks_under(
            root,
            CheckMode::AllReachable,
            NO_ID,
            &[],
            &[],
            &mut TrieBuilder::new(),
            Some(&mut ActionCheckSink::new(&mut a3, &mut s3)),
            &mut tiny_bytes
        ),
        Err(LiveLimitError)
    );
}

#[test]
#[cfg_attr(miri, ignore)]
fn wide_irreducible_or_hits_byte_budget_cleanly() {
    // Exhausts the 64 MiB row budget by design, so Miri's interpreter would
    // spend tens of minutes emulating the rejected exploration; the
    // budget-refusal path stays covered under Miri by the small
    // `empty_path_probe`, `check_trie`, and `action_check_sink` cases.
    // 4,096 `[]S_i` + 18 `(P_j \/ Q_j)` under one outer `<>`: disjunctions
    // have no empty-check path so component factoring cannot apply, and 2^18
    // wide leaves would require >12 GiB without pre-allocation byte
    // accounting. Must fail fast with `LiveLimitError`.
    let mut conj = Vec::with_capacity(4096 + 18);
    for i in 0..4096u32 {
        conj.push(F::All(Box::new(F::Lit { action: false, atom: i, pos: true })));
    }
    for j in 0..18u32 {
        let p = F::Lit { action: false, atom: 10_000 + 2 * j, pos: true };
        let q = F::Lit { action: false, atom: 10_000 + 2 * j + 1, pos: true };
        conj.push(F::Or(vec![p, q]));
    }
    let f = F::Even(Box::new(F::And(conj)));
    let row: [&F; 1] = [&f];
    let mut trie = TrieBuilder::new();
    let (mut actions, mut seen_actions) = (Vec::new(), FxSet::default());
    let mut budget = CheckBudget::default();
    assert_eq!(
        collect_row_checks(&row, &mut trie, &mut ActionCheckSink::new(&mut actions, &mut seen_actions), &mut budget),
        Err(LiveLimitError)
    );
}

#[test]
fn empty_path_probe_respects_byte_budget_during_expansion_and_indexing() {
    // Wide conjunction of `<>p_i` under `[]` has a non-trivial alpha
    // expansion and empty-path cycle (`Next(<>p_i)`).
    let conj: Vec<F> = (0..64u32).map(|i| F::Even(Box::new(F::Lit { action: false, atom: i, pos: true }))).collect();
    let f = F::All(Box::new(F::And(conj)));
    let mut ar = Arena::default();
    let root = ar.binary(&f);
    let prepared = ar.prepare(root);

    // 1. Admits the initial 1-term seed, but exhausts budget during alpha
    //    expansion / beta cloning before returning from `empty_closure`.
    let seed_only = par_set_bytes(1, prepared.num_ids());
    let mut exp_budget = CheckBudget { row_bytes_left: seed_only + 8, ..CheckBudget::default() };
    assert_eq!(prepared.has_empty_path(root, false, &mut exp_budget), Err(LiveLimitError));

    // 2. Measure the exact bytes consumed by `empty_closure(&[root])` so
    //    `need_cycle = false` succeeds while `need_cycle = true` fails
    //    cleanly when charging retained `index` keys before cloning.
    let mut measure = CheckBudget::default();
    let before = measure.row_bytes_left;
    assert_eq!(prepared.has_empty_path(root, false, &mut measure), Ok(true));
    let closure_bytes = before - measure.row_bytes_left;
    let mut idx_budget = CheckBudget { row_bytes_left: closure_bytes, ..CheckBudget::default() };
    assert_eq!(prepared.has_empty_path(root, false, &mut idx_budget), Ok(true));
    let mut idx_budget = CheckBudget { row_bytes_left: closure_bytes, ..CheckBudget::default() };
    assert_eq!(prepared.has_empty_path(root, true, &mut idx_budget), Err(LiveLimitError));
}

#[test]
fn par_bits_covers_inline1_inline2_and_heap_widths() {
    for num_ids in [1usize, 64, 65, 128, 129, 300] {
        let mut bits = ParBits::empty(num_ids);
        assert!(bits.insert(0));
        assert!(!bits.insert(0));
        assert!(bits.contains(0));
        let last = (num_ids - 1) as Id;
        if last > 0 {
            assert!(!bits.contains(last));
            assert!(bits.insert(last));
            assert!(bits.contains(last));
        }
    }
}

#[test]
fn action_check_sink_bounds_cumulative_retained_storage_across_rows_and_skips_duplicates() {
    // Two distinct tableau rows sharing one state prefix `(0, true)` and each
    // emitting one guarded negative action literal (with a boxed `Not` child).
    let row_f1 = F::And(vec![F::Lit { action: false, atom: 0, pos: true }, F::Lit { action: true, atom: 0, pos: false }]);
    let row_f2 = F::And(vec![F::Lit { action: false, atom: 0, pos: true }, F::Lit { action: true, atom: 1, pos: false }]);
    let row1: [&F; 1] = [&row_f1];
    let row2: [&F; 1] = [&row_f2];

    let expr1 = CheckExpr::And(vec![CheckExpr::State(0), CheckExpr::Not(Box::new(CheckExpr::Action(0)))]);
    let expr2 = CheckExpr::And(vec![CheckExpr::State(0), CheckExpr::Not(Box::new(CheckExpr::Action(1)))]);
    let node_size = std::mem::size_of::<CheckExpr>();
    // Outer `And` + 2-slot `Vec` + 1 boxed `Action` under `Not` = 4 nodes per copy.
    assert_eq!(expr1.retained_bytes(), 4 * node_size);
    let one_expr_cost = expr1.retained_bytes() * 2;

    // 1. One byte short of two deep copies rejects row 1 before retaining it.
    let (mut actions_short, mut seen_short) = (Vec::new(), FxSet::default());
    let mut sink_short = ActionCheckSink::with_limit(&mut actions_short, &mut seen_short, one_expr_cost - 1);
    assert_eq!(collect_row_checks(&row1, &mut TrieBuilder::new(), &mut sink_short, &mut CheckBudget::default()), Err(LiveLimitError));
    assert!(actions_short.is_empty());

    // 2. Each distinct row fits individually under `one_expr_cost`.
    let (mut actions_r2, mut seen_r2) = (Vec::new(), FxSet::default());
    let mut sink_r2 = ActionCheckSink::with_limit(&mut actions_r2, &mut seen_r2, one_expr_cost);
    collect_row_checks(&row2, &mut TrieBuilder::new(), &mut sink_r2, &mut CheckBudget::default()).unwrap();
    assert_eq!(actions_r2, vec![expr2]);

    // 3. On one shared sink across rows: row 1 fits, a duplicate of row 1 costs
    //    nothing even with 0 bytes left, and distinct row 2 fails cleanly even
    //    though `collect_row_checks` resets `CheckBudget::row_bytes_left` and
    //    the state trie only has 1 shared prefix node.
    let mut trie = TrieBuilder::new();
    let (mut actions, mut seen) = (Vec::new(), FxSet::default());
    let mut sink = ActionCheckSink::with_limit(&mut actions, &mut seen, one_expr_cost);
    let mut budget = CheckBudget::default();
    collect_row_checks(&row1, &mut trie, &mut sink, &mut budget).unwrap();
    collect_row_checks(&row1, &mut trie, &mut sink, &mut budget).unwrap();
    assert_eq!(collect_row_checks(&row2, &mut trie, &mut sink, &mut budget), Err(LiveLimitError));
    assert_eq!(trie.finish().len(), 1);
    assert_eq!(actions, vec![expr1]);
}
