use std::sync::RwLock;

use tlx_layout::dynval;
use tlx_value::{intern, Sym, Value};

/// Serializes `checked_raw_handle_rejects_unwritten_slot_in_allocated_segment`
/// (which probes `intern::len()`) against sibling tests that intern symbols.
static SYM_LOCK: RwLock<()> = RwLock::new(());

fn catch<T>(f: impl FnOnce() -> T) -> std::thread::Result<T> {
    std::panic::catch_unwind(std::panic::AssertUnwindSafe(f))
}

#[test]
fn checked_store_handles_reject_noncanonical_booleans() {
    let s = tlx_layout::store::Store::new(usize::MAX);
    assert!(!s.is_valid(19));
    assert!(s.try_thaw(19).is_none());
}

#[test]
fn checked_store_raw_boundary() {
    let _sym = SYM_LOCK.read().unwrap_or_else(|e| e.into_inner());
    use tlx_layout::store::{cmp_tlc, eq_tlc, RefOpError, Store};
    let s = Store::new(usize::MAX);
    let other = Store::new(usize::MAX);
    let foreign = other.freeze(&Value::tuple(vec![Value::Int(1)])).unwrap();
    let record = s.freeze(&Value::record(vec![(Sym::new("raw-field"), Value::Int(2))])).unwrap();
    let tuple = s.freeze(&Value::tuple(vec![Value::Int(1)])).unwrap();
    // Only checked APIs see these words. In particular, never pass them
    // to an unsafe decoder or construct an invalid Sym to test publication.
    for bad in [19, 0, 6, 7, 5, u64::MAX, (u32::MAX as u64) << 3 | 1, (u32::MAX as u64) << 3 | 2, (1u64 << 40) | 1, foreign] {
        assert!(!s.is_valid(bad));
        assert!(s.try_thaw(bad).is_none());
        assert!(catch(|| s.thaw(bad)).is_err());
        assert!(catch(|| s.digest(bad)).is_err());
        if bad != 0 {
            assert!(catch(|| s.thaw_slot(bad)).is_err());
        }
        assert_eq!(s.select(record, bad), Err(RefOpError::Eval));
        assert_eq!(s.single(bad, 4), Err(RefOpError::Eval));
        assert_eq!(s.tuple(&[bad]), Err(RefOpError::Eval));
        assert_eq!(s.record(&[(Sym::new("raw-field"), bad)]), Err(RefOpError::Eval));
        assert_eq!(s.set_at(tuple, 0, bad), Err(RefOpError::Eval));
        assert_eq!(s.append(tuple, bad), Err(RefOpError::Eval));
        assert_eq!(s.len(bad), Err(RefOpError::Eval));
        assert_eq!(s.member(bad, s.domain(tuple).unwrap()), Err(RefOpError::Eval));
        assert_eq!(eq_tlc(&s, bad, bad), Err(RefOpError::Eval));
        assert_eq!(cmp_tlc(&s, bad, bad), Err(RefOpError::Eval));
    }
    assert_eq!(s.thaw_slot(0), Value::Bool(false));
}

#[test]
fn checked_store_round_trip_and_publication() {
    let _sym = SYM_LOCK.read().unwrap_or_else(|e| e.into_inner());
    let s = tlx_layout::store::Store::new(usize::MAX);
    for v in [
        Value::str("store-raw-string"),
        Value::ModelValue(Sym::new("store_raw_model")),
        Value::Bool(false),
        Value::Bool(true),
        Value::Int(i64::MIN),
        Value::Int(i64::MAX),
        Value::Int(-42),
        Value::tuple(vec![Value::str("store-child"), Value::Int(3)]),
        Value::record(vec![(Sym::new("store-field"), Value::Int(7))]),
        Value::fcn_rcd_from_pairs(vec![(Value::str("store-field"), Value::Int(7))]).unwrap(),
        Value::set_from(vec![Value::Int(1), Value::Int(2)]).unwrap(),
        Value::Interval(1, 3),
    ] {
        let h = s.freeze(&v).unwrap();
        assert!(s.is_valid(h));
        assert_eq!(s.try_thaw(h), Some(v.clone()));
        assert_eq!(s.thaw_slot(h), v);
        assert_eq!(s.digest(h), tlx_layout::store::digest_of_value(&v).unwrap());
        let s = s.clone();
        std::thread::spawn(move || assert_eq!(s.thaw(h), v)).join().unwrap();
    }
    let first = tlx_value::intern::len() as u32;
    std::thread::scope(|scope| {
        scope.spawn(|| {
            for i in 0..32 {
                Sym::new(&format!("store-publish-{i}"));
            }
        });
        for id in first..first + 32 {
            if let Some(Value::Str(sym)) = s.try_thaw((id as u64) << 3 | 1) {
                assert!(!sym.as_str().is_empty());
            }
        }
    });
}

#[test]
fn checked_raw_handles_reject_invalid_symbols_and_tags() {
    let _sym = SYM_LOCK.read().unwrap_or_else(|e| e.into_inner());
    Sym::new("raw-handle-live");
    let invalid_id = u32::MAX as u64;
    for h in [0, (invalid_id << 3) | 1, (invalid_id << 3) | 2, u64::MAX, 5, 6, 7, 19] {
        assert!(dynval::try_lookup(h).is_none(), "accepted invalid handle {h}");
    }
}

#[test]
fn checked_raw_handles_round_trip() {
    let _sym = SYM_LOCK.read().unwrap_or_else(|e| e.into_inner());
    for v in [
        Value::str("raw-handle-string"),
        Value::ModelValue(Sym::new("raw_handle_model")),
        Value::Bool(false),
        Value::Bool(true),
        Value::Int(i64::MIN),
        Value::Int(i64::MAX),
        Value::Int(-42),
        Value::tuple(vec![Value::Int(3)]),
    ] {
        assert_eq!(dynval::try_lookup(dynval::intern(&v)), Some(v));
    }
}

#[test]
fn checked_layouts_reject_nested_invalid_handles() {
    let _sym = SYM_LOCK.read().unwrap_or_else(|e| e.into_inner());
    use tlx_layout::{FcnWitness, Layout, LayoutNode, Shape};
    let bad = (u32::MAX as u64) << 3 | 1;
    let cases = [
        (Shape::Dyn, vec![bad]),
        (Shape::Tuple(vec![Shape::Dyn].into()), vec![bad]),
        (Shape::Record(vec![(Sym::new("field"), Shape::Dyn)].into()), vec![bad]),
        (
            Shape::Fcn {
                dom: vec![Value::Bool(false)].into(),
                range: Box::new(Shape::Dyn),
                witness: FcnWitness::Enumerated,
                key_variants: std::sync::Arc::from([]),
            },
            vec![bad],
        ),
        (Shape::Seq { elem: Box::new(Shape::Dyn), max_len: 2 }, vec![1, bad, 0]),
        (Shape::Set { elem: Box::new(Shape::Dyn), max_card: 2, witness: tlx_layout::SetWitness::Enumerated }, vec![1, bad, 0]),
        (
            Shape::Map { key: Box::new(Shape::Bool), range: Box::new(Shape::Dyn), max_card: 2, witness: FcnWitness::Enumerated },
            vec![1, bad, 0],
        ),
        (
            Shape::Map {
                key: Box::new(Shape::Int { lo: 0, hi: 10_000 }),
                range: Box::new(Shape::Dyn),
                max_card: 2,
                witness: FcnWitness::Enumerated,
            },
            vec![1, 0, bad, 0, 0],
        ),
        (Shape::Union(vec![Shape::Dyn].into()), vec![0, bad]),
    ];
    for (shape, words) in cases {
        let node = LayoutNode::new(&shape);
        assert!(node.validate_words(&words).is_err());
        assert!(catch(|| node.decode(&words)).is_err());
        assert!(catch(|| tlx_layout::layout::decode(&shape, &words)).is_err());
        let layout = Layout::new(vec![shape]);
        assert!(layout.validate_words(&words).is_err());
        assert!(catch(|| layout.decode_state(&words)).is_err());
    }
    // Inactive slots are padding, not handles (empty sequences and maps).
    let seq = LayoutNode::new(&Shape::Seq { elem: Box::new(Shape::Dyn), max_len: 1 });
    assert_eq!(seq.decode(&[0, bad]), Value::tuple(vec![]));
    let map = LayoutNode::new(&Shape::Map {
        key: Box::new(Shape::Bool),
        range: Box::new(Shape::Dyn),
        max_card: 2,
        witness: FcnWitness::Enumerated,
    });
    assert!(map.validate_words(&[0, bad, bad]).is_ok());
    // Sorted maps reject out-of-bounds length, unsorted/duplicate keys, and invalid handles.
    let smap = LayoutNode::new(&Shape::Map {
        key: Box::new(Shape::Int { lo: 0, hi: 10_000 }),
        range: Box::new(Shape::Int { lo: 0, hi: 10 }),
        max_card: 2,
        witness: FcnWitness::Enumerated,
    });
    assert!(smap.validate_words(&[3, 0, 0, 1, 0]).is_err(), "accepted len > max_card");
    assert!(smap.validate_words(&[2, 5, 0, 5, 1]).is_err(), "accepted duplicate sorted-map keys");
    assert!(smap.validate_words(&[2, 5, 0, 3, 1]).is_err(), "accepted unsorted sorted-map keys");
    assert!(smap.validate_canonical_words(&[1, 5, 0, 0, 1]).is_err(), "accepted non-zero inactive sorted-map tail");
    assert!(smap.validate_canonical_words(&[2, 3, 0, 5, 1]).is_ok(), "rejected valid sorted map");
}

#[test]
fn checked_transcode_and_permutation_reject_invalid_handles() {
    use tlx_layout::{LayoutNode, Shape};
    let bad = (u32::MAX as u64) << 3 | 2;
    let node = LayoutNode::new(&Shape::Dyn);
    let integer = LayoutNode::new(&Shape::Int { lo: 0, hi: 3 });
    assert!(catch(|| {
        tlx_layout::layout_tree::transcode(&node, &integer, &[bad], &mut [0]);
    })
    .is_err());
    let perm: tlx_layout::permute::AtomPerm = std::sync::Arc::new(Clone::clone);
    let plan = tlx_layout::permute::PermPlan::compile(&Shape::Dyn, &perm).unwrap();
    assert!(std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| plan.apply(&[bad], &mut [0]))).is_err());
}

#[test]
fn checked_handles_publish_across_threads_and_restore() {
    let _sym = SYM_LOCK.read().unwrap_or_else(|e| e.into_inner());
    let count = if cfg!(miri) { 4 } else { 32 };
    let first = tlx_value::intern::len() as u32;
    std::thread::scope(|scope| {
        scope.spawn(|| {
            for i in 0..count {
                Sym::new(&format!("raw-publish-{i}"));
            }
        });
        // These ids may be allocated but not yet published. Any symbol
        // returned by the checked constructor must already have valid text.
        for id in first..first + count {
            if let Some(s) = Sym::try_from_id(id) {
                assert!(!s.as_str().is_empty());
                assert_eq!(dynval::try_lookup((id as u64) << 3 | 1), Some(Value::Str(s)));
            }
        }
    });
    let v = Value::tuple(vec![Value::str("raw-restore")]);
    let h = dynval::intern(&v);
    let symbols = tlx_value::intern::snapshot();
    let values = dynval::snapshot();
    tlx_value::intern::restore(&symbols).unwrap();
    dynval::restore(&values).unwrap();
    std::thread::spawn(move || {
        assert_eq!(dynval::try_lookup(h), Some(v));
    })
    .join()
    .unwrap();
}

#[test]
fn scalar_schema_bits_range_and_encoding_are_pinned() {
    let _sym = SYM_LOCK.read().unwrap_or_else(|e| e.into_inner());
    use tlx_layout::scalar;
    // The C and JIT backends emit these numbers as literals derived from
    // these constants (ARCH-07): pin the values, so any change to the
    // schema is loud instead of silently diverging from generated code.
    assert_eq!((scalar::TAG_BITS, scalar::TAG_MASK), (3, 7));
    assert_eq!((scalar::TAG_STR, scalar::TAG_MODEL_VALUE, scalar::TAG_BOOL, scalar::TAG_INT), (1, 2, 3, 4));
    assert_eq!(scalar::IMM_INT_BITS, 60);
    assert_eq!(scalar::IMM_INT, 1 << 60);
    for i in [-scalar::IMM_INT, -1, 0, 1, 42, scalar::IMM_INT - 1] {
        let h = scalar::int_handle(i).unwrap();
        assert_eq!(h, (i as u64) << scalar::TAG_BITS | scalar::TAG_INT);
        assert_eq!(scalar::tag(h), scalar::TAG_INT);
        // `payload` and `encode` are inverse on a handle, and the checked
        // decode sign-extends the 60 payload bits back to `i`.
        assert_eq!(scalar::encode(scalar::payload(h), scalar::tag(h)), h);
        assert_eq!(scalar::as_int(h), Some(i));
        assert_eq!(scalar::immediate(&Value::Int(i)), Some(h));
        assert!(scalar::is_immediate(h));
    }
    // The range is closed below and open above: exactly what the emitted
    // `i < -(1LL << 60) || i >= (1LL << 60)` check of FromInt accepts.
    for i in [scalar::IMM_INT, -scalar::IMM_INT - 1, i64::MIN, i64::MAX] {
        assert_eq!(scalar::int_handle(i), None);
        assert_eq!(scalar::immediate(&Value::Int(i)), None);
    }
    assert_eq!(scalar::bool_handle(false), 3);
    assert_eq!(scalar::bool_handle(true), 1 << scalar::TAG_BITS | scalar::TAG_BOOL);
    assert_eq!(scalar::as_bool(0 << scalar::TAG_BITS | scalar::TAG_BOOL), Some(false));
    assert_eq!(scalar::as_bool(2 << scalar::TAG_BITS | scalar::TAG_BOOL), None);
    let s = Sym::new("scalar-schema-string");
    assert_eq!(scalar::str_handle(s), (s.id() as u64) << scalar::TAG_BITS | scalar::TAG_STR);
    assert_eq!(scalar::immediate(&Value::Str(s)), Some(scalar::str_handle(s)));
    let mv_sym = Sym::new("scalar_schema_model");
    let mv = Value::ModelValue(mv_sym);
    assert_eq!(scalar::immediate(&mv), Some(scalar::encode(mv_sym.id() as u64, scalar::TAG_MODEL_VALUE)));
    // Table and node tags are not scalar tags: the checked decode refuses
    // them, and the composite formats stay with their tables.
    for t in [0u64, 5, 6, 7] {
        assert!(!scalar::is_scalar_tag(t));
        assert!(!scalar::is_immediate(t));
        assert_eq!(scalar::scalar_value(t, |_| None), None);
    }
}

#[test]
fn scalar_handles_agree_across_the_two_tables() {
    let _sym = SYM_LOCK.read().unwrap_or_else(|e| e.into_inner());
    use tlx_layout::scalar;
    let s = tlx_layout::store::Store::new(usize::MAX);
    for v in [
        Value::str("scalar-agree-string"),
        Value::ModelValue(Sym::new("scalar_agree_model")),
        Value::Bool(false),
        Value::Bool(true),
        Value::Int(-42),
        Value::Int(0),
        Value::Int(scalar::IMM_INT - 1),
        Value::Int(-scalar::IMM_INT),
    ] {
        // One owner of the schema: the `Dyn` interner, the store's freeze
        // path and the store's checked boundary all agree bit for bit.
        let h = dynval::intern(&v);
        assert_eq!(scalar::immediate(&v), Some(h));
        assert_eq!(tlx_layout::store::immediate(&v), Some(h));
        assert_eq!(s.freeze(&v).unwrap(), h);
        assert!(scalar::is_immediate(h));
        assert_eq!(dynval::try_lookup(h), Some(v.clone()));
        assert_eq!(s.try_thaw(h), Some(v.clone()));
    }
    // Integers outside the immediate range and composite values go to a
    // table, with a tag the scalar schema does not own: a `Dyn` table
    // handle is not a store handle.
    for v in [Value::Int(scalar::IMM_INT), Value::Int(-scalar::IMM_INT - 1), Value::Int(i64::MAX), Value::tuple(vec![Value::Int(1)])] {
        assert!(!scalar::is_immediate(dynval::intern(&v)));
        assert!(!scalar::is_immediate(s.freeze(&v).unwrap()));
    }
}

/// An allocated symbol segment must not make its unwritten slots valid.
#[test]
fn checked_raw_handle_rejects_unwritten_slot_in_allocated_segment() {
    let _sym = SYM_LOCK.write().unwrap_or_else(|e| e.into_inner());
    use tlx_layout::{LayoutNode, Shape};
    Sym::new("allocated-segment-0");
    let mut next = intern::len();
    // A segment starts at 2^k - 1. Leave next inside the last allocated
    // segment, rather than at the beginning of an unallocated one.
    while (next + 1).is_power_of_two() {
        Sym::new(&format!("allocated-segment-{next}"));
        next = intern::len();
    }
    assert!(Sym::try_from_id(next as u32).is_none());
    for tag in [1, 2] {
        let raw = (next as u64) << 3 | tag;
        assert!(dynval::try_lookup(raw).is_none());
        assert!(LayoutNode::new(&Shape::Dyn).validate_words(&[raw]).is_err());
    }
}

#[test]
fn store_reflexive_comparison_gates_handle_identity_on_inertness() {
    let _sym = SYM_LOCK.read().unwrap_or_else(|e| e.into_inner());
    use tlx_layout::permute::FactorGroupSpec;
    use tlx_layout::store::{cmp_tlc, cmp_tlc_permuted_pin, eq_tlc, FactorAtomMap, RefOpError, Store};
    use tlx_value::{ops, order, SymAtom};

    let s = Store::new(usize::MAX);
    let oversized = Value::Interval(0, i32::MAX as i64); // 2^31 == i32::MAX + 1 elements
    let valid_max = Value::Interval(0, i32::MAX as i64 - 1); // i32::MAX elements
    let empty_iv = Value::Interval(5, 1);
    let field_a = Sym::new("inert_field_a");
    let mut mv_syms = [Sym::new("inert_m1"), Sym::new("inert_m2")];
    mv_syms.sort_unstable();
    let m1 = Value::ModelValue(mv_syms[0]);
    let mv_atoms: Vec<SymAtom> = mv_syms.iter().copied().map(SymAtom::Model).collect();
    let fg = FactorGroupSpec::new(&[&mv_atoms]);
    let swap_img = [1u16, 0u16];
    let swap_map = FactorAtomMap::new(&fg, &swap_img);

    let non_inert_cases = vec![
        oversized.clone(),
        Value::Interval(-2_000_000_000, 2_000_000_000),
        Value::Interval(i64::MIN, 0),
        Value::Interval(0, i64::MAX),
        Value::Interval(i64::MIN, i64::MAX),
        Value::tuple(vec![oversized.clone()]),
        Value::record(vec![(field_a, oversized.clone())]),
        Value::set_from(vec![oversized.clone()]).unwrap(),
        Value::set_from(vec![m1.clone(), oversized.clone()]).unwrap(),
        ops::single_fcn(Value::Int(1), oversized.clone()).unwrap(),
        ops::single_fcn(oversized.clone(), Value::Int(1)).unwrap(),
        ops::single_fcn(Value::Str(field_a), oversized.clone()).unwrap(),
        Value::fcn_over(&Value::Interval(0, 1), vec![(Value::Int(0), Value::Int(1)), (Value::Int(1), oversized.clone())]).unwrap(),
        Value::tuple(vec![Value::record(vec![(field_a, Value::set_from(vec![oversized.clone()]).unwrap())])]),
    ];

    for v in &non_inert_cases {
        assert!(!order::self_comparison_is_inert(v), "expected non-inert: {v}");
        assert!(order::eq_tlc(v, v).is_err(), "tlx_value eq_tlc should fail reflexively on {v}");
        assert!(order::cmp_tlc(v, v).is_err(), "tlx_value cmp_tlc should fail reflexively on {v}");

        let h = s.freeze(v).unwrap();
        assert_eq!(eq_tlc(&s, h, h), Err(RefOpError::Eval), "store eq_tlc bypassed inert check on {v}");
        assert_eq!(cmp_tlc(&s, h, h), Err(RefOpError::Eval), "store cmp_tlc bypassed inert check on {v}");
        let pin = s.pin();
        assert_eq!(
            cmp_tlc_permuted_pin(&pin, h, &swap_map, h, &swap_map),
            Err(RefOpError::Eval),
            "store permuted cmp_tlc bypassed inert check on {v}"
        );
    }

    let inert_cases = vec![
        valid_max.clone(),
        empty_iv.clone(),
        Value::Interval(i64::MAX, i64::MIN),
        Value::Interval(i64::MIN, i64::MIN + i32::MAX as i64 - 1),
        Value::Interval(i64::MAX - i32::MAX as i64 + 1, i64::MAX),
        Value::tuple(vec![valid_max.clone()]),
        Value::record(vec![(field_a, valid_max.clone())]),
        Value::set_from(vec![valid_max.clone()]).unwrap(),
        Value::set_from(vec![m1.clone(), valid_max.clone()]).unwrap(),
        ops::single_fcn(Value::Int(1), valid_max.clone()).unwrap(),
        ops::single_fcn(valid_max.clone(), Value::Int(1)).unwrap(),
        Value::tuple(vec![empty_iv.clone()]),
    ];

    for v in &inert_cases {
        assert!(order::self_comparison_is_inert(v), "expected inert: {v}");
        assert!(order::eq_tlc(v, v).unwrap());
        assert_eq!(order::cmp_tlc(v, v).unwrap(), std::cmp::Ordering::Equal);

        let h = s.freeze(v).unwrap();
        assert_eq!(eq_tlc(&s, h, h), Ok(true), "store eq_tlc failed on valid inert {v}");
        assert_eq!(cmp_tlc(&s, h, h), Ok(std::cmp::Ordering::Equal), "store cmp_tlc failed on valid inert {v}");
        let pin = s.pin();
        assert_eq!(
            cmp_tlc_permuted_pin(&pin, h, &swap_map, h, &swap_map),
            Ok(std::cmp::Ordering::Equal),
            "store permuted cmp_tlc failed on valid inert {v}"
        );
    }

    // Membership in a set containing an oversized interval must also fail instead of short-circuiting.
    let h_over = s.freeze(&oversized).unwrap();
    let h_over_set = s.freeze(&Value::set_from(vec![oversized.clone()]).unwrap()).unwrap();
    assert_eq!(s.member(h_over, h_over_set), Err(RefOpError::Eval));
    assert!(ops::member(&oversized, &Value::set_from(vec![oversized.clone()]).unwrap()).is_err());
    // Integer membership in an oversized interval does not call size() and remains valid.
    let h_five = s.freeze(&Value::Int(5)).unwrap();
    let h_neg = s.freeze(&Value::Int(-1)).unwrap();
    assert_eq!(s.member(h_five, h_over), Ok(true));
    assert_eq!(s.member(h_neg, h_over), Ok(false));
    assert!(ops::member(&Value::Int(5), &oversized).unwrap());
    assert!(!ops::member(&Value::Int(-1), &oversized).unwrap());
}

#[test]
fn store_interval_comparisons_cardinality_and_digests_match_value_across_32bit_and_i64_bounds() {
    let _sym = SYM_LOCK.read().unwrap_or_else(|e| e.into_inner());
    use tlx_layout::store::{cmp_tlc, digest_of_value, eq_tlc, Store};
    use tlx_value::{ops, order};

    let s = Store::new(usize::MAX);
    let max32 = i32::MAX as i64;
    let vals = vec![
        Value::Interval(5, 1),
        Value::Interval(2, 1),
        Value::Interval(i64::MAX, i64::MIN),
        Value::Interval(1, 1),
        Value::Interval(1, 3),
        Value::Interval(i64::MAX, i64::MAX),
        Value::Interval(0, max32 - 1),
        Value::Interval(1, max32),
        Value::Interval(i64::MIN, i64::MIN + max32 - 1),
        Value::Interval(i64::MAX - max32 + 1, i64::MAX),
        Value::Interval(0, max32),
        Value::Interval(-1, max32 - 1),
        Value::Interval(i64::MIN, i64::MIN + max32),
        Value::Interval(i64::MAX - max32, i64::MAX),
        Value::Interval(-2_000_000_000, 2_000_000_000),
        Value::Interval(i64::MIN, 0),
        Value::Interval(0, i64::MAX),
        Value::Interval(i64::MIN, i64::MAX),
        Value::empty_set(),
        Value::set_from(vec![Value::Int(1)]).unwrap(),
        Value::set_from(vec![Value::Int(1), Value::Int(2), Value::Int(3)]).unwrap(),
        Value::set_from(vec![Value::Int(i64::MAX)]).unwrap(),
        Value::set_from(vec![Value::str("not-an-int")]).unwrap(),
        Value::model_value("iv_bound_untyped"),
        Value::model_value("t_iv_bound_typed"),
    ];

    let handles: Vec<u64> = vals.iter().map(|v| s.freeze(v).unwrap()).collect();

    // Cardinality and semantic-digest agreement for every boundary value.
    for (v, &h) in vals.iter().zip(&handles) {
        let want_card = ops::cardinality(v).ok();
        let got_card = s.cardinality(h).ok();
        assert_eq!(got_card, want_card, "cardinality mismatch for {v}");
        assert_eq!(s.digest(h), digest_of_value(v).unwrap(), "digest mismatch for {v}");
    }

    // All-pairs eq_tlc and cmp_tlc parity (same-handle and distinct-handle, both directions).
    for (i, a) in vals.iter().enumerate() {
        for (j, b) in vals.iter().enumerate() {
            assert_eq!(eq_tlc(&s, handles[i], handles[j]).ok(), order::eq_tlc(a, b).ok(), "eq_tlc mismatch: {a} vs {b}");
            assert_eq!(cmp_tlc(&s, handles[i], handles[j]).ok(), order::cmp_tlc(a, b).ok(), "cmp_tlc mismatch: {a} vs {b}");
        }
    }

    // Large contiguous integer Set and Interval agree on digest across the inline-hash threshold (4096).
    for (lo, hi) in [(0i64, 4095i64), (0i64, 4096i64), (i64::MAX - 4096, i64::MAX)] {
        let iv = Value::Interval(lo, hi);
        let set = Value::set_from((lo..=hi).map(Value::Int).collect()).unwrap();
        let h_iv = s.freeze(&iv).unwrap();
        let h_set = s.freeze(&set).unwrap();
        assert_eq!(s.digest(h_iv), s.digest(h_set), "store digest mismatch for {lo}..{hi}");
        assert_eq!(digest_of_value(&iv).unwrap(), digest_of_value(&set).unwrap(), "digest_of_value mismatch for {lo}..{hi}");
        assert_eq!(s.digest(h_iv), digest_of_value(&iv).unwrap());
    }
    // Extreme full-range interval does not collide with the empty set digest.
    assert_ne!(s.digest(s.freeze(&Value::Interval(i64::MIN, i64::MAX)).unwrap()), s.digest(s.freeze(&Value::empty_set()).unwrap()));
}

#[test]
fn store_same_handle_comparisons_stay_linear_on_deeply_shared_dags() {
    let _sym = SYM_LOCK.read().unwrap_or_else(|e| e.into_inner());
    use tlx_layout::permute::FactorGroupSpec;
    use tlx_layout::store::{cmp_tlc, cmp_tlc_permuted_pin, eq_tlc, FactorAtomMap, RefOpError, Store};
    use tlx_value::SymAtom;

    let s = Store::new(usize::MAX);
    let mut mv_syms = [Sym::new("dag_m1"), Sym::new("dag_m2")];
    mv_syms.sort_unstable();
    let mv_atoms: Vec<SymAtom> = mv_syms.iter().copied().map(SymAtom::Model).collect();
    let fg = FactorGroupSpec::new(&[&mv_atoms]);
    let swap_img = [1u16, 0u16];
    let swap_map = FactorAtomMap::new(&fg, &swap_img);

    // 1. Depth-48 inert shared DAG (2^48 logical leaves, 48 store nodes):
    //    O(1) self_cmp_inert lookup completes instantaneously.
    let mut inert_dag = s.freeze(&Value::Int(1)).unwrap();
    for _ in 0..48 {
        inert_dag = s.tuple(&[inert_dag, inert_dag]).unwrap();
    }
    assert_eq!(eq_tlc(&s, inert_dag, inert_dag), Ok(true));
    assert_eq!(cmp_tlc(&s, inert_dag, inert_dag), Ok(std::cmp::Ordering::Equal));
    {
        let pin = s.pin();
        assert_eq!(cmp_tlc_permuted_pin(&pin, inert_dag, &swap_map, inert_dag, &swap_map), Ok(std::cmp::Ordering::Equal));
    }

    // 2. Depth-48 shared DAG with an oversized interval at every leaf:
    //    descends once along the left spine in O(depth) and errors.
    let mut non_inert_left = s.freeze(&Value::Interval(0, i32::MAX as i64)).unwrap();
    for _ in 0..48 {
        non_inert_left = s.tuple(&[non_inert_left, non_inert_left]).unwrap();
    }
    assert_eq!(eq_tlc(&s, non_inert_left, non_inert_left), Err(RefOpError::Eval));
    assert_eq!(cmp_tlc(&s, non_inert_left, non_inert_left), Err(RefOpError::Eval));
    {
        let pin = s.pin();
        assert_eq!(cmp_tlc_permuted_pin(&pin, non_inert_left, &swap_map, non_inert_left, &swap_map), Err(RefOpError::Eval));
    }

    // 3. Depth-48 shared DAG pairing the full inert DAG on the left with a
    //    nested oversized interval on the right: each level short-circuits its
    //    shared inert left child in O(1) and reaches the oversized interval in O(depth).
    let mut inert_spine = s.freeze(&Value::Int(1)).unwrap();
    let mut non_inert_right = s.freeze(&Value::Interval(0, i32::MAX as i64)).unwrap();
    for _ in 0..48 {
        non_inert_right = s.tuple(&[inert_spine, non_inert_right]).unwrap();
        inert_spine = s.tuple(&[inert_spine, inert_spine]).unwrap();
    }
    assert_eq!(eq_tlc(&s, non_inert_right, non_inert_right), Err(RefOpError::Eval));
    assert_eq!(cmp_tlc(&s, non_inert_right, non_inert_right), Err(RefOpError::Eval));
    {
        let pin = s.pin();
        assert_eq!(cmp_tlc_permuted_pin(&pin, non_inert_right, &swap_map, non_inert_right, &swap_map), Err(RefOpError::Eval));
    }
}
