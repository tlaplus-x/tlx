//! Property tests: the precomputed layout tree (`LayoutNode`) agrees with
//! the `Shape`-based functions of `layout` on random values of random
//! shapes (encodings, misses, decoding, ranks, unranks, sizes).

use std::sync::Arc;

use tlx_layout::layout::{bitset_universe, decode, encode, rank, unrank, words};
use tlx_layout::layout_tree::{transcode, LayoutTranscoder};
use tlx_layout::shape::{map_shape, set_shape_with_witness, FcnWitness, SetWitness};
use tlx_layout::{Layout, LayoutNode, Shape};
use tlx_value::{Sym, Value};

use tlx_testkit::XorShift64Star as Rng;

const ATOMS: [&str; 6] = ["a", "b", "c", "d", "e", "f"];
const FIELDS: [&str; 5] = ["f", "g", "h", "k", "x"];

fn atom(rng: &mut Rng) -> Value {
    let a = ATOMS[rng.below_or_zero(ATOMS.len() as u64) as usize];
    if rng.chance_inclusive(0.5) {
        Value::model_value(a)
    } else {
        Value::str(a)
    }
}

fn atom_shape(rng: &mut Rng) -> Shape {
    let n = 1 + rng.below_or_zero(4);
    let mut vs: Vec<Value> = (0..n).map(|_| atom(rng)).collect();
    vs.sort();
    vs.dedup();
    Shape::Atom(Arc::from(vs))
}

fn int_shape(rng: &mut Rng) -> Shape {
    let lo = rng.range(-3, 3);
    let hi = if rng.chance_inclusive(0.1) { lo + 5000 } else { lo + rng.range(0, 4) };
    Shape::Int { lo, hi }
}

/// A key shape for maps (integers, atoms, records/tuples of those, plus wide/seq keys for sorted maps).
fn key_shape(rng: &mut Rng) -> Shape {
    match rng.below_or_zero(6) {
        0 => Shape::Int { lo: rng.range(-1, 2), hi: rng.range(2, 6) },
        1 => atom_shape(rng),
        2 => Shape::Tuple(Arc::from(vec![Shape::Bool, atom_shape(rng)])),
        3 => record_shape(rng, 0, true),
        4 => Shape::Int { lo: -200, hi: 200 },
        _ => Shape::Record(Arc::from(vec![
            (Sym::new("f"), atom_shape(rng)),
            (Sym::new("g"), Shape::Seq { elem: Box::new(Shape::Int { lo: 0, hi: 3 }), max_len: 2 }),
        ])),
    }
}

fn record_shape(rng: &mut Rng, depth: u32, scalar: bool) -> Shape {
    let n = 1 + rng.below_or_zero(3) as usize;
    let mut names: Vec<Sym> = (0..n).map(|_| Sym::new(FIELDS[rng.below_or_zero(FIELDS.len() as u64) as usize])).collect();
    names.sort();
    names.dedup();
    let fs: Vec<(Sym, Shape)> = names
        .into_iter()
        .map(|k| {
            (
                k,
                if scalar {
                    if rng.chance_inclusive(0.5) {
                        Shape::Bool
                    } else {
                        atom_shape(rng)
                    }
                } else {
                    shape(rng, depth + 1)
                },
            )
        })
        .collect();
    Shape::Record(Arc::from(fs))
}

fn shape(rng: &mut Rng, depth: u32) -> Shape {
    let leaf = depth >= 3 || rng.chance_inclusive(0.3);
    if leaf {
        return match rng.below_or_zero(10) {
            0..=2 => Shape::Bool,
            3..=5 => int_shape(rng),
            6..=8 => atom_shape(rng),
            _ => Shape::Dyn,
        };
    }
    match rng.below_or_zero(9) {
        0 => {
            let elem = shape(rng, depth + 1);
            let witness = if matches!(elem, Shape::Never | Shape::Int { .. }) {
                match rng.below_or_zero(3) {
                    0 => SetWitness::Enumerated,
                    1 => SetWitness::Interval,
                    _ => SetWitness::Dynamic,
                }
            } else {
                SetWitness::Enumerated
            };
            set_shape_with_witness(elem, rng.below_or_zero(5) as usize, witness)
        }
        1 => {
            let n = 1 + rng.below_or_zero(3);
            let (pairs, witness): (Vec<(Value, Value)>, FcnWitness) = if rng.chance_inclusive(0.4) {
                let w = match rng.below_or_zero(3) {
                    0 => FcnWitness::Enumerated,
                    1 => FcnWitness::Interval,
                    _ => FcnWitness::Dynamic,
                };
                ((0..n).map(|i| (Value::Int(i as i64), Value::TRUE)).collect(), w)
            } else if rng.chance_inclusive(0.5) {
                let w = if rng.chance_inclusive(0.5) { FcnWitness::Enumerated } else { FcnWitness::Dynamic };
                ((1..=n).map(|i| (Value::Int(i as i64), Value::TRUE)).collect(), w)
            } else {
                let mut a: Vec<Value> = (0..n).map(|i| Value::model_value(ATOMS[i as usize])).collect();
                a.push(Value::Int(7));
                (a.into_iter().map(|k| (k, Value::TRUE)).collect(), FcnWitness::Enumerated)
            };
            let Value::Fcn(ps, _) = Value::fcn_rcd_from_pairs(pairs).unwrap() else { unreachable!() };
            let dom: Arc<[Value]> = ps.iter().map(|p| p.0.clone()).collect();
            Shape::Fcn { dom, range: Box::new(shape(rng, depth + 1)), witness, key_variants: Arc::from([]) }
        }
        2 => {
            let key = key_shape(rng);
            let witness = if matches!(key, Shape::Int { .. }) {
                match rng.below_or_zero(3) {
                    0 => FcnWitness::Enumerated,
                    1 => FcnWitness::Interval,
                    _ => FcnWitness::Dynamic,
                }
            } else if rng.chance_inclusive(0.5) {
                FcnWitness::Enumerated
            } else {
                FcnWitness::Dynamic
            };
            let max_card = match key.cardinality() {
                Some(u) if u <= 64 => u as usize,
                _ => 1 + rng.below_or_zero(4) as usize,
            };
            map_shape(key, shape(rng, depth + 1), max_card, witness)
        }
        3 => record_shape(rng, depth, false),
        4 => Shape::Tuple((0..rng.below_or_zero(4)).map(|_| shape(rng, depth + 1)).collect()),
        5 => Shape::Seq { elem: Box::new(shape(rng, depth + 1)), max_len: rng.below_or_zero(4) as usize },
        6 | 7 => {
            // Unions through joins of shapes of different families.
            let mut s = shape(rng, depth + 1);
            for _ in 0..1 + rng.below_or_zero(2) {
                s = s.join(&shape(rng, depth + 1));
            }
            s
        }
        _ => Shape::Set { elem: Box::new(Shape::Never), max_card: 0, witness: SetWitness::Enumerated },
    }
}

/// A random value that usually belongs to `s`.
fn value(rng: &mut Rng, s: &Shape, depth: u32) -> Value {
    if depth > 8 {
        return if rng.chance_inclusive(0.5) { Value::Int(rng.range(-2, 2)) } else { atom(rng) };
    }
    if depth > 0 && rng.chance_inclusive(0.03) {
        return any_value(rng, depth + 1);
    }
    match s {
        Shape::Never => any_value(rng, depth + 1),
        Shape::Bool => Value::Bool(rng.chance_inclusive(0.5)),
        Shape::Int { lo, hi } => Value::Int(rng.range(*lo, (*hi).min(*lo + 6000))),
        Shape::Atom(u) => u[rng.below_or_zero(u.len() as u64) as usize].clone(),
        Shape::Set { elem, max_card, witness } => {
            let want_interval = match witness {
                SetWitness::Interval => true,
                SetWitness::Dynamic => rng.chance_inclusive(0.5),
                SetWitness::Enumerated => false,
            };
            if want_interval {
                match &**elem {
                    Shape::Int { lo, hi } if *max_card > 0 => {
                        let span = ((*hi).min(*lo + 6000) - *lo + 1).min(*max_card as i64) as u64;
                        let len = rng.below_or_zero(span + 1) as i64;
                        if len == 0 {
                            return Value::Interval(1, 0);
                        }
                        let max_start = (*hi).min(*lo + 6000) - len + 1;
                        let start = rng.range(*lo, max_start);
                        return Value::Interval(start, start + len - 1);
                    }
                    _ => return Value::Interval(1, 0),
                }
            }
            let n = rng.below_or_zero(*max_card as u64 + 1);
            let mut es: Vec<Value> =
                if **elem == Shape::Never { Vec::new() } else { (0..n).map(|_| value(rng, elem, depth + 1)).collect() };
            es.sort();
            es.dedup();
            if es.len() >= 2 && rng.chance_inclusive(0.2) {
                if let (Value::Int(a), Value::Int(b)) = (&es[0], &es[es.len() - 1]) {
                    if b - a + 1 == es.len() as i64 {
                        return Value::Interval(*a, *b);
                    }
                }
            }
            Value::Set(Arc::from(es))
        }
        Shape::Fcn { dom, range, witness, key_variants } => {
            let mut kv_slot = 0usize;
            let pairs: Vec<(Value, Value)> = (0..dom.len())
                .map(|pos| {
                    let key = tlx_layout::shape::fcn_key_at(dom, key_variants, &mut kv_slot, pos, |_, vs| {
                        rng.below_or_zero(vs.len() as u64) as usize
                    })
                    .clone();
                    (key, value(rng, range, depth + 1))
                })
                .collect();
            witness.decode_fcn(pairs, || u64::from(!rng.chance_inclusive(0.5)))
        }
        Shape::Map { key, range, max_card, witness } => {
            let n = rng.below_or_zero((*max_card as u64).min(4) + 2);
            let mut pairs: Vec<(Value, Value)> = (0..n).map(|_| (value(rng, key, depth + 1), value(rng, range, depth + 1))).collect();
            pairs.sort_by(|a, b| a.0.cmp(&b.0));
            pairs.dedup_by(|a, b| a.0 == b.0);
            let Ok(Value::Fcn(sorted, _)) = Value::fcn_rcd_from_pairs(pairs) else {
                return Value::TRUE;
            };
            witness.decode_map(sorted.to_vec(), || u64::from(!rng.chance_inclusive(0.5)))
        }
        Shape::Record(fs) => Value::Record(fs.iter().map(|(k, f)| (*k, value(rng, f, depth + 1))).collect()),
        Shape::Tuple(es) => Value::tuple(es.iter().map(|e| value(rng, e, depth + 1)).collect()),
        Shape::Seq { elem, max_len } => {
            let n = rng.below_or_zero(*max_len as u64 + 1);
            Value::tuple((0..n).map(|_| value(rng, elem, depth + 1)).collect())
        }
        Shape::Union(arms) => {
            let i = rng.below_or_zero(arms.len() as u64) as usize;
            value(rng, &arms[i], depth + 1)
        }
        Shape::Dyn | Shape::Ref(_) => any_value(rng, depth + 1),
    }
}

fn any_value(rng: &mut Rng, depth: u32) -> Value {
    let s = shape(rng, 2);
    value(rng, &s, depth.max(5))
}

/// How many checks of each kind succeeded (to make sure the generators
/// exercise more than misses).
#[derive(Default, Debug)]
struct Stats {
    encoded: usize,
    missed: usize,
    ranked: usize,
    unranked: usize,
}

fn check(rng: &mut Rng, s: &Shape, st: &mut Stats) {
    let n = LayoutNode::new(s);
    assert_eq!(n.words(), words(s), "words of {s:?}");
    assert_eq!(n.cardinality(), s.cardinality(), "cardinality of {s:?}");
    assert_eq!(n.bitset_universe(), bitset_universe(s), "bitset universe of {s:?}");
    let w = words(s);
    for _ in 0..40 {
        let v = value(rng, s, 0);
        let (mut a, mut b) = (vec![7u64; w + 2], vec![7u64; w + 2]);
        let ra = encode(s, &v, &mut a);
        let rb = n.encode(&v, &mut b);
        assert_eq!(ra, rb, "encode result of {v} in {s:?}");
        if ra.is_ok() {
            st.encoded += 1;
            assert_eq!(a, b, "encoding of {v} in {s:?}");
            let d = n.decode(&b);
            assert_eq!(d, decode(s, &a), "decoding of {v} in {s:?}");
            assert_eq!(d, v.normalize().unwrap(), "round trip of {v} in {s:?}");
        } else {
            st.missed += 1;
        }
        let r = rank(s, &v);
        st.ranked += r.is_ok() as usize;
        assert_eq!(r, n.rank(&v), "rank of {v} in {s:?}");
    }
    if let Some(c) = s.cardinality() {
        for i in 0..20 {
            let r = if i < 5 && i < c {
                i
            } else if (5..10).contains(&i) && i - 5 < c {
                c - 1 - (i - 5)
            } else {
                rng.below_or_zero(c)
            };
            if c == 0 {
                break;
            }
            let v = unrank(s, r);
            st.unranked += 1;
            assert_eq!(n.unrank(r), v, "unrank {r} in {s:?}");
            // (Not always `r`: e.g. an empty map in a union with a sequence
            // arm is `<<>>`, which ranks in the sequence arm.)
            assert_eq!(n.rank(&v), rank(s, &v), "rank of unrank {r} in {s:?}");
        }
    }
}

#[test]
fn tree_matches_shape_functions() {
    let mut rng = Rng::new(0x9e37_79b9_7f4a_7c15);
    let mut kinds = std::collections::HashMap::<&str, usize>::new();
    let mut st = Stats::default();
    for _ in 0..3000 {
        let s = shape(&mut rng, 0);
        let k = match &s {
            Shape::Never => "never",
            Shape::Bool | Shape::Int { .. } | Shape::Atom(_) => "scalar",
            Shape::Set { .. } => "set",
            Shape::Fcn { .. } => "fcn",
            Shape::Map { .. } => "map",
            Shape::Record(_) => "record",
            Shape::Tuple(_) => "tuple",
            Shape::Seq { .. } => "seq",
            Shape::Union(_) => "union",
            Shape::Dyn | Shape::Ref(_) => "dyn",
        };
        *kinds.entry(k).or_default() += 1;
        check(&mut rng, &s, &mut st);
    }
    // Every kind of shape was exercised.
    for k in ["scalar", "set", "fcn", "map", "record", "tuple", "seq", "union", "dyn"] {
        assert!(kinds.get(k).copied().unwrap_or(0) >= 20, "too few {k} shapes: {kinds:?}");
    }
    eprintln!("{kinds:?} {st:?}");
    assert!(st.encoded > 20_000 && st.missed > 1_000 && st.ranked > 10_000 && st.unranked > 10_000, "{st:?}");
}

#[test]
fn layout_state_matches_per_variable_encoding() {
    let mut rng = Rng::new(12345);
    for _ in 0..300 {
        let vars: Vec<Shape> = (0..1 + rng.below_or_zero(4)).map(|_| shape(&mut rng, 1)).collect();
        let l = Layout::new(vars.clone());
        assert!(l.words <= vars.iter().map(words).sum::<usize>());
        for _ in 0..10 {
            let vals: Vec<Value> = vars.iter().map(|s| value(&mut rng, s, 1)).collect();
            let mut out = vec![0u64; l.words];
            let res = l.encode_state(&vals, &mut out);
            let mut want = vec![0u64; l.words];
            let mut miss = None;
            for (i, (s, v)) in vars.iter().zip(&vals).enumerate() {
                if let Err(m) = l.encode_var(i, v, &mut want) {
                    miss = Some(i);
                    assert_eq!(res.as_ref().unwrap_err().var_index(), Some(i));
                    assert!(res.as_ref().unwrap_err().path.ends_with(&m.path));
                    break;
                }
                let mut standalone = vec![0u64; words(s)];
                encode(s, v, &mut standalone).unwrap();
                match l.var_loc(i) {
                    tlx_layout::pack::FieldLoc::Words(o) => assert_eq!(&want[o..o + standalone.len()], standalone.as_slice()),
                    tlx_layout::pack::FieldLoc::Bits(pos) => assert_eq!(pos.extract(&want), standalone[0]),
                }
            }
            if miss.is_none() {
                res.unwrap();
                assert_eq!(out, want);
                l.validate_canonical_words(&out).unwrap();
                let back = l.decode_state(&out);
                let direct: Vec<Value> = (0..vars.len()).map(|i| l.decode_var(i, &out)).collect();
                assert_eq!(back, direct);
            }
        }
    }
}

#[test]
fn transcode_matches_reencoding() {
    let mut rng = Rng::new(777);
    let mut copied = 0;
    for _ in 0..2000 {
        let old = shape(&mut rng, 0);
        // A wider shape: joined with the shapes of a few random values (of
        // this shape or of other ones), which widens integer ranges, atom
        // universes, set cardinalities, sequence lengths, unions, ...
        let mut new = old.clone();
        for _ in 0..1 + rng.below_or_zero(3) {
            let v = if rng.chance_inclusive(0.7) { value(&mut rng, &old, 1) } else { any_value(&mut rng, 1) };
            if let Ok(v) = v.normalize() {
                new = new.join(&Shape::of(&v));
            }
        }
        let (no, nn) = (LayoutNode::new(&old), LayoutNode::new(&new));
        for _ in 0..10 {
            let v = value(&mut rng, &old, 0);
            let mut src = vec![0u64; no.words()];
            if no.encode(&v, &mut src).is_err() {
                continue;
            }
            let mut got = vec![0u64; nn.words()];
            let ok = transcode(&no, &nn, &src, &mut got);
            let decoded = no.decode(&src);
            let mut want = vec![0u64; nn.words()];
            let fits = nn.encode(&decoded, &mut want).is_ok();
            assert_eq!(ok, fits, "transcode of {v} from {old:?} to {new:?}");
            if ok {
                assert_eq!(got, want, "transcode of {v} from {old:?} to {new:?}");
                let mut orig = vec![0u64; nn.words()];
                if nn.encode(&v, &mut orig).is_ok() {
                    let mut got_can = got.clone();
                    nn.canonicalize_words(&mut got_can);
                    nn.canonicalize_words(&mut orig);
                    assert_eq!(got_can, orig, "canonical transcode of {v} from {old:?} to {new:?}");
                }
                copied += 1;
            }
        }
    }
    assert!(copied > 5000, "{copied}");
}

fn set_of(elem: Shape, max_card: usize) -> Shape {
    Shape::Set { elem: Box::new(elem), max_card, witness: SetWitness::Enumerated }
}

fn atoms(names: &[&str]) -> Shape {
    let mut vs: Vec<Value> = names.iter().map(|a| Value::str(a)).collect();
    vs.sort();
    Shape::Atom(Arc::from(vs))
}

/// `<<>>` or `<<node, round>>` (the vertices of tests/specs/TU1).
fn vertex(hi: i64) -> Shape {
    Shape::Union(Arc::from(vec![
        Shape::Tuple(Arc::from(vec![])),
        Shape::Tuple(Arc::from(vec![atoms(&["a", "b"]), Shape::Int { lo: 0, hi }])),
    ]))
}

/// Pairs of state layouts (before and after a widening) of the specs whose
/// archived states did not re-encode as their fresh encodings:
/// tests/specs/TU1 and corpus YoYo/YoYoAllGraphs.
fn repro_layouts() -> Vec<(Vec<Shape>, Vec<Shape>)> {
    let edges = |m| set_of(Shape::Tuple(Arc::from(vec![vertex(3), vertex(5)])), m);
    let log = |m| Shape::Seq { elem: Box::new(Shape::Tuple(Arc::from(vec![atoms(&["a", "b"]), Shape::Int { lo: 0, hi: 3 }]))), max_len: m };
    let tu1 = (vec![set_of(vertex(3), 4), edges(3), log(3)], vec![set_of(vertex(3), 9), edges(3), log(3)]);
    let tu1_wider = (vec![set_of(vertex(3), 4), edges(3), log(3)], vec![set_of(vertex(3), 9), edges(6), log(5)]);
    let five = |s: Shape| Shape::Tuple(Arc::from(vec![s; 5]));
    let phase = atoms(&["leader", "source", "sink", "internal", "down", "up", "yes", "no"]);
    let node = Shape::Int { lo: 0, hi: 7 };
    let msg = Shape::Record(Arc::from(vec![
        (Sym::new("phase"), phase.clone()),
        (Sym::new("sndr"), node.clone()),
        (Sym::new("val"), node.clone()),
    ]));
    let yoyo = |inc, mailbox: Shape| {
        vec![five(Shape::Bool), five(phase.clone()), five(set_of(node.clone(), inc)), five(set_of(node.clone(), 8)), five(mailbox)]
    };
    let yoyo = (yoyo(3, set_of(Shape::Never, 0)), yoyo(3, set_of(msg.clone(), 3)));
    vec![tu1, tu1_wider, yoyo]
}

/// Transcoding random states (as `EncModel::migrate` does, variable by
/// variable) between a layout and a widened one gives the fresh encoding of
/// the decoded values in the widened layout, or fails exactly when that
/// encoding misses: on the layouts of the repros and on random widenings of
/// them.
#[test]
fn transcode_states_match_fresh_encoding() {
    let mut rng = Rng::new(4242);
    let mut copied = 0;
    for (old, new) in repro_layouts() {
        let mut pairs = vec![(old.clone(), new.clone())];
        for _ in 0..30 {
            let wider: Vec<Shape> = old
                .iter()
                .map(|s| {
                    let mut w = s.clone();
                    for _ in 0..rng.below_or_zero(3) {
                        if let Ok(v) = value(&mut rng, s, 1).normalize() {
                            w = w.join(&Shape::of(&v));
                        }
                    }
                    w
                })
                .collect();
            pairs.push((old.clone(), wider));
        }
        for (old, new) in pairs {
            let (lo, ln) = (Layout::new(old.clone()), Layout::new(new.clone()));
            let plan = LayoutTranscoder::new(&lo, &ln);
            let mut plan_got = vec![0xdead_beef_u64; ln.words];
            for _ in 0..200 {
                let vals: Vec<Value> = old.iter().map(|s| value(&mut rng, s, 1)).collect();
                let mut src = vec![0u64; lo.words];
                if lo.encode_state(&vals, &mut src).is_err() {
                    continue;
                }
                let mut got = vec![0u64; ln.words];
                let ok = (0..new.len()).all(|i| {
                    let src_tmp;
                    let src_slice = match lo.var_loc(i) {
                        tlx_layout::pack::FieldLoc::Words(o) => &src[o..],
                        tlx_layout::pack::FieldLoc::Bits(pos) => {
                            src_tmp = [pos.extract(&src)];
                            &src_tmp[..]
                        }
                    };
                    match ln.var_loc(i) {
                        tlx_layout::pack::FieldLoc::Words(o) => transcode(lo.node(i), ln.node(i), src_slice, &mut got[o..]),
                        tlx_layout::pack::FieldLoc::Bits(pos) => {
                            let mut dst_tmp = [0u64];
                            if !transcode(lo.node(i), ln.node(i), src_slice, &mut dst_tmp) {
                                return false;
                            }
                            pos.insert(&mut got, dst_tmp[0]);
                            true
                        }
                    }
                });
                // Reusing a dirty destination buffer must produce identical words.
                plan_got.fill(0xdead_beef_u64);
                let plan_ok = plan.transcode(&src, &mut plan_got);
                let decoded = lo.decode_state(&src);
                let mut want = vec![0u64; ln.words];
                let fits = ln.encode_state(&decoded, &mut want).is_ok();
                assert_eq!(ok, fits, "transcode of {decoded:?} from {old:?} to {new:?}");
                assert_eq!(plan_ok, fits, "LayoutTranscoder of {decoded:?} from {old:?} to {new:?}");
                if ok {
                    assert_eq!(got, want, "transcode of {decoded:?} from {old:?} to {new:?}");
                    assert_eq!(plan_got, want, "LayoutTranscoder of {decoded:?} from {old:?} to {new:?}");
                    copied += 1;
                }
            }
        }
    }
    assert!(copied > 5000, "{copied}");
}

/// A bitset holding more elements than its shape's maximal cardinality is
/// not an encoding of that shape: transcoding a bitset into a set shape of
/// the same elements succeeds exactly when the target admits that many.
#[test]
fn transcode_checks_bitset_cardinality() {
    let elem = Shape::Int { lo: 0, hi: 7 };
    let wide = LayoutNode::new(&set_of(elem.clone(), 8));
    let v = Value::Set(Arc::from((1..=4).map(Value::Int).collect::<Vec<_>>()));
    let mut src = vec![0u64; wide.words()];
    wide.encode(&v, &mut src).unwrap();
    for m in 0..=8 {
        let to = LayoutNode::new(&set_of(elem.clone(), m));
        let mut got = vec![0u64; to.words()];
        let mut want = vec![0u64; to.words()];
        let fits = to.encode(&v, &mut want).is_ok();
        assert_eq!(fits, m >= 4);
        assert_eq!(transcode(&wide, &to, &src, &mut got), fits, "max_card {m}");
        if fits {
            assert_eq!(got, want);
        }
    }
}

/// Widening a sorted `Set` of `Union` records (including reordered union arms,
/// widened atom universes, and shifted integer bounds) alongside coalesced
/// unchanged variables matches fresh state encoding bit-for-bit.
#[test]
fn layout_transcoder_handles_sorted_union_sets_and_reordered_arms() {
    let rec_a = |hi, u: &[&str]| Shape::Record(Arc::from(vec![(Sym::new("a"), atoms(u)), (Sym::new("n"), Shape::Int { lo: 0, hi })]));
    let rec_b = |max_len| {
        Shape::Record(Arc::from(vec![
            (Sym::new("b"), Shape::Bool),
            (Sym::new("s"), Shape::Seq { elem: Box::new(Shape::Int { lo: 0, hi: 5000 }), max_len }),
        ]))
    };
    let rec_c = Shape::Record(Arc::from(vec![(Sym::new("c"), Shape::Int { lo: 0, hi: 10 })]));
    let old_union = Shape::Union(Arc::from(vec![rec_a(10, &["b", "d"]), rec_b(2)]));
    // Reorder arms and add a third arm + widen atoms and seq length so sorting order changes.
    let new_union = Shape::Union(Arc::from(vec![rec_c, rec_b(4), rec_a(5000, &["a", "b", "c", "d"])]));

    let old_layout = Layout::new(vec![set_of(old_union, 4), Shape::Int { lo: 0, hi: 10 }, atoms(&["x", "y"]), Shape::Bool]);
    let new_layout = Layout::new(vec![set_of(new_union, 8), Shape::Int { lo: 0, hi: 10 }, atoms(&["x", "y"]), Shape::Bool]);
    let plan = LayoutTranscoder::new(&old_layout, &new_layout);

    let r_a1 = Value::Record(Arc::from(vec![(Sym::new("a"), Value::str("d")), (Sym::new("n"), Value::Int(7))]));
    let r_a2 = Value::Record(Arc::from(vec![(Sym::new("a"), Value::str("b")), (Sym::new("n"), Value::Int(2))]));
    let r_b1 =
        Value::Record(Arc::from(vec![(Sym::new("b"), Value::Bool(true)), (Sym::new("s"), Value::Tuple(Arc::from(vec![Value::Int(42)])))]));
    let states = vec![
        vec![Value::Set(Arc::from(vec![])), Value::Int(3), Value::str("x"), Value::Bool(false)],
        vec![Value::Set(Arc::from(vec![r_a1.clone(), r_b1.clone()])), Value::Int(9), Value::str("y"), Value::Bool(true)],
        vec![Value::Set(Arc::from(vec![r_a2, r_a1, r_b1])), Value::Int(0), Value::str("x"), Value::Bool(true)],
    ];
    let mut got = vec![0xaaaa_bbbb_cccc_dddd_u64; new_layout.words];
    for vals in &states {
        let mut src = vec![0u64; old_layout.words];
        old_layout.encode_state(vals, &mut src).unwrap();
        let mut want = vec![0u64; new_layout.words];
        new_layout.encode_state(vals, &mut want).unwrap();
        assert!(plan.transcode(&src, &mut got));
        assert_eq!(got, want);
    }
}

/// Property test: `LayoutNode::cmp_tlc_words` agrees with `tlx_value::order::cmp_tlc`
/// across random shapes (scalars, packed sub-word composites, bitsets, sorted-array
/// sets, functions, maps, sequences, records, tuples, unions, dynamic witnesses, and
/// `Dyn`) whenever it returns `Some`, and returns `None` whenever `cmp_tlc` errors.
#[test]
fn cmp_tlc_words_matches_cmp_tlc_random() {
    let mut rng = Rng::new(0x517c_c1b7_2722_0a95);
    let mut compared_some = 0usize;
    let mut compared_none = 0usize;
    let mut tlc_errs = 0usize;
    for _ in 0..2500 {
        let s = shape(&mut rng, 0);
        let node = LayoutNode::new(&s);
        let w = node.words();
        let mut samples: Vec<(Value, Vec<u64>)> = Vec::new();
        for _ in 0..12 {
            let v = value(&mut rng, &s, 0);
            let mut enc = vec![0u64; w];
            if node.encode(&v, &mut enc).is_ok() {
                let dec = node.decode(&enc);
                samples.push((dec, enc));
            }
        }
        for (va, wa) in &samples {
            for (vb, wb) in &samples {
                let got = node.cmp_tlc_words(wa, wb);
                let want = tlx_value::order::cmp_tlc(va, vb);
                match (got, want) {
                    (Some(g), Ok(w)) => {
                        assert_eq!(g, w, "cmp_tlc_words mismatch for {va} vs {vb} in {s:?}");
                        compared_some += 1;
                    }
                    (Some(g), Err(e)) => {
                        panic!("cmp_tlc_words returned Some({g:?}) where cmp_tlc errored ({e:?}) for {va} vs {vb} in {s:?}");
                    }
                    (None, Ok(_)) => compared_none += 1,
                    (None, Err(_)) => tlc_errs += 1,
                }
            }
        }
    }
    assert!(compared_some > 50_000, "expected broad word-level coverage, got {compared_some}");
    assert!(compared_none > 0 || tlc_errs > 0, "expected Dyn/incomparable fallbacks");
}

/// Targeted edge cases for `LayoutNode::cmp_tlc_words`: packed sub-word scalars,
/// mixed typed/untyped/string atoms, multi-word bitsets, sorted-array sets of
/// non-word-ordered elements, dynamic-witness functions/maps, reversed-order
/// unions, `Ref` store handles, and malformed inputs.
#[test]
fn cmp_tlc_words_edge_cases() {
    use std::cmp::Ordering;
    use tlx_layout::store::StoreRef;

    let check_all = |s: &Shape, vals: &[Value], require_some_on_ok: bool| {
        let node = LayoutNode::new(s);
        let encs: Vec<Vec<u64>> = vals
            .iter()
            .map(|v| {
                let mut w = vec![0u64; node.words()];
                node.encode(v, &mut w).unwrap_or_else(|m| panic!("encode {v} in {s:?}: {m:?}"));
                w
            })
            .collect();
        for (va, wa) in vals.iter().zip(&encs) {
            for (vb, wb) in vals.iter().zip(&encs) {
                let got = node.cmp_tlc_words(wa, wb);
                let want = tlx_value::order::cmp_tlc(va, vb);
                match (got, want) {
                    (Some(g), Ok(w)) => assert_eq!(g, w, "{va} vs {vb} in {s:?}"),
                    (None, Err(_)) => {}
                    (None, Ok(w)) if !require_some_on_ok => {
                        let _ = w;
                    }
                    (g, w) => panic!("mismatch for {va} vs {vb} in {s:?}: got {g:?}, want {w:?}"),
                }
            }
        }
    };

    // 1. Mixed typed model values + untyped model value + strings (standalone and packed in Record).
    let mut mixed_atoms = vec![
        Value::model_value("a_1"),
        Value::model_value("a_2"),
        Value::model_value("b_1"),
        Value::model_value("plain"),
        Value::str("s1"),
        Value::str("s2"),
    ];
    mixed_atoms.sort();
    let mixed_shape = Shape::Atom(Arc::from(mixed_atoms.clone()));
    check_all(&mixed_shape, &mixed_atoms, true);

    let mut rec_fields =
        vec![(Sym::new("a"), Shape::Bool), (Sym::new("b"), mixed_shape.clone()), (Sym::new("c"), Shape::Int { lo: -2, hi: 2 })];
    rec_fields.sort_by_key(|f| f.0);
    let packed_rec = Shape::Record(Arc::from(rec_fields));
    assert_eq!(LayoutNode::new(&packed_rec).words(), 1, "expected sub-word packed record");
    let rec_vals: Vec<Value> = [false, true]
        .into_iter()
        .flat_map(|b| {
            mixed_atoms.iter().flat_map(move |m| {
                [-2, 0, 2].into_iter().map(move |n| {
                    Value::record(vec![(Sym::new("a"), Value::Bool(b)), (Sym::new("b"), m.clone()), (Sym::new("c"), Value::Int(n))])
                })
            })
        })
        .collect();
    check_all(&packed_rec, &rec_vals, true);

    // 2. Multi-word bitset (130 elements -> 3 words) with differing and equal cardinalities.
    let big_bitset = Shape::Set { elem: Box::new(Shape::Int { lo: 0, hi: 129 }), max_card: 130, witness: SetWitness::Enumerated };
    assert_eq!(LayoutNode::new(&big_bitset).words(), 3);
    let bs_vals: Vec<Value> =
        [vec![], vec![0], vec![64], vec![129], vec![1, 120], vec![2, 70], vec![0, 64, 129], vec![0, 65, 128], vec![1, 64, 128]]
            .into_iter()
            .map(|xs| Value::set_from(xs.into_iter().map(Value::Int).collect()).unwrap())
            .collect();
    check_all(&big_bitset, &bs_vals, true);

    // 3. Sorted-array set of bitsets (raw word order != TLC order: {2, 3} has smaller bitmask than {1, 4}).
    let inner_set = Shape::Set { elem: Box::new(Shape::Int { lo: 0, hi: 12 }), max_card: 13, witness: SetWitness::Enumerated };
    assert!(inner_set.cardinality().unwrap() > tlx_layout::shape::MAX_BITSET_UNIVERSE);
    let outer_set = Shape::Set { elem: Box::new(inner_set), max_card: 3, witness: SetWitness::Enumerated };
    let s14 = Value::set_from(vec![Value::Int(1), Value::Int(4)]).unwrap();
    let s23 = Value::set_from(vec![Value::Int(2), Value::Int(3)]).unwrap();
    let s0 = Value::set_from(vec![Value::Int(0)]).unwrap();
    let outer_vals: Vec<Value> = [
        vec![],
        vec![s14.clone()],
        vec![s23.clone()],
        vec![s14.clone(), s23.clone()],
        vec![s0.clone(), s23.clone()],
        vec![s0.clone(), s14.clone()],
    ]
    .into_iter()
    .map(|xs| Value::set_from(xs).unwrap())
    .collect();
    check_all(&outer_set, &outer_vals, true);

    // 4. Dynamic-witness Fcn and Map (trailing witness word must not affect TLC order).
    let dyn_fcn = Shape::Fcn {
        dom: Arc::from(vec![Value::Int(1), Value::Int(2)]),
        range: Box::new(Shape::Int { lo: 0, hi: 2 }),
        witness: FcnWitness::Dynamic,
        key_variants: Arc::from([]),
    };
    let fcn_vals = vec![
        Value::tuple(vec![Value::Int(0), Value::Int(1)]),
        Value::fcn_rcd_from_pairs(vec![(Value::Int(1), Value::Int(0)), (Value::Int(2), Value::Int(1))]).unwrap(),
        Value::tuple(vec![Value::Int(1), Value::Int(0)]),
        Value::fcn_rcd_from_pairs(vec![(Value::Int(1), Value::Int(1)), (Value::Int(2), Value::Int(0))]).unwrap(),
    ];
    check_all(&dyn_fcn, &fcn_vals, true);

    let dyn_map = Shape::Map {
        key: Box::new(Shape::Int { lo: 1, hi: 3 }),
        range: Box::new(Shape::Int { lo: 0, hi: 2 }),
        max_card: 3,
        witness: FcnWitness::Dynamic,
    };
    let map_vals = vec![
        Value::tuple(vec![]),
        Value::empty_fcn(),
        Value::tuple(vec![Value::Int(1)]),
        Value::fcn_rcd_from_pairs(vec![(Value::Int(1), Value::Int(1))]).unwrap(),
        Value::fcn_rcd_from_pairs(vec![(Value::Int(2), Value::Int(0))]).unwrap(),
        Value::tuple(vec![Value::Int(0), Value::Int(2)]),
        Value::fcn_rcd_from_pairs(vec![(Value::Int(1), Value::Int(0)), (Value::Int(3), Value::Int(1))]).unwrap(),
    ];
    check_all(&dyn_map, &map_vals, true);

    // 5. Unions: reversed arm order ([Bool, Atom(untyped MV)]), [Record, Tuple], [Record, Seq], [Bool, Int].
    let bool_or_mv = Shape::Bool.join(&Shape::Atom(Arc::from(vec![Value::model_value("none")])));
    check_all(&bool_or_mv, &[Value::FALSE, Value::TRUE, Value::model_value("none")], true);

    let rec1 = Shape::Record(Arc::from(vec![(Sym::new("a"), Shape::Int { lo: 0, hi: 1 })]));
    let tup1 = Shape::Tuple(Arc::from(vec![Shape::Int { lo: 0, hi: 1 }]));
    let rec_or_tup = rec1.join(&tup1);
    check_all(
        &rec_or_tup,
        &[
            Value::record(vec![(Sym::new("a"), Value::Int(0))]),
            Value::record(vec![(Sym::new("a"), Value::Int(1))]),
            Value::tuple(vec![Value::Int(0)]),
            Value::tuple(vec![Value::Int(1)]),
        ],
        true,
    );

    let seq2 = Shape::Seq { elem: Box::new(Shape::Int { lo: 0, hi: 1 }), max_len: 2 };
    let rec_or_seq = rec1.join(&seq2);
    check_all(
        &rec_or_seq,
        &[
            Value::record(vec![(Sym::new("a"), Value::Int(0))]),
            Value::tuple(vec![]),
            Value::tuple(vec![Value::Int(0)]),
            Value::tuple(vec![Value::Int(0), Value::Int(1)]),
        ],
        true,
    );

    let bool_or_int = Shape::Bool.join(&Shape::Int { lo: 0, hi: 1 });
    check_all(&bool_or_int, &[Value::FALSE, Value::TRUE, Value::Int(0), Value::Int(1)], true);

    // 6. Store Ref handles.
    let store = StoreRef::new(usize::MAX);
    let ref_shape = Shape::Ref(store);
    check_all(
        &ref_shape,
        &[
            Value::Int(-5),
            Value::Int(7),
            Value::model_value("mv"),
            Value::set_from(vec![Value::Int(1), Value::Int(4)]).unwrap(),
            Value::set_from(vec![Value::Int(2), Value::Int(3)]).unwrap(),
        ],
        true,
    );

    // 6b. Mixed-key Map admitting incomparable key pairs (e.g. <<p1, t_A>> vs <<p1, "x">>)
    // must return None so SYMMETRY falls back to TLC's key-comparison semantics.
    let mut procs = vec![Value::model_value("p1"), Value::model_value("p2")];
    procs.sort();
    let mut mixed_tag = vec![Value::model_value("t_A"), Value::str("x")];
    mixed_tag.sort();
    let mixed_key_map = Shape::Map {
        key: Box::new(Shape::Tuple(Arc::from(vec![Shape::Atom(Arc::from(procs)), Shape::Atom(Arc::from(mixed_tag))]))),
        range: Box::new(Shape::Bool),
        max_card: 4,
        witness: FcnWitness::Enumerated,
    };
    let mixed_map_node = LayoutNode::new(&mixed_key_map);
    let m1 = Value::fcn_rcd_from_pairs(vec![
        (Value::tuple(vec![Value::model_value("p1"), Value::model_value("t_A")]), Value::TRUE),
        (Value::tuple(vec![Value::model_value("p2"), Value::str("x")]), Value::TRUE),
    ])
    .unwrap();
    let m2 = Value::fcn_rcd_from_pairs(vec![
        (Value::tuple(vec![Value::model_value("p1"), Value::str("x")]), Value::TRUE),
        (Value::tuple(vec![Value::model_value("p2"), Value::model_value("t_A")]), Value::TRUE),
    ])
    .unwrap();
    let (mut w1, mut w2) = (vec![0u64; mixed_map_node.words()], vec![0u64; mixed_map_node.words()]);
    mixed_map_node.encode(&m1, &mut w1).unwrap();
    mixed_map_node.encode(&m2, &mut w2).unwrap();
    assert_eq!(mixed_map_node.cmp_tlc_words(&w1, &w2), None);

    // 7. Short/malformed slices return None without panicking.
    let seq_node = LayoutNode::new(&seq2);
    assert_eq!(seq_node.cmp_tlc_words(&[], &[]), None);
    assert_eq!(seq_node.cmp_tlc_words(&[99, 0], &[0, 0]), None);
    assert_eq!(LayoutNode::new(&Shape::Never).cmp_tlc_words(&[], &[]), None);
    assert_eq!(LayoutNode::new(&Shape::Bool).cmp_tlc_words(&[0], &[1]), Some(Ordering::Less));
}

/// `LayoutNode::encode_ref_digested` writes the same words as `encode` outside
/// `Ref` positions and the semantic digest of the interned image at each `Ref`
/// position: exactly the canonical words a fingerprint builds from a handle
/// encoding, without interning the value.
#[test]
fn encode_ref_digested_matches_handle_digests() {
    use tlx_layout::store::StoreRef;

    let store = StoreRef::new(usize::MAX);
    let bag = Value::set_from(vec![Value::Int(1), Value::Int(4)]).unwrap();
    let shape = Shape::Tuple(Arc::from(vec![Shape::Int { lo: 0, hi: 10 }, Shape::Ref(store.clone())]));
    let node = LayoutNode::new(&shape);
    let value = Value::tuple(vec![Value::Int(3), bag.clone()]);
    let mut encoded = vec![0u64; node.words()];
    node.encode(&value, &mut encoded).unwrap();
    let mut digested = vec![0u64; node.words()];
    node.encode_ref_digested(&value, &mut digested).unwrap();
    assert_eq!(digested[0], encoded[0]);
    assert_eq!(digested[1], store.digest(encoded[1]));
    assert_eq!(digested[1], tlx_layout::store::digest_of_value(&bag).unwrap());
    // Long pressure-mode searches digest one Ref value per state/permutation:
    // more operations than the process-wide 16-bit store-id space must not
    // create (or exhaust) any store.
    let ref_node = LayoutNode::new(&Shape::Ref(StoreRef::new(usize::MAX)));
    let mut ref_words = [0u64];
    for i in 0..70_000 {
        ref_node.encode_ref_digested(&Value::Int(i), &mut ref_words).unwrap();
    }
}

#[test]
fn slice_is_orbit_cmp_safe_handles_nested_unions_collections_and_soundness_guards() {
    use tlx_layout::store::{handle_orbit_facts_pin, StoreRef};
    use tlx_value::{Sym, SymAtom};

    let s1 = Sym::new("s1");
    let s2 = Sym::new("s2");
    let s3 = Sym::new("s3");
    let is_moved = |a: SymAtom| matches!(a, SymAtom::Model(m) if m == s1 || m == s2 || m == s3);
    let mut moved_dom = vec![Value::ModelValue(s1), Value::ModelValue(s2)];
    moved_dom.sort();

    let mut mixed_atoms = vec![Value::str("none"), Value::ModelValue(s1), Value::ModelValue(s2), Value::model_value("t_A")];
    mixed_atoms.sort();
    let mixed_union = Shape::Int { lo: 0, hi: 5 }.join(&Shape::Atom(Arc::from(mixed_atoms.clone())));

    let check_slice = |node: &LayoutNode, val: &Value| -> bool {
        let mut words = vec![0u64; node.words()];
        node.encode(val, &mut words).unwrap();
        let mut dyn_cb = |h: u64| {
            let v = tlx_layout::dynval::try_lookup(h).unwrap();
            tlx_value::orbit_cmp::is_orbit_cmp_safe_value_with_layout(&v, &tlx_value::ScalarsetLayout::Plain, &is_moved)
        };
        let mut ref_cb = |store: &StoreRef, h: u64| {
            let pin = store.pin();
            handle_orbit_facts_pin(&pin, 1, h, &is_moved).orbit_cmp_safe
        };
        node.slice_is_orbit_cmp_safe(&words, false, &is_moved, &mut dyn_cb, &mut ref_cb)
    };

    // 1. Moved-domain Fcn into Record holding mixed Union: Int + untyped MV is safe; Int + Str is unsafe.
    let fcn_rec = Shape::Fcn {
        dom: Arc::from(moved_dom.clone()),
        range: Box::new(Shape::Record(Arc::from([(Sym::new("v"), mixed_union.clone())]))),
        witness: FcnWitness::Enumerated,
        key_variants: Arc::from([]),
    };
    let node_fcn_rec = LayoutNode::new(&fcn_rec);
    assert!(!node_fcn_rec.is_orbit_cmp_safe());
    let safe_fcn_rec = Value::fcn_rcd_from_pairs(vec![
        (Value::ModelValue(s1), Value::record(vec![(Sym::new("v"), Value::Int(0))])),
        (Value::ModelValue(s2), Value::record(vec![(Sym::new("v"), Value::ModelValue(s1))])),
    ])
    .unwrap();
    let bad_fcn_rec = Value::fcn_rcd_from_pairs(vec![
        (Value::ModelValue(s1), Value::record(vec![(Sym::new("v"), Value::Int(0))])),
        (Value::ModelValue(s2), Value::record(vec![(Sym::new("v"), Value::str("none"))])),
    ])
    .unwrap();
    assert!(check_slice(&node_fcn_rec, &safe_fcn_rec));
    assert!(!check_slice(&node_fcn_rec, &bad_fcn_rec));

    // 2. Bit-packed mixed Atom inside Record inside moved-domain Fcn: Str + untyped MV is safe; Str + typed MV is unsafe.
    let fcn_packed = Shape::Fcn {
        dom: Arc::from(moved_dom.clone()),
        range: Box::new(Shape::Record(Arc::from([(Sym::new("a"), Shape::Atom(Arc::from(mixed_atoms)))]))),
        witness: FcnWitness::Enumerated,
        key_variants: Arc::from([]),
    };
    let node_fcn_packed = LayoutNode::new(&fcn_packed);
    assert!(!node_fcn_packed.is_orbit_cmp_safe());
    let safe_packed = Value::fcn_rcd_from_pairs(vec![
        (Value::ModelValue(s1), Value::record(vec![(Sym::new("a"), Value::str("none"))])),
        (Value::ModelValue(s2), Value::record(vec![(Sym::new("a"), Value::ModelValue(s1))])),
    ])
    .unwrap();
    let bad_packed = Value::fcn_rcd_from_pairs(vec![
        (Value::ModelValue(s1), Value::record(vec![(Sym::new("a"), Value::str("none"))])),
        (Value::ModelValue(s2), Value::record(vec![(Sym::new("a"), Value::model_value("t_A"))])),
    ])
    .unwrap();
    assert!(check_slice(&node_fcn_packed, &safe_packed));
    assert!(!check_slice(&node_fcn_packed, &bad_packed));

    // 3. Unmoved-domain Fcn permits heterogeneous slots (1 :> 0 @@ 2 :> "none") when !has_int_key.
    let unmoved_fcn = LayoutNode::new(&Shape::Fcn {
        dom: Arc::from([Value::Int(1), Value::Int(2)]),
        range: Box::new(mixed_union.clone()),
        witness: FcnWitness::Enumerated,
        key_variants: Arc::from([]),
    });
    let het_unmoved = Value::fcn_rcd_from_pairs(vec![(Value::Int(1), Value::Int(0)), (Value::Int(2), Value::str("none"))]).unwrap();
    assert!(check_slice(&unmoved_fcn, &het_unmoved));

    // 4. Nested Dyn and Ref inside Record/Tuple at fixed positions vs moved Fcn.
    let store = StoreRef::new(usize::MAX);
    let tup_dyn_ref = LayoutNode::new(&Shape::Tuple(Arc::from([Shape::Dyn, Shape::Ref(store.clone())])));
    let good_tup = Value::tuple(vec![
        Value::fcn_rcd_from_pairs(vec![(Value::ModelValue(s1), Value::Int(1)), (Value::ModelValue(s2), Value::Int(2))]).unwrap(),
        Value::set_from(vec![Value::ModelValue(s1), Value::ModelValue(s2)]).unwrap(),
    ]);
    let bad_tup = Value::tuple(vec![
        Value::fcn_rcd_from_pairs(vec![(Value::ModelValue(s1), Value::Int(1)), (Value::ModelValue(s2), Value::str("bad"))]).unwrap(),
        Value::set_from(vec![Value::ModelValue(s1)]).unwrap(),
    ]);
    assert!(check_slice(&tup_dyn_ref, &good_tup));
    assert!(!check_slice(&tup_dyn_ref, &bad_tup));

    // 5. Dense Map over moved keys with non-safe Union range.
    let mut mv_keys = vec![Value::ModelValue(s1), Value::ModelValue(s2)];
    mv_keys.sort();
    let map_node = LayoutNode::new(&Shape::Map {
        key: Box::new(Shape::Atom(Arc::from(mv_keys))),
        range: Box::new(mixed_union),
        max_card: 2,
        witness: FcnWitness::Enumerated,
    });
    let safe_map =
        Value::fcn_rcd_from_pairs(vec![(Value::ModelValue(s1), Value::Int(1)), (Value::ModelValue(s2), Value::ModelValue(s1))]).unwrap();
    let bad_map =
        Value::fcn_rcd_from_pairs(vec![(Value::ModelValue(s1), Value::Int(1)), (Value::ModelValue(s2), Value::str("none"))]).unwrap();
    assert!(check_slice(&map_node, &safe_map));
    assert!(!check_slice(&map_node, &bad_map));
}

#[test]
fn top_level_packing_12_vars_padding_validation_and_dyn_ref_alignment() {
    use tlx_layout::escape::EscapeLayout;
    use tlx_layout::pack::FieldLoc;
    use tlx_layout::store::StoreRef;

    let atom3 = atoms(&["a", "b", "c"]);
    let int_m2_5 = Shape::Int { lo: -2, hi: 5 }; // span 7 -> 3 bits

    // 1. 12-variable scalar state: 4 Bool (4b) + 4 Atom(3) (8b) + 4 Int(-2..5) (12b) = 24 bits -> 1 u64 word!
    let mut vars12 = Vec::new();
    for _ in 0..4 {
        vars12.push(Shape::Bool);
    }
    for _ in 0..4 {
        vars12.push(atom3.clone());
    }
    for _ in 0..4 {
        vars12.push(int_m2_5.clone());
    }
    let layout12 = Layout::new(vars12);
    assert_eq!(layout12.words, 1, "12 narrow scalar variables must pack into 1 u64 word");
    assert_eq!(layout12.bit_words().len(), 1);
    assert_eq!(layout12.bit_words()[0].1, ((1u64 << 24) - 1) << 40);

    let vals12 = vec![
        Value::TRUE,
        Value::FALSE,
        Value::TRUE,
        Value::FALSE,
        Value::str("a"),
        Value::str("b"),
        Value::str("c"),
        Value::str("b"),
        Value::Int(-2),
        Value::Int(0),
        Value::Int(5),
        Value::Int(-1),
    ];
    let mut encoded = vec![0u64; layout12.words];
    layout12.encode_state(&vals12, &mut encoded).unwrap();
    assert_eq!(layout12.decode_state(&encoded), vals12);
    layout12.validate_words(&encoded).unwrap();
    layout12.validate_canonical_words(&encoded).unwrap();

    // Non-zero tail padding bits must be rejected by validate_canonical_words and validate_words.
    let mut dirty_pad = encoded.clone();
    dirty_pad[0] |= 1u64; // bit 0 is in unused tail padding (bits 0..40)
    assert!(layout12.validate_canonical_words(&dirty_pad).is_err());
    assert!(layout12.validate_words(&dirty_pad).is_err());

    // Out-of-range value reports exact Miss::var_index().
    let mut bad_vals = vals12.clone();
    bad_vals[10] = Value::Int(99);
    let miss = layout12.encode_state(&bad_vals, &mut encoded).unwrap_err();
    assert_eq!(miss.var_index(), Some(10));

    // 2. Mixed Dyn, Ref, 64-element Bitset, and narrow scalars/bitsets:
    //    Dyn, Ref, and 64-element Bitset MUST stay word-aligned; narrow vars pack together.
    let store = StoreRef::new(usize::MAX);
    let bset10 = Shape::Set { elem: Box::new(Shape::Int { lo: 0, hi: 9 }), max_card: 10, witness: SetWitness::Enumerated };
    let bset64 = Shape::Set { elem: Box::new(Shape::Int { lo: 0, hi: 63 }), max_card: 64, witness: SetWitness::Enumerated };
    let mixed = Layout::new(vec![Shape::Bool, Shape::Dyn, bset10.clone(), Shape::Ref(store.clone()), bset64.clone(), int_m2_5.clone()]);
    // Word 0: Bool (1b) + bset10 (10b) + int_m2_5 (3b) = 14b; Words 1,2,3: Dyn, Ref, bset64.
    assert_eq!(mixed.words, 4);
    assert!(matches!(mixed.var_loc(0), FieldLoc::Bits(_)));
    assert!(matches!(mixed.var_loc(2), FieldLoc::Bits(_)));
    assert!(matches!(mixed.var_loc(5), FieldLoc::Bits(_)));
    assert!(matches!(mixed.var_loc(1), FieldLoc::Words(_)), "Dyn must remain word-aligned");
    assert!(matches!(mixed.var_loc(3), FieldLoc::Words(_)), "Ref must remain word-aligned");
    assert!(matches!(mixed.var_loc(4), FieldLoc::Words(_)), "64-bit Bitset must remain word-aligned");

    let mixed_vals = vec![
        Value::TRUE,
        Value::Interval(1, 5),
        Value::set_from(vec![Value::Int(0), Value::Int(4), Value::Int(9)]).unwrap(),
        Value::tuple(vec![Value::Int(7), Value::str("ref")]),
        Value::set_from(vec![Value::Int(0), Value::Int(63)]).unwrap(),
        Value::Int(3),
    ];
    let mut mixed_words = vec![0u64; mixed.words];
    mixed.encode_state(&mixed_vals, &mut mixed_words).unwrap();
    assert_eq!(mixed.decode_state(&mixed_words), mixed_vals);
    mixed.validate_canonical_words(&mixed_words).unwrap();

    // 3. EscapeLayout preserves sibling bits when one variable in a shared packed word escapes.
    let esc_layout = EscapeLayout::new(Arc::new(Layout::new(vec![Shape::Int { lo: 0, hi: 3 }, Shape::Bool, bset10])));
    assert_eq!(esc_layout.layout.words, 1);
    let inline_v = vec![Value::Int(2), Value::TRUE, Value::set_from(vec![Value::Int(1), Value::Int(7)]).unwrap()];
    let escaped_v = vec![Value::Int(999), Value::TRUE, Value::set_from(vec![Value::Int(1), Value::Int(7)]).unwrap()];
    let enc_inline = esc_layout.encode(&inline_v).unwrap();
    let enc_escaped = esc_layout.encode(&escaped_v).unwrap();
    let forced = esc_layout.force_escape(&inline_v).unwrap();
    assert!(!esc_layout.is_escaped(&enc_inline));
    assert!(esc_layout.is_escaped(&enc_escaped));
    assert_eq!(esc_layout.decode(&enc_inline), inline_v);
    assert_eq!(esc_layout.decode(&enc_escaped), escaped_v);
    assert_eq!(esc_layout.decode(&forced), inline_v);
    assert_eq!(esc_layout.key(&forced), esc_layout.key(&enc_inline));
    esc_layout.validate(&enc_inline).unwrap();
    esc_layout.validate(&enc_escaped).unwrap();
    esc_layout.validate(&forced).unwrap();
}

#[test]
fn top_level_packed_layout_transcoder_widening_round_trips() {
    use tlx_layout::pack::FieldLoc;

    let check_transcode = |old: &Layout, new: &Layout, vals: &[Value]| {
        let mut src = vec![0u64; old.words];
        old.encode_state(vals, &mut src).unwrap();
        let mut want = vec![0u64; new.words];
        new.encode_state(vals, &mut want).unwrap();
        let tc = LayoutTranscoder::new(old, new);
        let mut dst = vec![0xdead_beef_cafe_babe_u64; new.words];
        assert!(tc.transcode(&src, &mut dst), "transcode failed for {vals:?}");
        assert_eq!(dst, want, "transcode mismatch for {vals:?}");
        new.validate_canonical_words(&dst).unwrap();
        assert_eq!(new.decode_state(&dst), vals);

        let mut dst_u = vec![0xaaaa_bbbb_cccc_dddd_u64; new.words];
        // SAFETY: `src` was produced by `old.encode_state` above.
        assert!(unsafe { tc.transcode_unchecked(&src, &mut dst_u) });
        assert_eq!(dst_u, want);
    };

    // (a) Widen one Int { 0..3 } inside a 4-variable shared word to Int { 0..1000 } (stays packed)
    //     and to full-64-bit Int (moves to word-aligned, exercising CopyMasked on remaining vars).
    let old_a = Layout::new(vec![Shape::Bool, Shape::Int { lo: 0, hi: 3 }, Shape::Int { lo: -1, hi: 2 }, atoms(&["x", "y", "z"])]);
    assert_eq!(old_a.words, 1);
    let mid_a = Layout::new(vec![Shape::Bool, Shape::Int { lo: 0, hi: 1000 }, Shape::Int { lo: -1, hi: 2 }, atoms(&["x", "y", "z"])]);
    assert_eq!(mid_a.words, 1);
    let wide_a =
        Layout::new(vec![Shape::Bool, Shape::Int { lo: i64::MIN, hi: i64::MAX }, Shape::Int { lo: -1, hi: 2 }, atoms(&["x", "y", "z"])]);
    assert_eq!(wide_a.words, 2);
    assert!(matches!(wide_a.var_loc(1), FieldLoc::Words(_)));
    let vals_a = vec![Value::TRUE, Value::Int(3), Value::Int(-1), Value::str("z")];
    check_transcode(&old_a, &mid_a, &vals_a);
    check_transcode(&old_a, &wide_a, &vals_a);
    check_transcode(&mid_a, &wide_a, &vals_a);

    // (b) Widen one Atom variable inside a shared word to Shape::Dyn (and verify CopyMasked clears vacated bits).
    let old_b = Layout::new(vec![Shape::Bool, Shape::Int { lo: 0, hi: 7 }, atoms(&["p1", "p2", "p3"])]);
    assert_eq!(old_b.words, 1);
    let new_b = Layout::new(vec![Shape::Bool, Shape::Int { lo: 0, hi: 7 }, Shape::Dyn]);
    assert_eq!(new_b.words, 2);
    assert!(matches!(new_b.var_loc(2), FieldLoc::Words(_)));
    check_transcode(&old_b, &new_b, &[Value::TRUE, Value::Int(6), Value::str("p3")]);

    // (c) Widen a 10-element Bitset (packed with a Bool) to:
    //     - 64-element word-aligned Bitset (same lo and shifted lo)
    //     - multi-word sorted Set (Int 0..5000)
    let bset10 = Shape::Set { elem: Box::new(Shape::Int { lo: 0, hi: 9 }), max_card: 10, witness: SetWitness::Enumerated };
    let bset64 = Shape::Set { elem: Box::new(Shape::Int { lo: 0, hi: 63 }), max_card: 64, witness: SetWitness::Enumerated };
    let bset64_shifted = Shape::Set { elem: Box::new(Shape::Int { lo: -4, hi: 59 }), max_card: 64, witness: SetWitness::Enumerated };
    let sorted_set = Shape::Set { elem: Box::new(Shape::Int { lo: 0, hi: 5000 }), max_card: 10, witness: SetWitness::Enumerated };
    let old_c = Layout::new(vec![bset10, Shape::Bool, Shape::Int { lo: 0, hi: 7 }]);
    assert_eq!(old_c.words, 1);
    assert!(matches!(old_c.var_loc(0), FieldLoc::Bits(_)));

    let new_c64 = Layout::new(vec![bset64, Shape::Bool, Shape::Int { lo: 0, hi: 7 }]);
    assert_eq!(new_c64.words, 2);
    assert!(matches!(new_c64.var_loc(0), FieldLoc::Words(_)));

    let new_c64_shift = Layout::new(vec![bset64_shifted, Shape::Bool, Shape::Int { lo: 0, hi: 7 }]);
    assert_eq!(new_c64_shift.words, 2);

    let new_csorted = Layout::new(vec![sorted_set, Shape::Bool, Shape::Int { lo: 0, hi: 7 }]);
    assert!(matches!(new_csorted.var_loc(0), FieldLoc::Words(_)));

    let vals_c = vec![Value::set_from(vec![Value::Int(0), Value::Int(3), Value::Int(9)]).unwrap(), Value::TRUE, Value::Int(5)];
    check_transcode(&old_c, &new_c64, &vals_c);
    check_transcode(&old_c, &new_c64_shift, &vals_c);
    check_transcode(&old_c, &new_csorted, &vals_c);

    // (d) Atom bitset widening (3 atoms -> 5 atoms) inside a packed word.
    let old_ab = Layout::new(vec![
        Shape::Set { elem: Box::new(atoms(&["a", "c", "e"])), max_card: 3, witness: SetWitness::Enumerated },
        Shape::Bool,
    ]);
    let new_ab = Layout::new(vec![
        Shape::Set { elem: Box::new(atoms(&["a", "b", "c", "d", "e"])), max_card: 5, witness: SetWitness::Enumerated },
        Shape::Bool,
    ]);
    assert_eq!(old_ab.words, 1);
    assert_eq!(new_ab.words, 1);
    check_transcode(&old_ab, &new_ab, &[Value::set_from(vec![Value::str("a"), Value::str("e")]).unwrap(), Value::TRUE]);
}

#[test]
fn cap_shape_words_is_monotone_idempotent_and_bounded() {
    use tlx_layout::infer::{cap_layout_words_with, cap_shape_words, MAX_SLOT_WORDS, MAX_STATE_WORDS};
    use tlx_layout::layout::{state_words, words};
    use tlx_layout::shape::FcnWitness;

    fn assert_all_nodes_bounded(s: &Shape, cap: usize) {
        let limit = cap.max(1);
        assert!(words(s) <= limit, "shape node exceeded cap {limit}: {} words ({s:?})", words(s));
        s.for_each_child(|c| assert_all_nodes_bounded(c, cap));
    }

    let int_wide = Shape::Int { lo: i64::MIN, hi: i64::MAX };

    // 1. Nested Seq(Seq(Int)) exceeding cap degrades monotonically.
    let inner_seq = Shape::Seq { elem: Box::new(int_wide.clone()), max_len: 100 };
    let nested_seq = Shape::Seq { elem: Box::new(inner_seq), max_len: 300 };
    assert!(words(&nested_seq) > MAX_SLOT_WORDS);
    let capped_nested = cap_shape_words(&nested_seq, MAX_SLOT_WORDS);
    assert_all_nodes_bounded(&capped_nested, MAX_SLOT_WORDS);
    assert_eq!(cap_shape_words(&capped_nested, MAX_SLOT_WORDS), capped_nested, "idempotent");
    let sample_nested = Value::tuple(vec![Value::tuple(vec![Value::Int(1), Value::Int(2)]), Value::tuple(vec![Value::Int(3)])]);
    assert!(nested_seq.contains(&sample_nested));
    assert!(capped_nested.contains(&sample_nested), "monotonicity on nested Seq(Seq(Int))");

    // 2. Wide Fcn(1..10000, Int) degrades to Dyn; Fcn(1..100, Seq(Int, 200)) shrinks range while preserving outer Fcn.
    let dom_10k: Arc<[Value]> = (1..=10_000i64).map(Value::Int).collect();
    let fcn_10k =
        Shape::Fcn { dom: dom_10k, range: Box::new(int_wide.clone()), witness: FcnWitness::Interval, key_variants: Arc::from([]) };
    assert!(words(&fcn_10k) > MAX_SLOT_WORDS);
    let capped_10k = cap_shape_words(&fcn_10k, MAX_SLOT_WORDS);
    assert_eq!(capped_10k, Shape::Dyn);
    assert_eq!(cap_shape_words(&capped_10k, MAX_SLOT_WORDS), capped_10k);

    let dom_100: Arc<[Value]> = (1..=100i64).map(Value::Int).collect();
    let fcn_nested = Shape::Fcn {
        dom: dom_100.clone(),
        range: Box::new(Shape::Seq { elem: Box::new(int_wide.clone()), max_len: 200 }),
        witness: FcnWitness::Interval,
        key_variants: Arc::from([]),
    };
    assert!(words(&fcn_nested) > MAX_SLOT_WORDS);
    let capped_fcn_nested = cap_shape_words(&fcn_nested, MAX_SLOT_WORDS);
    assert_all_nodes_bounded(&capped_fcn_nested, MAX_SLOT_WORDS);
    assert_eq!(cap_shape_words(&capped_fcn_nested, MAX_SLOT_WORDS), capped_fcn_nested);
    assert!(
        matches!(&capped_fcn_nested, Shape::Fcn { dom, range, .. } if dom.len() == 100 && **range == Shape::Dyn),
        "expected outer Fcn preserved with Dyn range, got {capped_fcn_nested:?}"
    );
    let sample_fcn =
        Value::fcn_with_dom(dom_100.iter().map(|k| (k.clone(), Value::tuple(vec![Value::Int(7)]))).collect(), tlx_value::FcnDom::Interval);
    assert!(fcn_nested.contains(&sample_fcn));
    assert!(capped_fcn_nested.contains(&sample_fcn), "monotonicity on Fcn(1..100, Seq)");

    // 3. Non-bitset Set of tuples with large max_card degrades monotonically while compact bitset stays untouched.
    let pair = Shape::Tuple(Arc::from([int_wide.clone(), int_wide.clone()]));
    let big_set = Shape::Set { elem: Box::new(pair), max_card: 1500, witness: SetWitness::Enumerated };
    assert!(words(&big_set) > MAX_SLOT_WORDS);
    let capped_set = cap_shape_words(&big_set, MAX_SLOT_WORDS);
    assert_all_nodes_bounded(&capped_set, MAX_SLOT_WORDS);
    assert_eq!(cap_shape_words(&capped_set, MAX_SLOT_WORDS), capped_set);
    let sample_set = Value::set_from(vec![Value::tuple(vec![Value::Int(1), Value::Int(2)])]).unwrap();
    assert!(big_set.contains(&sample_set));
    assert!(capped_set.contains(&sample_set));

    let compact_bitset = Shape::Set { elem: Box::new(Shape::Int { lo: 0, hi: 63 }), max_card: 64, witness: SetWitness::Enumerated };
    assert_eq!(cap_shape_words(&compact_bitset, MAX_SLOT_WORDS), compact_bitset, "compact bitsets stay flat");

    // 4. 20-field Record: mixed scalar + wide fields keeps scalar fields inline and downgrades widest fields to Dyn.
    let mut rec_fields: Vec<(Sym, Shape)> = Vec::new();
    for i in 0..20 {
        let name = Sym::new(&format!("f{i:02}"));
        let field_shape = if i == 5 || i == 15 { Shape::Seq { elem: Box::new(int_wide.clone()), max_len: 700 } } else { int_wide.clone() };
        rec_fields.push((name, field_shape));
    }
    let big_rec = Shape::Record(rec_fields.clone().into());
    assert!(words(&big_rec) > MAX_SLOT_WORDS);
    let capped_rec = cap_shape_words(&big_rec, MAX_SLOT_WORDS);
    assert_all_nodes_bounded(&capped_rec, MAX_SLOT_WORDS);
    assert_eq!(cap_shape_words(&capped_rec, MAX_SLOT_WORDS), capped_rec);
    match &capped_rec {
        Shape::Record(fs) => {
            assert_eq!(fs.len(), 20);
            // At least one of the two 701-word fields downgraded to Dyn while all 18 scalar fields stayed Int.
            assert!(fs.iter().filter(|(_, s)| *s == Shape::Dyn).count() == 1, "{fs:?}");
            assert_eq!(fs[0].1, int_wide, "scalar sibling field must stay inline");
        }
        other => panic!("expected Record with downgraded wide field, got {other:?}"),
    }
    let sample_rec = Value::record(
        rec_fields
            .iter()
            .enumerate()
            .map(|(i, (k, _))| (*k, if i == 5 || i == 15 { Value::tuple(vec![Value::Int(i as i64)]) } else { Value::Int(i as i64) }))
            .collect(),
    );
    assert!(big_rec.contains(&sample_rec));
    assert!(capped_rec.contains(&sample_rec), "monotonicity on 20-field Record");

    // 5. Total state cap across 8 wide variables (8 * 701 = 5608 > MAX_STATE_WORDS = 4096).
    let mut vars: Vec<Shape> = (0..8).map(|_| Shape::Seq { elem: Box::new(int_wide.clone()), max_len: 700 }).collect();
    let mut defs: Vec<Shape> = vec![Shape::Seq { elem: Box::new(int_wide.clone()), max_len: 2000 }];
    cap_layout_words_with(&mut vars, &mut defs, MAX_SLOT_WORDS, MAX_STATE_WORDS);
    assert!(state_words(&vars) <= MAX_STATE_WORDS, "state_words {} > {MAX_STATE_WORDS}", state_words(&vars));
    assert!(words(&defs[0]) <= MAX_SLOT_WORDS, "def words {} > {MAX_SLOT_WORDS}", words(&defs[0]));
    let snap_vars = vars.clone();
    let snap_defs = defs.clone();
    cap_layout_words_with(&mut vars, &mut defs, MAX_SLOT_WORDS, MAX_STATE_WORDS);
    assert_eq!((vars, defs), (snap_vars, snap_defs), "cap_layout_words must be idempotent");

    // 6. Wide 10,000-child Tuple and Record of multi-word records: must
    //    short-circuit infeasible caps in O(n) without quadratic cloning.
    let multi_rec =
        Shape::Record(vec![(Sym::new("a"), int_wide.clone()), (Sym::new("b"), int_wide.clone()), (Sym::new("c"), int_wide.clone())].into());
    let huge_tuple = Shape::Tuple(vec![multi_rec.clone(); 10_000].into());
    assert_eq!(cap_shape_words(&huge_tuple, MAX_SLOT_WORDS), Shape::Dyn);

    let huge_rec = Shape::Record((0..10_000).map(|i| (Sym::new(&format!("k{i:05}")), multi_rec.clone())).collect());
    assert_eq!(cap_shape_words(&huge_rec, MAX_SLOT_WORDS), Shape::Dyn);

    // Feasible wide tuple (500 children: 400 packed Bools + 100 multi-word Seq(Int, 20)):
    // batched downgrade keeps all 400 packed Bools and degrades only the excess widest Seqs.
    let small_seq = Shape::Seq { elem: Box::new(int_wide.clone()), max_len: 20 }; // 21 words each
    let mut mixed_elems = vec![Shape::Bool; 400]; // 400 bits -> 7 packed words
    mixed_elems.extend(std::iter::repeat_n(small_seq, 100)); // 100 * 21 = 2100 words
    let mixed_tuple = Shape::Tuple(mixed_elems.into());
    let capped_mixed = cap_shape_words(&mixed_tuple, MAX_SLOT_WORDS);
    assert_all_nodes_bounded(&capped_mixed, MAX_SLOT_WORDS);
    assert_eq!(cap_shape_words(&capped_mixed, MAX_SLOT_WORDS), capped_mixed);
    match &capped_mixed {
        Shape::Tuple(es) => {
            assert_eq!(es.len(), 500);
            assert!(es[..400].iter().all(|s| *s == Shape::Bool), "packed Bool prefix must stay inline");
            assert!(es[400..].iter().any(|s| matches!(s, Shape::Seq { .. })), "fitting Seq children stay inline");
            assert!(es[400..].contains(&Shape::Dyn), "excess Seq children downgrade to Dyn");
        }
        other => panic!("expected capped Tuple, got {other:?}"),
    }
}
