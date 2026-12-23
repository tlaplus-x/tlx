#![allow(dead_code)]

use std::sync::Arc;

use tlx_layout::{FcnWitness, SetWitness, Shape};
use tlx_value::{Sym, Value};

pub fn int(n: i64) -> Value {
    Value::Int(n)
}

pub fn st(s: &str) -> Value {
    Value::str(s)
}

pub fn mv(s: &str) -> Value {
    Value::model_value(s)
}

pub fn set(mut es: Vec<Value>) -> Value {
    es.sort();
    es.dedup();
    Value::Set(Arc::from(es))
}

pub fn tup(es: Vec<Value>) -> Value {
    Value::tuple(es)
}

pub fn rec(fs: &[(&str, Value)]) -> Value {
    Value::record(fs.iter().map(|(k, v)| (Sym::new(k), v.clone())).collect())
}

pub fn fcn(ps: Vec<(Value, Value)>) -> Value {
    Value::fcn_from_pairs(ps).unwrap()
}

pub fn fcn_rcd(ps: Vec<(Value, Value)>) -> Value {
    Value::fcn_rcd_from_pairs(ps).unwrap()
}

pub fn sint(lo: i64, hi: i64) -> Shape {
    Shape::Int { lo, hi }
}

pub fn satom(mut vs: Vec<Value>) -> Shape {
    vs.sort();
    vs.dedup();
    Shape::Atom(Arc::from(vs))
}

pub fn sset(elem: Shape, max_card: usize) -> Shape {
    Shape::Set { elem: Box::new(elem), max_card, witness: SetWitness::Enumerated }
}

pub fn sseq(elem: Shape, max_len: usize) -> Shape {
    Shape::Seq { elem: Box::new(elem), max_len }
}

pub fn stup(es: Vec<Shape>) -> Shape {
    Shape::Tuple(Arc::from(es))
}

pub fn srec(fs: &[(&str, Shape)]) -> Shape {
    let mut fs: Vec<(Sym, Shape)> = fs.iter().map(|(k, s)| (Sym::new(k), s.clone())).collect();
    fs.sort_by_key(|f| f.0);
    Shape::Record(Arc::from(fs))
}

pub fn sfcn(mut dom: Vec<Value>, range: Shape) -> Shape {
    dom.sort();
    Shape::Fcn { dom: Arc::from(dom), range: Box::new(range), witness: FcnWitness::Enumerated, key_variants: Arc::from([]) }
}

pub fn smap(key: Shape, range: Shape, max_card: usize) -> Shape {
    Shape::Map { key: Box::new(key), range: Box::new(range), max_card, witness: FcnWitness::Enumerated }
}
