//! Shape registry for typed lowering: `ShapeId` ↔ `Shape`, word sizes and
//! the layout of state variables.

use std::collections::HashMap;
use std::ops::Range;
use std::sync::{Arc, OnceLock};

use tlx_layout::layout::{words, MapDims, SortedMapDims};
use tlx_layout::{Layout, LayoutNode, Shape};

use tlx_value::plan::{Absent, Witness};

use crate::ir::{MapPutPlan, ShapeId, SortedMapPutPlan, Ty};

/// Canonical non-empty witness for a `Shape::Map` whose key universe is `key`
/// (`Record` when string keys exist, else `Tuple`).
pub(crate) fn map_canonical_witness(key: &Shape) -> Witness {
    fn has_str_keys(s: &Shape) -> bool {
        match s {
            Shape::Atom(vs) => vs.iter().any(|v| matches!(v, tlx_value::Value::Str(_))),
            Shape::Union(arms) => arms.iter().any(has_str_keys),
            _ => false,
        }
    }
    if has_str_keys(key) {
        Witness::Record
    } else {
        Witness::Tuple
    }
}

#[derive(Clone, Debug)]
pub struct Typing {
    pub layout: Arc<Layout>,
    shapes: Vec<Shape>,
    words: Vec<u32>,
    /// Layout tree of each shape (built on first use).
    nodes: Vec<OnceLock<Arc<LayoutNode>>>,
    ids: HashMap<Shape, ShapeId>,
    /// Shape of each state variable.
    pub var_sid: Vec<ShapeId>,
    /// Shapes of materialized 0-ary state-level definitions.
    pub def_sid: HashMap<tlx_sema::hir::DefId, ShapeId>,
    /// Compiled functions (`ExprKind::Call`).
    pub funcs: Vec<crate::ir::FnDef>,
    /// Shapes with ids below this are those of the state variables and
    /// materialized definitions and their nested shapes (registered first):
    /// the shapes whose values the layout functions encode and transcode.
    layout_shapes: usize,
    /// The run's value store shape (`Shape::Ref`), if the layout has one.
    ref_sid: Option<ShapeId>,
    /// The verification of the layout and of `funcs` (`verify::verified`):
    /// every backend verifies each action, predicate and host region against
    /// it, so it is computed once; `funcs_changed` resets it.
    verified: OnceLock<Arc<crate::verify::Verified>>,
}

impl Typing {
    pub fn new(layout: Arc<Layout>) -> Typing {
        let mut t = Typing {
            layout: layout.clone(),
            shapes: Vec::new(),
            words: Vec::new(),
            nodes: Vec::new(),
            ids: HashMap::new(),
            var_sid: Vec::new(),
            def_sid: HashMap::new(),
            funcs: Vec::new(),
            layout_shapes: 0,
            ref_sid: None,
            verified: OnceLock::new(),
        };
        t.var_sid = layout.vars.iter().map(|s| t.id(s)).collect();
        // Register nested shapes too, so constant values can reuse the
        // state's atom universes and integer ranges.
        for s in layout.vars.iter() {
            t.register_nested(s);
        }
        t.layout_shapes = t.shapes.len();
        t.ref_sid = t.find_ref();
        t
    }

    /// The id of the `Shape::Ref` of the registered shapes: a run has one
    /// value store, so at most one such shape (`Shape` equality is the
    /// store's identity); panics on two.
    fn find_ref(&self) -> Option<ShapeId> {
        let mut refs = self.shapes.iter().enumerate().filter_map(|(i, s)| match s {
            Shape::Ref(st) => Some((i as ShapeId, st)),
            _ => None,
        });
        let (first, a) = refs.next()?;
        if let Some((_, b)) = refs.next() {
            panic!("value store handles of two stores in one run ({:?}, {:?})", a.0, b.0);
        }
        Some(first)
    }

    /// The id of the run's value store shape (`Shape::Ref`), if the layout
    /// (or a materialized definition) has one.
    pub fn ref_sid(&self) -> Option<ShapeId> {
        self.ref_sid
    }

    /// The run's value store, if the layout has one.
    pub fn ref_store(&self) -> Option<tlx_layout::store::StoreRef> {
        match self.shape(self.ref_sid?) {
            Shape::Ref(s) => Some(s.clone()),
            _ => None,
        }
    }

    /// The cached verification (see `verified`).
    pub(crate) fn verified_cache(&self) -> &OnceLock<Arc<crate::verify::Verified>> {
        &self.verified
    }

    /// `funcs` changed: the cached verification no longer applies.
    pub(crate) fn funcs_changed(&mut self) {
        self.verified = OnceLock::new();
    }

    /// With materialized definitions of the given shapes.
    pub fn with_defs(layout: Arc<Layout>, defs: &[(tlx_sema::hir::DefId, Shape)]) -> Typing {
        let mut t = Typing::new(layout);
        for (d, s) in defs {
            t.register_nested(s);
            let sid = t.id(s);
            t.def_sid.insert(*d, sid);
        }
        t.layout_shapes = t.shapes.len();
        t.ref_sid = t.find_ref();
        t
    }

    /// Whether shape `id` is (nested in) the shape of a state variable or
    /// materialized definition. Other shapes are those of intermediate
    /// values (e.g. the parameters of compiled functions), which the layout
    /// functions never encode.
    pub fn in_layout(&self, id: ShapeId) -> bool {
        (id as usize) < self.layout_shapes
    }

    fn register_nested(&mut self, s: &Shape) {
        self.id(s);
        s.for_each_child(|c| self.register_nested(c));
        if let Shape::Map { key, max_card, .. } = s {
            if map_dims(s).is_some() {
                self.id(&map_domain_shape(key));
            } else if sorted_map_dims(s).is_some() && tlx_layout::layout::bitset_universe(key).is_none() {
                self.id(&sorted_map_domain_shape(key, *max_card));
            }
        }
    }

    /// The plan of an update of a map of type `ty` (`ExprKind::MapPut`):
    /// for an EXCEPT (`Absent::Unchanged`), the ranks rejected on missing-key
    /// lookups when the map is canonical (`Interval`, or `Dynamic` with
    /// witness word 0); for an insert (`Absent::Insert`), `insert_witness`
    /// sets the trailing witness word of a `Dynamic` map.
    pub(crate) fn map_put_plan(&self, ty: Ty, absent: Absent, insert_witness: Option<u64>) -> MapPutPlan {
        fn push(out: &mut Vec<Range<u64>>, range: Range<u64>) {
            if let Some(last) = out.last_mut().filter(|r| r.end == range.start) {
                last.end = range.end;
            } else if !range.is_empty() {
                out.push(range);
            }
        }
        fn collect(s: &Shape, witness: Witness, base: u64, out: &mut Vec<Range<u64>>) {
            let admitted = witness.key_type();
            match s {
                Shape::Int { .. } if witness == Witness::Tuple => {}
                Shape::Atom(values) => {
                    for (i, v) in values.iter().enumerate() {
                        if !admitted.admits(v) {
                            let start = base + i as u64;
                            push(out, start..start + 1);
                        }
                    }
                }
                Shape::Union(arms) => {
                    let mut base = base;
                    for arm in arms.iter() {
                        collect(arm, witness, base, out);
                        base += arm.cardinality().expect("finite map keys");
                    }
                }
                _ => push(out, base..base + s.cardinality().expect("finite map keys")),
            }
        }
        let mut reject_when_empty = Vec::new();
        let mut reject_when_canonical = Vec::new();
        if let (Absent::Unchanged, Ty::Enc(sid)) = (absent, ty) {
            let s = self.shape(sid);
            if map_dims(s).is_some() {
                if let Shape::Map { key, witness, .. } = s {
                    match witness {
                        tlx_layout::FcnWitness::Enumerated => {}
                        tlx_layout::FcnWitness::Interval => {
                            collect(key, Witness::Tuple, 0, &mut reject_when_canonical);
                        }
                        tlx_layout::FcnWitness::Dynamic => {
                            collect(key, Witness::Tuple, 0, &mut reject_when_empty);
                            collect(key, map_canonical_witness(key), 0, &mut reject_when_canonical);
                        }
                    }
                }
            }
        }
        MapPutPlan {
            absent,
            insert_witness: (absent == Absent::Insert).then_some(insert_witness).flatten(),
            reject_when_empty: reject_when_empty.into(),
            reject_when_canonical: reject_when_canonical.into(),
        }
    }

    /// The plan of an update of a sorted map (`ExprKind::SortedMapPut`), or
    /// `None` if a dynamic-witness EXCEPT cannot be decided uniformly by key shape.
    pub(crate) fn sorted_map_put_plan(
        &self,
        ty: Ty,
        absent: Absent,
        overwrite: bool,
        insert_witness: Option<u64>,
    ) -> Option<SortedMapPutPlan> {
        let Ty::Enc(sid) = ty else { return None };
        let s = self.shape(sid);
        sorted_map_dims(s)?;
        let Shape::Map { key, witness, .. } = s else { return None };
        if absent == Absent::Insert {
            return Some(SortedMapPutPlan { absent, overwrite, insert_witness, reject_when_empty: false, reject_when_canonical: false });
        }
        let (reject_when_empty, reject_when_canonical) = match witness {
            tlx_layout::FcnWitness::Enumerated => (false, false),
            tlx_layout::FcnWitness::Interval => match &**key {
                Shape::Int { .. } => (false, false),
                _ => return None,
            },
            tlx_layout::FcnWitness::Dynamic => match &**key {
                Shape::Int { .. } => (false, false),
                Shape::Atom(vs) if vs.iter().all(|v| matches!(v, tlx_value::Value::Str(_))) => (true, false),
                Shape::Atom(vs) if vs.iter().all(|v| !matches!(v, tlx_value::Value::Str(_))) => (true, false),
                Shape::Atom(_) => return None,
                // Non-scalar keys (`Record`, `Tuple`, `Seq`, `Set`, `Union(Record|Tuple)`, ...):
                // `w == 0` only occurs on canonical empty `<<>>`, never on non-empty functions.
                _ => (true, false),
            },
        };
        Some(SortedMapPutPlan { absent, overwrite: false, insert_witness: None, reject_when_empty, reject_when_canonical })
    }

    pub fn id(&mut self, s: &Shape) -> ShapeId {
        if let Some(&id) = self.ids.get(s) {
            return id;
        }
        let id = self.shapes.len() as ShapeId;
        self.shapes.push(s.clone());
        self.words.push(u32::try_from(words(s)).unwrap_or(u32::MAX));
        self.nodes.push(OnceLock::new());
        self.ids.insert(s.clone(), id);
        id
    }

    /// Id of an already registered shape.
    pub fn lookup(&self, s: &Shape) -> Option<ShapeId> {
        self.ids.get(s).copied()
    }

    pub fn shape(&self, id: ShapeId) -> &Shape {
        &self.shapes[id as usize]
    }

    /// The layout tree of shape `id` (for encoding, decoding and ranking
    /// values of that shape).
    pub fn node(&self, id: ShapeId) -> &LayoutNode {
        self.nodes[id as usize].get_or_init(|| Arc::new(LayoutNode::new(&self.shapes[id as usize])))
    }

    pub fn num_shapes(&self) -> usize {
        self.shapes.len()
    }

    pub fn words(&self, id: ShapeId) -> u32 {
        self.words[id as usize]
    }

    pub fn var_ty(&self, v: usize) -> Ty {
        Ty::Enc(self.var_sid[v])
    }

    pub fn var_loc(&self, v: usize) -> tlx_layout::pack::FieldLoc {
        self.layout.var_loc(v)
    }

    /// Word range of word-aligned variable `v` (`None` if bit-packed).
    pub fn var_word_range(&self, v: usize) -> Option<Range<usize>> {
        self.layout.var_word_range(v)
    }
}

/// A maximal run of pure `UNCHANGED` variable assignments
/// (`Stmt::Assign { var, value: Var(var), body }`) with packed bitfields
/// coalesced per shared `u64` word.
pub(crate) struct UnchangedRun<'a> {
    pub(crate) vars: Vec<usize>,
    pub(crate) words: Vec<(usize, &'a crate::ir::Expr)>,
    /// `(rep_var, word_index, combined_mask, covers_entire_packed_word)`.
    pub(crate) packed: Vec<(usize, usize, u64, bool)>,
    pub(crate) rest: &'a crate::ir::Stmt,
}

/// Collect a maximal consecutive run of pure `UNCHANGED` assignments starting
/// at `s` when at least one packed (`FieldLoc::Bits`) variable is present.
pub(crate) fn collect_unchanged_run<'a>(
    ty: &Typing,
    mut s: &'a crate::ir::Stmt,
    skip_expr: impl Fn(&'a crate::ir::Expr) -> bool,
) -> Option<UnchangedRun<'a>> {
    use crate::ir::{ExprKind, Stmt};
    use tlx_layout::pack::FieldLoc;

    let mut vars = Vec::new();
    let mut words = Vec::new();
    let mut packed: Vec<(usize, usize, u64, bool)> = Vec::new();
    while let Stmt::Assign { var, value, body } = s {
        let i = *var as usize;
        let is_unchanged = matches!(&*value.kind, ExprKind::Var(u) if *u == *var)
            && value.ty == Ty::Enc(ty.var_sid[i])
            && !skip_expr(value)
            && !vars.contains(&i);
        if !is_unchanged {
            break;
        }
        vars.push(i);
        match ty.var_loc(i) {
            FieldLoc::Words(_) => words.push((i, value)),
            FieldLoc::Bits(pos) => {
                let m = pos.shifted_mask();
                if let Some(entry) = packed.iter_mut().find(|e| e.1 == pos.word) {
                    entry.2 |= m;
                } else {
                    packed.push((i, pos.word, m, false));
                }
            }
        }
        s = body;
    }
    if packed.is_empty() {
        return None;
    }
    for entry in &mut packed {
        entry.3 = ty.layout.packed_word_mask(entry.1) == Some(entry.2);
    }
    Some(UnchangedRun { vars, words, packed, rest: s })
}

/// The encoding of dense map shape `s` (None: not a dense map shape).
pub fn map_dims(s: &Shape) -> Option<MapDims> {
    MapDims::of(s)
}

/// The encoding of sorted-array map shape `s` (None: not a sorted map shape).
pub fn sorted_map_dims(s: &Shape) -> Option<SortedMapDims> {
    SortedMapDims::of(s)
}

pub(crate) fn scalar_arm(arms: &[Shape], ty: Ty) -> Option<(usize, i64, i64)> {
    arms.iter().enumerate().find_map(|(index, arm)| match (ty, arm) {
        (Ty::Int, Shape::Int { lo, hi }) => Some((index, *lo, *hi)),
        (Ty::Bool, Shape::Bool) => Some((index, 0, 1)),
        _ => None,
    })
}

/// The shape of `DOMAIN m` for dense maps with keys of shape `key`: a bitset
/// over the key universe (the prefix of the map's encoding).
pub fn map_domain_shape(key: &Shape) -> Shape {
    let u = key.cardinality().expect("map key universe") as usize;
    Shape::Set { elem: Box::new(key.clone()), max_card: u, witness: tlx_layout::SetWitness::Enumerated }
}

/// The shape of `DOMAIN m` for sorted maps with keys of shape `key` and
/// bounded cardinality `max_card`.
pub fn sorted_map_domain_shape(key: &Shape, max_card: usize) -> Shape {
    Shape::Set { elem: Box::new(key.clone()), max_card, witness: tlx_layout::SetWitness::Enumerated }
}

/// Feed a length-prefixed UTF-8 string into a structural digest hasher.
#[inline]
pub(crate) fn hash_str<H: std::hash::Hasher>(h: &mut H, s: &str) {
    h.write_u64(s.len() as u64);
    h.write(s.as_bytes());
}

/// Feed a `FcnDom` tag into a structural digest hasher (`CODE-13`).
#[inline]
fn hash_fcn_dom<H: std::hash::Hasher>(h: &mut H, dom: tlx_value::FcnDom) {
    h.write_u8(match dom {
        tlx_value::FcnDom::Enumerated => 0,
        tlx_value::FcnDom::Interval => 1,
    });
}

/// Feed a `LazySet` structure into `h`, delegating child `Value`s to `on_val`.
fn hash_lazy_set<H: std::hash::Hasher>(h: &mut H, ls: &tlx_value::LazySet, mut on_val: impl FnMut(&mut H, &tlx_value::Value)) {
    use tlx_value::LazySet as L;
    match ls {
        L::Enum(es) => {
            h.write_u8(0);
            h.write_u64(es.len() as u64);
            for e in es.iter() {
                on_val(h, e);
            }
        }
        L::Product(es) => {
            h.write_u8(1);
            h.write_u64(es.len() as u64);
            for e in es.iter() {
                on_val(h, e);
            }
        }
        L::Subset(s) => {
            h.write_u8(2);
            on_val(h, s);
        }
        L::Seq(s) => {
            h.write_u8(3);
            on_val(h, s);
        }
        L::Union(s) => {
            h.write_u8(4);
            on_val(h, s);
        }
        L::KSubset(k, s) => {
            h.write_u8(5);
            h.write_u64(*k as u64);
            on_val(h, s);
        }
        L::FcnSet(d, r) => {
            h.write_u8(6);
            on_val(h, d);
            on_val(h, r);
        }
        L::Cup(d, r) => {
            h.write_u8(7);
            on_val(h, d);
            on_val(h, r);
        }
        L::Cap(d, r) => {
            h.write_u8(8);
            on_val(h, d);
            on_val(h, r);
        }
        L::Diff(d, r) => {
            h.write_u8(9);
            on_val(h, d);
            on_val(h, r);
        }
        L::RecordSet(fs) => {
            h.write_u8(10);
            h.write_u64(fs.len() as u64);
            for (k, s) in fs.iter() {
                hash_str(h, k.as_str());
                on_val(h, s);
            }
        }
        L::Nat => h.write_u8(11),
        L::Int => h.write_u8(12),
        L::StringSet => h.write_u8(13),
        L::Any => h.write_u8(14),
        // Same ABI invariant as `Value::LazyFcn`: the host supplies the live
        // custom set at runtime, so avoid formatting or evaluating it here.
        L::Custom(_) => {
            h.write_u8(15);
            h.write_u64(0x4c43_5553);
        }
    }
}

/// Feed a `Value`'s canonical tag and scalar/header payload (including `FcnDom`,
/// container length, `LazySet` recursion via `on_val`, and opaque `LazyFcn`
/// marker) into `h` (`CODE-08`, `CODE-13`, `ARCH-07`).
///
/// Returns `Some(addr)` (the backing `Arc` pointer address) for the four shared
/// container variants (`Set`, `Tuple`, `Record`, `Fcn`) after hashing their tag,
/// domain (for `Fcn`), and length so callers can hash container elements either
/// structurally or via address-memoized digests.
pub(crate) fn hash_value_header<H: std::hash::Hasher>(
    h: &mut H,
    v: &tlx_value::Value,
    on_val: impl FnMut(&mut H, &tlx_value::Value),
) -> Option<usize> {
    use tlx_value::Value;
    match v {
        Value::Bool(b) => {
            h.write_u8(0);
            h.write_u64(u64::from(*b));
            None
        }
        Value::Int(n) => {
            h.write_u8(1);
            h.write_u64(*n as u64);
            None
        }
        Value::Str(s) => {
            h.write_u8(2);
            hash_str(h, s.as_str());
            None
        }
        Value::ModelValue(s) => {
            h.write_u8(3);
            hash_str(h, s.as_str());
            None
        }
        Value::Interval(lo, hi) => {
            h.write_u8(4);
            h.write_u64(*lo as u64);
            h.write_u64(*hi as u64);
            None
        }
        Value::Set(es) => {
            h.write_u8(5);
            h.write_u64(es.len() as u64);
            Some(Arc::as_ptr(es) as *const () as usize)
        }
        Value::Tuple(es) => {
            h.write_u8(6);
            h.write_u64(es.len() as u64);
            Some(Arc::as_ptr(es) as *const () as usize)
        }
        Value::Record(fs) => {
            h.write_u8(7);
            h.write_u64(fs.len() as u64);
            Some(Arc::as_ptr(fs) as *const () as usize)
        }
        Value::Fcn(ps, dom) => {
            h.write_u8(8);
            hash_fcn_dom(h, *dom);
            h.write_u64(ps.len() as u64);
            Some(Arc::as_ptr(ps) as *const () as usize)
        }
        Value::LazySet(ls) => {
            h.write_u8(9);
            hash_lazy_set(h, ls, on_val);
            None
        }
        Value::LazyFcn(_) => {
            h.write_u8(10);
            h.write_u64(0x4c46_434e);
            None
        }
    }
}

/// Feed a structural, allocation-free digest of `v` into `h` (`CODE-13`).
pub(crate) fn hash_value_structural<H: std::hash::Hasher>(h: &mut H, v: &tlx_value::Value) {
    use tlx_value::Value;
    if hash_value_header(h, v, hash_value_structural).is_none() {
        return;
    }
    match v {
        Value::Set(es) | Value::Tuple(es) => {
            for e in es.iter() {
                hash_value_structural(h, e);
            }
        }
        Value::Record(fs) => {
            for (k, x) in fs.iter() {
                hash_str(h, k.as_str());
                hash_value_structural(h, x);
            }
        }
        Value::Fcn(ps, _) => {
            for (k, x) in ps.iter() {
                hash_value_structural(h, k);
                hash_value_structural(h, x);
            }
        }
        _ => unreachable!("hash_value_header only returns Some for container variants"),
    }
}

/// Feed a structural, allocation-free digest of `Shape` into `h` (`CODE-13`),
/// independent of Rust compiler `Debug` formatting and symbol interning ids.
pub(crate) fn hash_shape<H: std::hash::Hasher>(h: &mut H, s: &Shape) {
    let set_witness = |h: &mut H, w: tlx_layout::SetWitness| {
        h.write_u8(match w {
            tlx_layout::SetWitness::Enumerated => 0,
            tlx_layout::SetWitness::Interval => 1,
            tlx_layout::SetWitness::Dynamic => 2,
        });
    };
    let fcn_witness = |h: &mut H, w: tlx_layout::FcnWitness| {
        h.write_u8(match w {
            tlx_layout::FcnWitness::Enumerated => 0,
            tlx_layout::FcnWitness::Interval => 1,
            tlx_layout::FcnWitness::Dynamic => 2,
        });
    };
    match s {
        Shape::Never => h.write_u8(0),
        Shape::Bool => h.write_u8(1),
        Shape::Int { lo, hi } => {
            h.write_u8(2);
            h.write_u64(*lo as u64);
            h.write_u64(*hi as u64);
        }
        Shape::Atom(vs) => {
            h.write_u8(3);
            h.write_u64(vs.len() as u64);
            for v in vs.iter() {
                hash_value_structural(h, v);
            }
        }
        Shape::Set { elem, max_card, witness } => {
            h.write_u8(4);
            hash_shape(h, elem);
            h.write_u64(*max_card as u64);
            set_witness(h, *witness);
        }
        Shape::Fcn { dom, range, witness, key_variants } => {
            h.write_u8(5);
            h.write_u64(dom.len() as u64);
            for d in dom.iter() {
                hash_value_structural(h, d);
            }
            hash_shape(h, range);
            fcn_witness(h, *witness);
            h.write_u64(key_variants.len() as u64);
            for (pos, vs) in key_variants.iter() {
                h.write_u64(*pos as u64);
                h.write_u64(vs.len() as u64);
                for v in vs.iter() {
                    hash_value_structural(h, v);
                }
            }
        }
        Shape::Map { key, range, max_card, witness } => {
            h.write_u8(6);
            hash_shape(h, key);
            hash_shape(h, range);
            h.write_u64(*max_card as u64);
            fcn_witness(h, *witness);
        }
        Shape::Record(fs) => {
            h.write_u8(7);
            h.write_u64(fs.len() as u64);
            for (k, f) in fs.iter() {
                hash_str(h, k.as_str());
                hash_shape(h, f);
            }
        }
        Shape::Tuple(es) => {
            h.write_u8(8);
            h.write_u64(es.len() as u64);
            for e in es.iter() {
                hash_shape(h, e);
            }
        }
        Shape::Seq { elem, max_len } => {
            h.write_u8(9);
            hash_shape(h, elem);
            h.write_u64(*max_len as u64);
        }
        Shape::Union(arms) => {
            h.write_u8(10);
            h.write_u64(arms.len() as u64);
            for a in arms.iter() {
                hash_shape(h, a);
            }
        }
        Shape::Dyn => h.write_u8(11),
        // `Ref` store identity is per-run; cached libraries are reused across runs.
        Shape::Ref(_) => h.write_u8(12),
    }
}

/// Feed a structural, allocation-free digest of `RefOp` into `h` (`CODE-13`),
/// delegating `FromEnc`/`ToEnc` shape ids to `on_shape`.
pub(crate) fn hash_ref_op<H: std::hash::Hasher>(h: &mut H, op: &crate::ir::RefOp, mut on_shape: impl FnMut(&mut H, ShapeId)) {
    use crate::ir::RefOp as O;
    match op {
        O::Domain => h.write_u8(0),
        O::Apply => h.write_u8(1),
        O::Select => h.write_u8(2),
        O::ValueAt => h.write_u8(3),
        O::SetAt => h.write_u8(4),
        O::Single => h.write_u8(5),
        O::Merge => h.write_u8(6),
        O::Member => h.write_u8(7),
        O::InDomain => h.write_u8(8),
        O::Field(name) => {
            h.write_u8(9);
            hash_str(h, name.as_str());
        }
        O::Cardinality => h.write_u8(10),
        O::Len => h.write_u8(11),
        O::Append => h.write_u8(12),
        O::Head => h.write_u8(13),
        O::Tail => h.write_u8(14),
        O::Concat => h.write_u8(15),
        O::SubSeq => h.write_u8(16),
        O::Tuple => h.write_u8(17),
        O::Record(names) => {
            h.write_u8(18);
            h.write_u64(names.len() as u64);
            for name in names.iter() {
                hash_str(h, name.as_str());
            }
        }
        O::Eq => h.write_u8(19),
        O::FromInt => h.write_u8(20),
        O::FromBool => h.write_u8(21),
        O::ToInt => h.write_u8(22),
        O::ToBool => h.write_u8(23),
        O::FromEnc(sid) => {
            h.write_u8(24);
            on_shape(h, *sid);
        }
        O::ToEnc(sid) => {
            h.write_u8(25);
            on_shape(h, *sid);
        }
    }
}
