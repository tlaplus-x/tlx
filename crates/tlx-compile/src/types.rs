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
