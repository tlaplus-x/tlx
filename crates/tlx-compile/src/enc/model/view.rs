//! VIEW fingerprinting plans and evaluation: zero-copy variable-tuple
//! projection or a compiled VIEW action into an extended layout slot, plus
//! word and `Ref`-digest VIEW fingerprinting on `EncModel`.

use std::cell::RefCell;
use std::ops::Range;
use std::sync::Arc;

use tlx_eval::env::Env;
use tlx_eval::eval::Ctx;
use tlx_eval::InterpModel;
use tlx_layout::{Layout, Shape};
use tlx_native::fp_words;
use tlx_native::native::{NativeLib, OK};
use tlx_runtime::ModelError;
use tlx_sema::hir::DefId;
use tlx_value::Value;

use super::EncModel;
use crate::enc::native;
use crate::exec::fast;
use crate::ir::{ActionFn, Stmt, Ty};
use crate::lower::Lowerer;
use crate::settings::Settings;
use crate::types::Typing;

thread_local! {
    /// Scratch buffers of `EncModel::view_fp`: the extended state and the
    /// VIEW's encoding.
    static VIEW_BUF: RefCell<(Vec<u64>, Vec<u64>)> = const { RefCell::new((Vec::new(), Vec::new())) };
}

/// Borrow the thread-local VIEW output scratch buffer (shared with `sym_view`
/// for direct projected-VIEW canonicalization without nested borrows).
pub(super) fn with_view_out_buf<R>(f: impl FnOnce(&mut Vec<u64>) -> R) -> R {
    VIEW_BUF.with(|b| {
        let mut b = b.borrow_mut();
        f(&mut b.1)
    })
}

/// Whether the declared `VIEW` is a bijective full-retention variable tuple
/// (delegates to `InterpModel::view_is_bijective_tuple`).
pub(super) fn is_bijective_tuple(base: &InterpModel) -> bool {
    base.view_is_bijective_tuple()
}

/// How an `EncModel` computes the canonical encoding of a `VIEW`.
pub(super) enum View {
    /// A `VIEW` whose expression is a (possibly nested) tuple of distinct
    /// state variables (or a single state variable), peeled through 0-ary
    /// pure definitions (`InterpModel::tuple_view_vars`), with no
    /// `ProjectionOrbit` or `ordered_projection`. Fingerprinted directly
    /// from the retained variables' state-word slices.
    Projected(ProjectedView),
    /// A general `VIEW` evaluated into an extra variable of an extended
    /// layout (natively or via the closure executor).
    Compiled(Box<CompiledView>),
}

/// Copy step from an encoded state into a [`ProjectedView`] fingerprint buffer.
pub(crate) enum ViewCopyStep {
    /// Contiguous range of word-aligned state words.
    Words(Range<usize>),
    /// Single sub-word packed state variable extracted into one standalone word.
    Bits(tlx_layout::pack::BitPos),
}

/// Zero-copy projection plan for a variable-tuple `VIEW`.
///
/// A fixed variable-tuple `VIEW` has an identical tuple skeleton in every
/// state, and each variable's `Layout` encoding is canonical once `Shape::Ref`
/// handles are replaced by digests and dynamic witnesses / `Dyn` slots are
/// canonicalized, so hashing the concatenated canonical standalone words of
/// `vars` preserves exact `VIEW` equality without compiling or evaluating a
/// `VIEW` action.
pub(super) struct ProjectedView {
    /// Ordered state-variable indices retained by the `VIEW`.
    pub(super) vars: Box<[usize]>,
    /// Total standalone encoded word count across `vars`.
    pub(super) words: usize,
    /// Coalesced state-word ranges and bitfield extractions into the projected buffer.
    pub(super) steps: Box<[ViewCopyStep]>,
    /// Offsets within the projected buffer (`0..words`) holding `Shape::Ref` handles.
    pub(super) ref_offsets: Box<[usize]>,
    /// `(var_index, projected_word_offset)` for retained variables that need
    /// `LayoutNode::canonicalize_words` (dynamic function witnesses or `Shape::Dyn`).
    pub(super) witness_vars: Box<[(usize, usize)]>,
}

impl ProjectedView {
    fn compile(base: &InterpModel, layout: &Layout, notes: &mut Vec<String>) -> Option<Self> {
        if base.ordered_projection().is_some() || base.has_projected_symmetry() {
            return None;
        }
        let vars: Box<[usize]> = base.tuple_view_vars()?.into_iter().map(|v| v.idx()).collect();
        let mut steps: Vec<ViewCopyStep> = Vec::with_capacity(vars.len());
        let mut ref_offsets = Vec::new();
        let mut witness_vars = Vec::new();
        let mut words = 0usize;
        for &v in &vars {
            let node = layout.node(v);
            if node.has_dynamic_witness() {
                witness_vars.push((v, words));
            }
            if tlx_layout::layout::has_ref(&layout.vars[v]) {
                tlx_layout::layout::ref_offsets(&layout.vars[v], words, &mut ref_offsets).expect("value store handles at fixed positions");
            }
            match layout.var_loc(v) {
                tlx_layout::pack::FieldLoc::Words(off) => {
                    let w = node.words();
                    let range = off..off + w;
                    words += w;
                    if let Some(ViewCopyStep::Words(last)) =
                        steps.last_mut().filter(|prev| matches!(prev, ViewCopyStep::Words(r) if r.end == range.start))
                    {
                        last.end = range.end;
                    } else if !range.is_empty() {
                        steps.push(ViewCopyStep::Words(range));
                    }
                }
                tlx_layout::pack::FieldLoc::Bits(pos) => {
                    words += 1;
                    steps.push(ViewCopyStep::Bits(pos));
                }
            }
        }
        notes.push(format!("view: projected variable-tuple fingerprint ({}/{} vars, {} words)", vars.len(), layout.vars.len(), words));
        Some(Self { vars, words, steps: steps.into(), ref_offsets: ref_offsets.into(), witness_vars: witness_vars.into() })
    }
}

/// A VIEW computed into the encoding of the VIEW definition's shape.
///
/// The VIEW's value is the extra variable of an extended layout (the state
/// variables followed by it): a single action, lowered and generated
/// natively like any other, assigns it and emits the extended state.
pub(super) struct CompiledView {
    /// Index of the VIEW definition in `def_shapes` (where its misses are
    /// recorded).
    /// None for an anonymous expression whose shape follows from the layout.
    pub(super) def: Option<usize>,
    /// Typing of the extended layout (whose last variable is the VIEW's
    /// value).
    pub(super) typing: Typing,
    pub(super) action: ActionFn,
    pub(super) native: Option<NativeLib>,
    /// The VIEW's value compiled for the closure executor (None: not covered).
    pub(super) fast: Option<(fast::Program, fast::ExprProg)>,
    /// Words of the VIEW's value in the extended state.
    pub(super) at: Range<usize>,
    /// Generated projections canonicalize their result, not the full state.
    pub(super) orbit: Option<ProjectionOrbit>,
}

pub(super) struct ProjectionOrbit {
    engine: super::symmetry::SymmetryEngine,
    order: Vec<usize>,
    layout: Layout,
}

impl ProjectionOrbit {
    fn compile(base: &InterpModel, shape: &Shape, notes: &mut Vec<String>) -> Option<Self> {
        if base.scalarset_layouts().is_some() {
            return None;
        }
        let Shape::Tuple(parts) = shape else { return None };
        let fl = tlx_layout::pack::FieldLayout::of_shape(shape)?;
        let mut units = Vec::new();
        for group in fl.word_groups() {
            match group {
                tlx_layout::pack::FieldGroup::Word { index, .. } => units.push(parts[*index].clone()),
                tlx_layout::pack::FieldGroup::Packed { fields, .. } => {
                    units.push(Shape::Tuple(fields.iter().map(|&(i, _)| parts[i].clone()).collect()));
                }
            }
        }
        let layout = Layout::unpacked(units);
        debug_assert_eq!(layout.words, fl.words);
        // Keep the existing by-value path for store-backed shapes. This
        // path compares only canonical encodings, never handle identities.
        if super::SemFp::of(&layout, None).is_some() {
            return None;
        }
        let engine = super::symmetry::compile_symmetry(base, &layout, notes)?;
        let order = super::symmetry::symmetry_order(&layout);
        Some(Self { engine, order, layout })
    }

    pub(super) fn fingerprint(&self, words: &[u64]) -> u64 {
        assert_eq!(words.len(), self.layout.words);
        super::symmetry::orbit_fp(&self.engine, &self.order, &self.layout, words, None, None)
            .expect("orbit fingerprint without value-store digests cannot fail")
    }
}

impl View {
    pub(super) fn compile(
        base: &InterpModel,
        layout: &Layout,
        def_shapes: &[(DefId, Shape)],
        settings: &Settings,
        notes: &mut Vec<String>,
    ) -> Option<View> {
        // A structural order plan replaces its identity VIEW at the value
        // fingerprint boundary. Lowering that placeholder would silently
        // restore the full graph. Use the existing decoded-value path.
        if base.ordered_projection().is_some() {
            notes.push("view: structural order projection on decoded values".into());
            return None;
        }
        if let Some(projected) = ProjectedView::compile(base, layout, notes) {
            return Some(View::Projected(projected));
        }
        CompiledView::compile(base, layout, def_shapes, settings, notes).map(|v| View::Compiled(Box::new(v)))
    }

    pub(super) fn compiled_view(&self) -> Option<&CompiledView> {
        match self {
            View::Compiled(v) => Some(v),
            View::Projected(_) => None,
        }
    }

    pub(super) fn shape(&self) -> Option<&Shape> {
        self.compiled_view().and_then(|v| v.typing.layout.vars.last())
    }

    /// Generate standalone C fingerprint code for `Fingerprint::View` (`sym = None`)
    /// or `Fingerprint::SymView` (`sym = Some((group, visit, order))`).
    pub(super) fn standalone_fp_c(
        &self,
        sym: Option<(&[Vec<tlx_layout::permute::PermPlan>], &[usize], &[usize])>,
        layout: &Layout,
    ) -> Option<(String, bool)> {
        match self {
            View::Projected(p) => {
                if !p.ref_offsets.is_empty() || !p.witness_vars.is_empty() {
                    return None;
                }
                crate::cgen::standalone_sym::generate_view_fp_c(
                    sym,
                    layout,
                    crate::cgen::standalone_sym::StandaloneView::Projected { steps: &p.steps, words: p.words },
                )
            }
            View::Compiled(cv) => {
                if cv.orbit.is_some()
                    || cv.typing.layout.vars.iter().any(tlx_layout::layout::has_ref)
                    || cv.result_node().has_dyn_or_ref()
                    || cv.result_node().has_dynamic_witness()
                {
                    return None;
                }
                let view_words = cv.at.len();
                let view_c_defs = crate::cgen::standalone::generate_compiled_view_c(&cv.typing, &cv.action, layout.words, view_words)?;
                crate::cgen::standalone_sym::generate_view_fp_c(
                    sym,
                    layout,
                    crate::cgen::standalone_sym::StandaloneView::Compiled { view_words, view_c_defs },
                )
            }
        }
    }
}

impl CompiledView {
    pub(super) fn result_node(&self) -> &tlx_layout::LayoutNode {
        self.typing.layout.node(self.typing.layout.vars.len() - 1)
    }

    fn compile(
        base: &InterpModel,
        layout: &Layout,
        def_shapes: &[(DefId, Shape)],
        settings: &Settings,
        notes: &mut Vec<String>,
    ) -> Option<CompiledView> {
        if base.has_projected_symmetry() && settings.escape {
            return None;
        }
        let named = crate::enc::speculate::view_def(base);
        let def = named.and_then(|d| def_shapes.iter().position(|(x, _)| *x == d));
        let mut shape = match (named, def) {
            (Some(_), Some(i)) => def_shapes[i].1.clone(),
            (None, _) => super::view_shape::infer(base, base.view_expr()?, layout)?,
            _ => return None,
        };
        // Components of a tuple VIEW that are state variables: in their
        // layout encoding (plain copies, and they always fit).
        if let (Some(es), Shape::Tuple(parts)) = (named.and_then(|d| crate::enc::speculate::view_tuple(base, d)), &shape) {
            if es.len() == parts.len() {
                let parts = es.iter().zip(parts.iter()).map(|(e, s)| match &*e.kind {
                    tlx_sema::hir::ExprKind::Var(v) => layout.vars[v.idx()].clone(),
                    _ => s.clone(),
                });
                shape = Shape::Tuple(parts.collect());
            }
        }
        let mut def_shapes = def_shapes.to_vec();
        if let Some(i) = def {
            def_shapes[i].1 = shape.clone();
        }
        let orbit = if base.has_projected_symmetry() { Some(ProjectionOrbit::compile(base, &shape, notes)?) } else { None };
        let ext = Arc::new(layout.extend_word_aligned(shape.clone()));
        let var = layout.vars.len();
        let at = layout.words..ext.words;
        let ip = base.ip.clone();
        let mut lw = Lowerer::with_typing(&ip, Typing::with_defs(ext, &def_shapes));
        lw.set_compatibility(base.compatibility);
        let action = lw.lower_value_action("VIEW", base.view_expr()?, var)?;
        let typing = lw.into_typing();
        let native = if settings.no_native { None } else { native::build_view(&typing, &action, settings, notes) };
        notes.push(format!("view: fingerprints of the encoded VIEW ({})", if native.is_some() { "native" } else { "IR" }));
        let fast = match &action.body {
            Stmt::Assign { value, .. } => {
                let prog = fast::Program::new(&typing);
                prog.expr(&typing, &action.temps, &[], value).ok().map(|p| (prog, p))
            }
            _ => None,
        };
        Some(CompiledView { def, typing, action, native, fast, at, orbit })
    }

    /// Compute the VIEW's encoding of the extended state `ext` (the state
    /// followed by zeros) into `out`, natively or in the IR executor. False
    /// if that failed (the interpreter decides).
    pub(super) fn compiled(&self, base: &InterpModel, ext: &[u64], level: u32, out: &mut Vec<u64>) -> bool {
        if let Some(lib) = &self.native {
            let at = out.len();
            let res = lib.next_flat(ext, 0, out);
            if res.rc == OK && res.states == 1 {
                out.copy_within(at + self.at.start..at + self.at.end, at);
                out.truncate(at + self.at.len());
                return true;
            }
            out.truncate(at);
            return false;
        }
        let Stmt::Assign { value, .. } = &self.action.body else { return false };
        let sid = self.typing.var_sid[self.typing.var_sid.len() - 1];
        if value.ty != Ty::Enc(sid) {
            return false;
        }
        if let Some((prog, p)) = &self.fast {
            let at = out.len();
            // SAFETY: the matching encoder/program produced these words.
            // Active Dyn handles were published before this call.
            let ok = unsafe { fast::eval_words(&fast::Run::words(&base.ip, &self.typing, prog, level), p, ext, out) }.is_ok()
                && out.len() - at == self.at.len();
            if !ok {
                out.truncate(at);
            }
            return ok;
        }
        false
    }
}

/// Result of interpreting a `VIEW` expression for fingerprinting.
#[derive(Debug)]
pub(super) enum ViewEncoded {
    /// Encoded in the VIEW shape's layout (`len == node.words()`).
    Words(Vec<u64>),
    /// Out-of-layout VIEW in escape mode: hash `[u64::MAX, digest]` directly
    /// without walking the VIEW shape's `SemFp` or `ProjectionOrbit`.
    Digest(u64),
}

impl EncModel {
    pub(super) fn hash_view_words(&self, v: &CompiledView, words: &[u64]) -> u64 {
        if let Some(orbit) = &v.orbit {
            return orbit.fingerprint(words);
        }
        match &self.sem {
            Some(sem) => sem.fp_view(v.result_node(), words),
            None => fp_words(words),
        }
    }

    /// Fingerprint of the VIEW of the state `words`: zero-copy projection for
    /// variable-tuple VIEWs, otherwise natively, else in the IR executor, else
    /// in the interpreter (all produce the canonical encoding of the VIEW's
    /// value).
    pub(super) fn view_fp(&self, v: &View, words: &[u64], level: u32) -> Result<u64, ModelError> {
        match v {
            View::Projected(p) => self.projected_view_fp(p, words, level),
            View::Compiled(c) => self.compiled_view_fp(c, words, level),
        }
    }

    /// Zero-copy fingerprint of a variable-tuple `VIEW` directly from the
    /// retained variables' word slices, without compiling a `VIEW` action or
    /// heap-allocating per-state buffers.
    fn projected_view_fp(&self, p: &ProjectedView, words: &[u64], level: u32) -> Result<u64, ModelError> {
        if let [ViewCopyStep::Words(span)] = p.steps.as_ref() {
            if p.ref_offsets.is_empty() && p.witness_vars.is_empty() {
                let slice = &words[span.clone()];
                if self.paranoid {
                    self.check_projected_view(p, words, level, slice)?;
                }
                return Ok(fp_words(slice));
            }
        }
        VIEW_BUF.with(|b| {
            let mut b = b.borrow_mut();
            let out = &mut b.1;
            out.clear();
            if out.capacity() < p.words {
                out.reserve(p.words - out.len());
            }
            for step in &p.steps {
                match step {
                    ViewCopyStep::Words(r) => out.extend_from_slice(&words[r.clone()]),
                    ViewCopyStep::Bits(pos) => out.push(pos.extract(words)),
                }
            }
            if !p.ref_offsets.is_empty() {
                if let Some(store) = self.sem.as_ref().and_then(|s| s.store.as_ref()) {
                    let pin = store.pin();
                    for &off in &p.ref_offsets {
                        out[off] = pin.digest(out[off]);
                    }
                }
            }
            for &(var, off) in &p.witness_vars {
                self.layout.node(var).canonicalize_words(&mut out[off..]);
            }
            if self.paranoid {
                self.check_projected_view(p, words, level, out)?;
            }
            Ok(fp_words(out))
        })
    }

    fn compiled_view_fp(&self, v: &CompiledView, words: &[u64], level: u32) -> Result<u64, ModelError> {
        let has_store = self.value_store().is_some();
        let skip_compiled = has_store && Self::transient_fallback();
        VIEW_BUF.with(|b| {
            let mut b = b.borrow_mut();
            let (ext, out) = &mut *b;
            ext.clear();
            ext.extend_from_slice(words);
            ext.resize(v.typing.layout.words, 0);
            out.clear();
            if has_store {
                tlx_layout::store::clear_full_hit();
            }
            if !skip_compiled && v.compiled(&self.base, ext, level, out) {
                if self.paranoid {
                    self.check_compiled_view(v, words, level, out)?;
                }
            } else {
                if !skip_compiled && has_store && tlx_layout::store::take_full_hit() {
                    return Err(self.store_full_error());
                }
                match self.view_interpreted(v, words, level)? {
                    ViewEncoded::Words(w) => *out = w,
                    ViewEncoded::Digest(d) => return Ok(fp_words(&[u64::MAX, d])),
                }
            }
            Ok(self.hash_view_words(v, out))
        })
    }

    /// The VIEW fingerprint of decoded values. A VIEW result with `Ref`
    /// positions is encoded with their semantic digests instead of interning
    /// the permuted values, producing exactly the canonical words
    /// `SemFp::fp_view` would hash for the handle encoding.
    pub(super) fn view_values_fp(&self, v: &View, vals: &[Value], level: u32) -> Result<u64, ModelError> {
        let v = match v {
            View::Projected(p) => return self.projected_values_fp(p, vals, self.escape.is_some()),
            View::Compiled(c) => c,
        };
        let digest_refs = self.sem.as_ref().is_some_and(|s| !s.view.is_empty()) && v.orbit.is_none();
        if !digest_refs {
            return match self.view_encoded(v, vals, level)? {
                ViewEncoded::Words(w) => Ok(self.hash_view_words(v, &w)),
                ViewEncoded::Digest(d) => Ok(fp_words(&[u64::MAX, d])),
            };
        }
        let val = self.view_value(vals, level)?;
        let node = v.result_node();
        let mut out = vec![0u64; node.words()];
        if node.encode_ref_digested(&val, &mut out).is_err() {
            // The value does not fit its inferred shape (or escape mode is
            // active): fall back to the ordinary encoder and its conventions.
            return match self.view_encoded(v, vals, level)? {
                ViewEncoded::Words(w) => Ok(self.hash_view_words(v, &w)),
                ViewEncoded::Digest(d) => Ok(fp_words(&[u64::MAX, d])),
            };
        }
        // The `Ref` positions already hold their semantic digests; only the
        // trailing dynamic witness words remain to be canonicalized.
        if node.has_dynamic_witness() {
            node.canonicalize_words(&mut out);
        }
        Ok(fp_words(&out))
    }

    /// Canonical fingerprint of a projected variable-tuple `VIEW` from decoded
    /// state values. Matches `projected_view_fp` bit-for-bit whenever every
    /// retained variable fits its inline layout, and avoids interning `Ref`
    /// handles into the value store. When `allow_outlier` is set (escape mode),
    /// retained variables that do not fit inline carry their semantic digest in
    /// a fixed suffix slot (`p.words + idx`).
    pub(super) fn projected_values_fp(&self, p: &ProjectedView, vals: &[Value], allow_outlier: bool) -> Result<u64, ModelError> {
        let mut out = vec![0u64; p.words + p.vars.len()];
        let mut off = 0usize;
        let mut outlier = false;
        let store = self.sem.as_ref().and_then(|s| s.store.as_ref());
        for (idx, &var) in p.vars.iter().enumerate() {
            let node = self.layout.node(var);
            let w = node.words();
            let slot = &mut out[off..off + w];
            let encoded = if allow_outlier {
                let ok = node.encode_semantic(&vals[var], slot).is_ok();
                if ok && !p.ref_offsets.is_empty() {
                    if let Some(store) = store {
                        let pin = store.pin();
                        for &ro in &p.ref_offsets {
                            if (off..off + w).contains(&ro) {
                                out[ro] = pin.digest(out[ro]);
                            }
                        }
                    }
                }
                ok
            } else if node.encode_ref_digested(&vals[var], slot).is_ok() {
                if node.has_dynamic_witness() {
                    node.canonicalize_words(slot);
                }
                true
            } else {
                false
            };
            if !encoded {
                if !allow_outlier {
                    return Err(Self::record_miss(&self.miss, var, vals[var].clone()));
                }
                out[off..off + w].fill(0);
                outlier = true;
                out[p.words + idx] =
                    tlx_layout::store::digest_of_value(&vals[var]).map_err(|x| ModelError::new(format!("escape VIEW: {x:?}")))?;
            }
            off += w;
        }
        if !outlier {
            out.truncate(p.words);
        }
        Ok(fp_words(&out))
    }

    /// The VIEW's encoding computed by the interpreter; a value that does
    /// not fit its shape is a layout miss of the VIEW definition (or, in
    /// escape mode, a semantic encoding or outlier digest).
    pub(super) fn view_interpreted(&self, v: &CompiledView, words: &[u64], level: u32) -> Result<ViewEncoded, ModelError> {
        // SAFETY: the matching encoder/program produced these words.
        // Active Dyn handles were published before this call.
        let vals = unsafe { self.layout.decode_state_unchecked(words) };
        self.view_encoded(v, &vals, level)
    }

    /// Evaluate the VIEW expression on decoded state `vals`.
    pub(super) fn view_value(&self, vals: &[Value], level: u32) -> Result<Value, ModelError> {
        let e = self.base.view_expr().expect("VIEW");
        self.base.ip.eval(e, &Env::default(), &Ctx::state(vals, level)).and_then(|x| Ok(x.normalize()?)).map_err(|e| {
            // (A state whose VIEW fails counts as generated.)
            self.base.count_generated_error(self.base.error(e))
        })
    }

    /// The VIEW of the decoded state `vals`, encoded in the VIEW's shape.
    /// Shared by `view_interpreted` and the pressure path of `sym_view_fp`.
    fn view_encoded(&self, v: &CompiledView, vals: &[Value], level: u32) -> Result<ViewEncoded, ModelError> {
        let val = self.view_value(vals, level)?;
        let node = v.result_node();
        let mut out = vec![0u64; node.words()];
        match node.encode(&val, &mut out) {
            Ok(()) => Ok(ViewEncoded::Words(out)),
            Err(m) if m.store_full => Err(self.store_full_error()),
            Err(_) if self.escape.is_some() => {
                if node.encode_semantic(&val, &mut out).is_ok() {
                    Ok(ViewEncoded::Words(out))
                } else {
                    tlx_layout::store::digest_of_value(&val)
                        .map(ViewEncoded::Digest)
                        .map_err(|x| ModelError::new(format!("escape VIEW: {x:?}")))
                }
            }
            Err(_) => match v.def {
                Some(def) => Err(Self::record_miss(&self.def_miss, def, val)),
                None => Err(ModelError::new("internal error: anonymous VIEW value does not fit its inferred shape")),
            },
        }
    }
}
