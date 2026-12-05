//! Semantic fingerprints for encodings holding value-store handles
//! (`Shape::Ref`) or dynamic function-domain witnesses (`FcnWitness::Dynamic`).

use tlx_layout::{Layout, Shape};
use tlx_native::fp_words;

/// Canonical fingerprints of encodings holding value store handles
/// (`Shape::Ref`) or dynamic function-domain witnesses (`FcnWitness::Dynamic`):
/// a handle is replaced by its semantic digest, and every trailing dynamic
/// witness word is zeroed before hashing or symmetry comparison so semantically
/// equal values always share one fingerprint.
pub(in crate::enc) struct SemFp {
    pub(in crate::enc) store: Option<tlx_layout::store::StoreRef>,
    /// The word offsets of the handles in a state.
    pub(in crate::enc) state: Box<[usize]>,
    /// The word offsets of the handles in the VIEW's encoding.
    pub(in crate::enc) view: Box<[usize]>,
    /// Per variable: its slot is one handle.
    pub(in crate::enc) ref_vars: Box<[bool]>,
    /// Per variable: range into `state` of that variable's handle offsets.
    pub(in crate::enc) var_refs: Box<[std::ops::Range<usize>]>,
}

thread_local! {
    static SEM_BUF: std::cell::RefCell<Vec<u64>> = const { std::cell::RefCell::new(Vec::new()) };
}

impl SemFp {
    /// For a layout (and the VIEW's shape, if fingerprinted by its
    /// encoding); None when neither holds handles nor dynamic witnesses.
    pub(super) fn of(layout: &Layout, view: Option<&Shape>) -> Option<SemFp> {
        let store = tlx_layout::layout::store_of(layout.vars.iter().chain(view));
        if store.is_none() && !layout.has_dynamic_witness && !view.is_some_and(Shape::has_dynamic_witness) {
            return None;
        }
        let mut state = Vec::new();
        let mut v = Vec::new();
        let mut var_refs = Vec::with_capacity(layout.vars.len());
        if store.is_some() {
            for (i, s) in layout.vars.iter().enumerate() {
                let start = state.len();
                if let Some(r) = layout.var_word_range(i) {
                    tlx_layout::layout::ref_offsets(s, r.start, &mut state).expect("value store handles at fixed positions");
                }
                var_refs.push(start..state.len());
            }
            if let Some(s) = view {
                tlx_layout::layout::ref_offsets(s, 0, &mut v).expect("value store handles at fixed positions");
            }
        } else {
            var_refs.resize(layout.vars.len(), 0..0);
        }
        let ref_vars = layout.vars.iter().map(|s| matches!(s, Shape::Ref(_))).collect();
        Some(SemFp { store, state: state.into(), view: v.into(), ref_vars, var_refs: var_refs.into() })
    }

    pub(in crate::enc) fn state_needs_canonical(&self, layout: &Layout) -> bool {
        !self.state.is_empty() || layout.has_dynamic_witness
    }

    /// `words` of a state with handles replaced by digests and dynamic
    /// witness words zeroed.
    pub(in crate::enc) fn semantic_state(&self, layout: &Layout, words: &[u64], out: &mut Vec<u64>) {
        out.clear();
        out.extend_from_slice(words);
        if let Some(store) = &self.store {
            if !self.state.is_empty() {
                let pin = store.pin();
                for &i in &self.state {
                    out[i] = pin.digest(out[i]);
                }
            }
        }
        if layout.has_dynamic_witness {
            layout.canonicalize_state(out);
        }
    }

    /// `words` of a VIEW with handles replaced by digests and dynamic
    /// witness words zeroed.
    pub(in crate::enc) fn semantic_view(&self, node: &tlx_layout::LayoutNode, words: &[u64], out: &mut Vec<u64>) {
        out.clear();
        out.extend_from_slice(words);
        if let Some(store) = &self.store {
            if !self.view.is_empty() {
                let pin = store.pin();
                for &i in &self.view {
                    out[i] = pin.digest(out[i]);
                }
            }
        }
        if node.has_dynamic_witness() {
            node.canonicalize_words(out);
        }
    }

    /// The canonical fingerprint of encoded state `words`.
    pub(in crate::enc) fn fp_state(&self, layout: &Layout, words: &[u64]) -> u64 {
        if !self.state_needs_canonical(layout) {
            return fp_words(words);
        }
        SEM_BUF.with(|b| {
            let mut b = b.borrow_mut();
            self.semantic_state(layout, words, &mut b);
            fp_words(&b)
        })
    }

    /// The canonical fingerprint of encoded VIEW `words`.
    pub(in crate::enc) fn fp_view(&self, node: &tlx_layout::LayoutNode, words: &[u64]) -> u64 {
        if self.view.is_empty() && !node.has_dynamic_witness() {
            return fp_words(words);
        }
        SEM_BUF.with(|b| {
            let mut b = b.borrow_mut();
            self.semantic_view(node, words, &mut b);
            fp_words(&b)
        })
    }
}
