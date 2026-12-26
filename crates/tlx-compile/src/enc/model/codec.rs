//! Encoded-state conversion, widening, queue codec and checkpoint capabilities.
//!
//! The state type and its raw construction trust boundary remain in the parent.

use std::cell::RefCell;
use std::sync::Arc;

use tlx_eval::model::State as VState;
use tlx_layout::layout_tree::LayoutTranscoder;
use tlx_layout::Layout;
use tlx_runtime::stats::{self, C, T};
use tlx_runtime::{ErrorKind, ModelError};
use tlx_value::Value;

use super::fp_paranoid::{mismatch, state_list};
use super::{EState, EncModel, Fingerprint, StateWords, View, DYN_FILE, MISS_MSG, SPECULATION_FILE, STORE_FILE};

impl EncModel {
    /// The run's value store (`TLX_VALUE_STORE`), if the layout has
    /// handles.
    pub fn value_store(&self) -> Option<&tlx_layout::store::StoreRef> {
        self.sem.as_ref().and_then(|s| s.store.as_ref())
    }

    /// Current GC generation of this model's value store (0 when unused).
    #[inline]
    pub(super) fn store_gc_gen(&self) -> u64 {
        self.value_store().map_or(0, |s| s.gc_gen())
    }

    /// The `ErrorKind::StoreFull` error returned when the value store hits its
    /// byte budget (triggers safepoint GC + retry, or stops the run if full).
    pub(super) fn store_full_error(&self) -> ModelError {
        let mb = self.value_store().map_or(0, |s| s.budget() >> 20);
        ModelError::of_kind(
            ErrorKind::StoreFull,
            format!(
                "the value store (TLX_VALUE_STORE) exceeded its budget of {mb} MiB (-maxmem): raise -maxmem or turn the store off (TLX_VALUE_STORE=0)"
            ),
        )
    }

    /// The variable values of an encoded state.
    pub fn values(&self, s: &EState) -> Arc<[Value]> {
        self.check_state_model(s);
        self.cached_values(&s.words, false)
    }

    /// The variable values of the encoded state `words`, from the worker's
    /// cache of decoded states (`DECODED`). `current`: `words` is the state
    /// being expanded (all its actions and the action properties of its
    /// steps read it); otherwise it replaces the last other state decoded.
    pub(super) fn cached_values(&self, words: &[u64], current: bool) -> Arc<[Value]> {
        let gc_gen = self.store_gc_gen();
        let cur_epoch = tlx_runtime::cache_mem::epoch();
        let hit = DECODED.with(|c| {
            let c = c.borrow();
            if c.epoch != cur_epoch || c.model != self.id || c.gc_gen != gc_gen {
                return None;
            }
            c.slots.iter().find(|(w, v)| v.is_some() && **w == *words).and_then(|(_, v)| v.clone())
        });
        if let Some(vals) = hit {
            return vals;
        }
        stats::count(C::Decodes, 1);
        let span = stats::span();
        // SAFETY: the matching encoder/program produced these words.
        // Active Dyn handles were published before this call.
        let vals: Arc<[Value]> = match &self.escape {
            Some(e) if words.len() > self.layout.words => e.codec.decode(words).into(),
            _ => unsafe { self.layout.decode_state_unchecked(words) }.into(),
        };
        span.end(T::Decode);
        DECODED.with(|c| {
            let mut c = c.borrow_mut();
            c.sync_epoch();
            if c.model != self.id || c.gc_gen != gc_gen {
                c.model = self.id;
                c.gc_gen = gc_gen;
                c.slots.iter_mut().for_each(|s| s.1 = None);
            }
            let (w, v) = &mut c.slots[if current { 0 } else { 1 }];
            w.clear();
            w.extend_from_slice(words);
            *v = Some(vals.clone());
            if !c.marked {
                c.marked = true;
                tlx_runtime::cache_mem::mark_populated();
            }
        });
        vals
    }

    pub(super) fn decode(&self, s: &EState) -> VState {
        VState::new(self.values(s), s.level, s.fp)
    }

    /// `decode` of the state being expanded.
    pub(super) fn decode_current(&self, s: &EState) -> VState {
        VState::new(self.cached_values(&s.words, true), s.level, s.fp)
    }

    /// Encode an interpreter state; records a layout miss on failure.
    pub(super) fn encode(&self, v: &VState) -> Result<EState, ModelError> {
        stats::count(C::Encodes, 1);
        if let Some(e) = &self.escape {
            let words: StateWords = e.codec.encode(&v.vals).map_err(|x| ModelError::new(format!("escape store: {x:?}")))?.into();
            let fp = if matches!(self.fp, Fingerprint::Values) {
                let vals: Vec<_> = v.vals.iter().cloned().map(Some).collect();
                self.base.make_state_counted(&vals, v.level, "state")?.fp
            } else {
                self.words_fp(&words, v.level)?
            };
            return Ok(EState {
                words,
                level: v.level,
                fp,
                #[cfg(debug_assertions)]
                model: self.id,
            });
        }
        let mut words = StateWords::zeros(self.layout.words);
        let span = stats::span();
        let encoded = self.layout.encode_state(&v.vals, &mut words);
        span.end(T::Encode);
        match encoded {
            Ok(()) => {
                let fp = if matches!(self.fp, Fingerprint::Values) {
                    let vals: Vec<_> = v.vals.iter().cloned().map(Some).collect();
                    self.base.make_state_counted(&vals, v.level, "state")?.fp
                } else {
                    self.words_fp(&words, v.level)?
                };
                Ok(EState {
                    words,
                    level: v.level,
                    fp,
                    #[cfg(debug_assertions)]
                    model: self.id,
                })
            }
            Err(m) if m.store_full => Err(self.store_full_error()),
            Err(m) => {
                let var = m.var_index().unwrap_or(0);
                Err(Self::record_miss(&self.miss, var, v.vals[var].clone()))
            }
        }
    }

    /// Whether `migrate_words` evaluates nothing in the interpreter (no compiled
    /// VIEW, no fingerprints by value): it can run on any number of threads, with
    /// no side effects.
    pub(in crate::enc) fn migrate_is_pure(&self) -> bool {
        matches!(self.fp, Fingerprint::Words | Fingerprint::Symmetry { .. } | Fingerprint::View(View::Projected(_)))
    }

    /// Re-encode a state of an earlier model with layout `old` (whose shapes
    /// this layout's contain) directly into `out` using precomputed `transcoder`,
    /// returning its new fingerprint without per-state heap allocation.
    pub(in crate::enc) fn migrate_words(
        &self,
        transcoder: &LayoutTranscoder,
        old: &Layout,
        old_words: &[u64],
        depth: u32,
        out: &mut [u64],
    ) -> Result<u64, ModelError> {
        let new = &self.layout;
        // SAFETY: the matching encoder/program produced these words.
        // Active Dyn handles were published before this call.
        if !unsafe { transcoder.transcode_unchecked(old_words, out) } {
            return Err(ModelError::of_kind(ErrorKind::LayoutMiss, MISS_MSG));
        }
        if self.paranoid {
            let mut want = vec![0u64; new.words];
            // SAFETY: the matching encoder/program produced these words.
            // Active Dyn handles were published before this call.
            let vals = unsafe { old.decode_state_unchecked(old_words) };
            if new.encode_state(&vals, &mut want).is_err() || *out != *want {
                mismatch(format_args!(
                    "re-encoding a state in a widened layout: the transcoded encoding of\n{}\ndiffers from its encoding",
                    state_list(&self.base, &[vals])
                ));
            }
        }
        if matches!(self.fp, Fingerprint::Values) {
            // SAFETY: the matching encoder/program produced these words.
            // Active Dyn handles were published before this call.
            let vals: Vec<Option<Value>> = unsafe { new.decode_state_unchecked(out) }.into_iter().map(Some).collect();
            self.base.make_state(&vals, depth, "state").map_err(|e| self.base.error(e)).map(|s| s.fp)
        } else {
            self.words_fp(out, depth)
        }
    }

    /// Compute the fingerprint of an already-encoded compiled state `words`.
    #[inline]
    pub(super) fn compute_compiled_fp(&self, words: &[u64], level: u32) -> Result<u64, ModelError> {
        if matches!(self.fp, Fingerprint::Values) {
            // SAFETY: the matching encoder/program produced these words.
            // Active Dyn handles were published before this call.
            let vals: Vec<Option<Value>> = unsafe { self.layout.decode_state_unchecked(words) }.into_iter().map(Some).collect();
            self.base.make_state_counted(&vals, level, "state").map(|s| s.fp)
        } else {
            self.words_fp(words, level)
        }
    }

    /// Construct a compiled `EState` once its fingerprint has been computed.
    #[inline]
    pub(super) fn finish_with_fp(&self, words: StateWords, level: u32, fp: u64) -> EState {
        EState {
            words,
            level,
            fp,
            #[cfg(debug_assertions)]
            model: self.id,
        }
    }

    /// A state produced by compiled code (already encoded), avoiding any
    /// `StateWords` construction on error and staying heap-free for `<= 4` words.
    #[inline]
    pub(super) fn finish_slice(&self, words: &[u64], level: u32) -> Result<EState, ModelError> {
        let fp = self.compute_compiled_fp(words, level)?;
        Ok(self.finish_with_fp(StateWords::from_slice(words), level, fp))
    }
}

thread_local! {
    /// Decoded states of `EncModel::cached_values` (per worker thread).
    static DECODED: RefCell<DecodeCache> = const { RefCell::new(DecodeCache::new()) };
}

/// The last decoded states of one worker: the state being expanded (slot
/// 0) and the last other one (slot 1), with their encodings (a hit compares
/// all words: buffers are reused and fingerprints may collide).
struct DecodeCache {
    /// Id of the `EncModel` whose layout decoded them.
    model: u64,
    /// Value-store GC generation when these entries were cached.
    gc_gen: u64,
    /// Last observed `tlx_runtime::cache_mem::epoch()`.
    epoch: u64,
    /// Whether this cache has signaled `cache_mem::mark_populated()` in `epoch`.
    marked: bool,
    slots: [(Vec<u64>, Option<Arc<[Value]>>); 2],
}

impl DecodeCache {
    const fn new() -> Self {
        Self { model: 0, gc_gen: 0, epoch: 0, marked: false, slots: [(Vec::new(), None), (Vec::new(), None)] }
    }

    #[inline]
    fn sync_epoch(&mut self) {
        let cur = tlx_runtime::cache_mem::epoch();
        if self.epoch != cur {
            for (w, v) in &mut self.slots {
                w.clear();
                w.shrink_to_fit();
                *v = None;
            }
            self.marked = false;
            self.epoch = cur;
        }
    }
}

impl tlx_runtime::StoreGc<EState> for EncModel {
    fn enter_scope(&self) -> Box<dyn std::any::Any + Send + Sync> {
        let store = self.value_store().expect("StoreGc requires a value store");
        Box::new(store.0.enter_gc_scope())
    }

    fn needs_gc(&self) -> bool {
        self.value_store().is_some_and(|s| s.needs_gc())
    }

    fn should_collect_on_pressure(&self, mem_budget: usize) -> bool {
        let threshold = (mem_budget / 32).clamp(4 << 20, 256 << 20);
        self.value_store().is_some_and(|s| s.needs_gc() || s.uncollected_growth_bytes() >= threshold)
    }

    fn mark_full(&self) {
        if let Some(s) = self.value_store() {
            s.mark_full();
        }
    }

    fn mark_state(&self, s: &EState, mark: &mut dyn FnMut(u64)) {
        self.mark_words(&s.words, mark);
    }

    fn mark_words(&self, words: &[u64], mark: &mut dyn FnMut(u64)) {
        if let Some(sem) = &self.sem {
            for &off in &sem.state {
                if let Some(&h) = words.get(off) {
                    mark(h);
                }
            }
        }
    }

    fn take_thread_roots(&self, out: &mut Vec<u64>) {
        self.take_pending_emit_roots(out);
    }

    fn collect(&self, visit_roots: &mut dyn FnMut(&mut dyn FnMut(u64)) -> Result<(), String>) -> Result<tlx_runtime::GcResult, String> {
        let store = self.value_store().expect("StoreGc requires a value store");
        let res = store.try_collect_with(|mark| {
            for &h in &self.pinned_handles {
                mark(h);
            }
            visit_roots(mark)
        })?;
        crate::exec::memo::invalidate_for_store_gc();
        let held = store.held_bytes();
        Ok(tlx_runtime::GcResult {
            live_bytes: held,
            budget: store.budget(),
            reclaimed_bytes: res.reclaimed_bytes,
            full: held >= store.budget(),
        })
    }

    fn set_transient_fallback(&self, on: bool) {
        EncModel::set_transient_fallback(on);
    }
}

/// Checkpoints: the string table, the shapes (the layout and the
/// materialized definitions, and the driver's state), the `Dyn` interner,
/// and (when `TLX_VALUE_STORE` is active) the run's value store, so that a
/// recovered run encodes states as this one does; the TLCSet registers.
impl tlx_runtime::Checkpointed for EncModel {
    fn files(&self) -> Result<Vec<(String, Vec<u8>)>, String> {
        let mut w = tlx_value::ser::Writer::new();
        tlx_layout::ser::write_dyn_table(&mut w, &tlx_layout::dynval::snapshot())
            .map_err(|e| format!("cannot write the Dyn interner to a checkpoint: {e}"))?;
        let mut files = vec![
            (tlx_eval::model::STRINGS_FILE.to_string(), tlx_eval::model::strings_snapshot()),
            (SPECULATION_FILE.to_string(), self.speculation.clone()),
            (DYN_FILE.to_string(), w.into_bytes()),
        ];
        if let Some(store) = &self.checkpoint_store {
            let mut sw = tlx_value::ser::Writer::new();
            tlx_layout::ser::write_store(&mut sw, store).map_err(|e| format!("cannot write the value store to a checkpoint: {e}"))?;
            files.push((STORE_FILE.to_string(), sw.into_bytes()));
        }
        Ok(files)
    }
    fn worker_snapshot(&self) -> Result<Vec<u8>, String> {
        self.base.ip.registers_snapshot()
    }
    fn main_snapshot(&self) -> Result<Vec<u8>, String> {
        self.base.ip.main_registers_snapshot()
    }
    fn restore_workers(&self, main: &[u8], snaps: &[Vec<u8>]) -> Result<(), String> {
        tlx_runtime::Checkpointed::restore_workers(&*self.base, main, snaps)
    }
    fn keep_checkpoint(&self) -> bool {
        self.checkpoint_store.as_ref().is_some_and(|s| s.is_full())
    }
}

/// Queued states are their encodings (docs/scale.md §5.1).
impl tlx_runtime::StateCodec<EState> for EncModel {
    fn words(&self) -> usize {
        self.escape.as_ref().map_or(self.layout.words, |e| e.codec.words())
    }
    fn encode(&self, s: &EState, out: &mut [u64]) -> u64 {
        self.check_state_model(s);
        match &self.escape {
            Some(e) => e.codec.queue_words(&s.words, out),
            None => out.copy_from_slice(&s.words),
        }
        s.fp
    }
    fn validate(&self, w: &[u64]) -> Result<(), String> {
        self.escape.as_ref().map_or_else(|| self.layout.validate_canonical_words(w), |e| e.codec.validate(w))
    }
    fn checkpoint_words<'a>(&self, src: &'a [u64], buf: &'a mut Vec<u64>) -> &'a [u64] {
        let Some(sem) = &self.sem else { return src };
        let Some(store) = &sem.store else { return src };
        if sem.state.is_empty() {
            return src;
        }
        buf.clear();
        buf.extend_from_slice(src);
        for &off in &sem.state {
            buf[off] = store.checkpoint_handle(buf[off]);
        }
        buf
    }
    fn recover_words<'a>(&self, src: &'a [u64], buf: &'a mut Vec<u64>) -> Result<&'a [u64], String> {
        let words: &[u64] = match &self.sem {
            Some(sem) if !sem.state.is_empty() => {
                let store = sem.store.as_ref().expect("Ref offsets imply a store");
                if src.len() < self.layout.words {
                    return Err("short encoded state".into());
                }
                buf.clear();
                buf.extend_from_slice(src);
                for &off in &sem.state {
                    buf[off] = store.recover_handle(buf[off])?;
                }
                buf
            }
            _ => src,
        };
        <Self as tlx_runtime::StateCodec<EState>>::validate(self, words)?;
        Ok(words)
    }
    fn decode(&self, w: &[u64], depth: u32, fp: u64) -> EState {
        <Self as tlx_runtime::StateCodec<EState>>::validate(self, w).unwrap_or_else(|e| panic!("{e}"));
        // SAFETY: validation checks all active Dyn handles and publication.
        unsafe { self.decode_trusted(w, depth, fp) }
    }
    fn decode_into(&self, w: &[u64], depth: u32, fp: u64, old: EState) -> EState {
        <Self as tlx_runtime::StateCodec<EState>>::validate(self, w).unwrap_or_else(|e| panic!("{e}"));
        // SAFETY: validation checks all active Dyn handles and publication.
        unsafe { self.decode_into_trusted(w, depth, fp, old) }
    }
    unsafe fn decode_trusted(&self, w: &[u64], depth: u32, fp: u64) -> EState {
        let w = match &self.escape {
            Some(e) if !e.codec.is_escaped(w) => &w[..self.layout.words],
            _ => w,
        };
        EState {
            words: StateWords::from_slice(w),
            level: depth,
            fp,
            #[cfg(debug_assertions)]
            model: self.id,
        }
    }
    unsafe fn decode_into_trusted(&self, w: &[u64], depth: u32, fp: u64, mut old: EState) -> EState {
        let w = match &self.escape {
            Some(e) if !e.codec.is_escaped(w) => &w[..self.layout.words],
            _ => w,
        };
        old.words.assign_slice(w);
        EState {
            words: old.words,
            level: depth,
            fp,
            #[cfg(debug_assertions)]
            model: self.id,
        }
    }
}

#[cfg(test)]
mod tests {
    use std::sync::Arc;

    use tlx_layout::{Layout, Shape};
    use tlx_runtime::StateCodec;
    use tlx_value::Value;

    use super::*;
    use crate::settings::Settings;

    fn test_model(vars: Vec<Shape>, escape: bool) -> EncModel {
        let var_names: Vec<String> = (0..vars.len()).map(|i| format!("v{i}")).collect();
        let init = var_names.iter().map(|v| format!("{v} = 0")).collect::<Vec<_>>().join(" /\\ ");
        let next = var_names.iter().map(|v| format!("{v}' = {v}")).collect::<Vec<_>>().join(" /\\ ");
        let src = format!(
            "---- MODULE CodecWords ----\nEXTENDS Integers\nVARIABLES {}\nInit == {init}\nNext == {next}\n====\n",
            var_names.join(", ")
        );
        let base = Arc::new(tlx_testkit::spec::load(&src, "INIT Init\nNEXT Next\n"));
        let settings = Settings::from_lookup(|k| match k {
            "TLX_NO_NATIVE" => Some("1".into()),
            "TLX_ESCAPE" if escape => Some("1".into()),
            _ => None,
        })
        .unwrap();
        EncModel::new(base, Arc::new(Layout::new(vars)), vec![], &settings)
    }

    #[test]
    fn decode_into_trusted_reuses_heap_buffer_and_transitions_inline_heap() {
        // 1. Wide (> 4 words) layout: decode_into_trusted reuses old.words heap allocation.
        //    Each full-span Int (lo=0, hi=i64::MAX -> 63 bits) occupies its own word.
        let wide_int = Shape::Int { lo: 0, hi: i64::MAX };
        let wide = test_model(vec![wide_int.clone(); 6], false);
        assert_eq!(wide.layout.words, 6);
        let a = [1u64, 2, 3, 4, 5, 6];
        let b = [10u64, 20, 30, 40, 50, 60];
        // SAFETY: words are valid canonical Int encodings for `wide`'s layout.
        let first = unsafe { wide.decode_trusted(&a, 1, 11) };
        assert!(!first.words.is_inline());
        let ptr = first.words.as_ptr();
        // SAFETY: words are valid canonical Int encodings for `wide`'s layout.
        let second = unsafe { wide.decode_into_trusted(&b, 2, 22, first) };
        assert!(!second.words.is_inline());
        assert_eq!(second.words.as_ptr(), ptr, "decode_into_trusted must reuse > 4 word heap buffer");
        assert_eq!(second.words(), &b);
        assert_eq!((second.level, second.fp), (2, 22));

        // 2. Escape mode with 3-word inline layout (escaped queue width = 3 + 3 = 6 > 4):
        //    transitions cleanly between inline (<= 4) and escaped heap (> 4) forms.
        //    Use 64-bit full-span Int for the first two slots so layout stays 3 words
        //    while slot 2 (`Int 0..10`) still triggers escape on `99`.
        let esc = test_model(vec![wide_int.clone(), wide_int, Shape::Int { lo: 0, hi: 10 }], true);
        let codec = &esc.escape.as_ref().unwrap().codec;
        assert_eq!(esc.layout.words, 3);
        assert_eq!(codec.words(), 6);
        let inline_vals = [Value::Int(1), Value::Int(2), Value::Int(3)];
        let escaped_vals = [Value::Int(1), Value::Int(2), Value::Int(99)];
        let mut q_inline = vec![0u64; codec.words()];
        let mut q_escaped = vec![0u64; codec.words()];
        let enc_in = codec.encode(&inline_vals).unwrap();
        let enc_es = codec.encode(&escaped_vals).unwrap();
        codec.queue_words(&enc_in, &mut q_inline);
        codec.queue_words(&enc_es, &mut q_escaped);

        // Start inline (3 words), transition to escaped (6 words, heap), then back to inline (3 words).
        // SAFETY: encoded by `esc`'s matching escape codec.
        let s1 = unsafe { esc.decode_trusted(&q_inline, 1, 1) };
        assert!(s1.words.is_inline());
        assert_eq!(s1.words().len(), 3);
        // SAFETY: encoded by `esc`'s matching escape codec.
        let s2 = unsafe { esc.decode_into_trusted(&q_escaped, 2, 2, s1) };
        assert!(!s2.words.is_inline());
        assert_eq!(s2.words().len(), 6);
        let ptr_es = s2.words.as_ptr();
        // Same-width escaped -> escaped reuses heap buffer.
        // SAFETY: encoded by `esc`'s matching escape codec.
        let s3 = unsafe { esc.decode_into_trusted(&q_escaped, 3, 3, s2) };
        assert_eq!(s3.words.as_ptr(), ptr_es);
        // Transition escaped (6 words) -> inline (3 words) drops heap buffer and stores inline.
        // SAFETY: encoded by `esc`'s matching escape codec.
        let s4 = unsafe { esc.decode_into_trusted(&q_inline, 4, 4, s3) };
        assert!(s4.words.is_inline());
        assert_eq!(s4.words().len(), 3);
    }

    #[test]
    fn cache_mem_shrink_evicts_decoded_state_cache() {
        let _guard = crate::exec::PressureGuard::lock();
        let m = test_model(vec![Shape::Int { lo: 0, hi: 10 }, Shape::Int { lo: 0, hi: 10 }], false);
        let mut s0 = vec![0u64; m.layout.words];
        let mut s1 = vec![0u64; m.layout.words];
        m.layout.encode_state(&[Value::Int(1), Value::Int(2)], &mut s0).unwrap();
        m.layout.encode_state(&[Value::Int(3), Value::Int(4)], &mut s1).unwrap();

        let v0 = m.cached_values(&s0, true);
        let v1 = m.cached_values(&s1, false);
        assert!(Arc::ptr_eq(&v0, &m.cached_values(&s0, true)), "slot 0 must hit before shrink");
        assert!(Arc::ptr_eq(&v1, &m.cached_values(&s1, false)), "slot 1 must hit before shrink");
        assert_eq!(Arc::strong_count(&v0), 2, "DECODED slot 0 must hold one reference");
        assert_eq!(Arc::strong_count(&v1), 2, "DECODED slot 1 must hold one reference");
        assert!(tlx_runtime::cache_mem::has_populated(), "populating DECODED must signal cache_mem");

        assert!(tlx_runtime::cache_mem::shrink(), "cache_mem::shrink must advance epoch when DECODED is populated");

        let v0_after = m.cached_values(&s0, true);
        assert!(!Arc::ptr_eq(&v0, &v0_after), "cached_values must miss and re-decode after cache_mem::shrink");
        assert_eq!(Arc::strong_count(&v0), 1, "previous slot 0 Arc must be evicted after shrink");
        assert_eq!(Arc::strong_count(&v1), 1, "previous slot 1 Arc must also be evicted when epoch syncs");
    }

    #[test]
    fn should_collect_on_pressure_tracks_clamped_growth_threshold_across_gc() {
        use tlx_layout::store::StoreRef;
        use tlx_runtime::StoreGc;

        let budget = 64 << 20; // 64 MiB -> soft_limit starts at 32 MiB; pressure threshold = clamp(2 MiB, 4 MiB, 256 MiB) = 4 MiB.
        let store = StoreRef::new(budget);
        let m = test_model(vec![Shape::Ref(store.clone())], false);
        assert!(!m.needs_gc());
        assert!(!m.should_collect_on_pressure(budget));

        // Allocate ~4.5 MiB of nodes: well below Store::soft_limit (32 MiB), above 4 MiB pressure threshold.
        let mut last = 0u64;
        let mut i = 0i64;
        while store.uncollected_growth_bytes() < (4 << 20) + (512 << 10) {
            let v = Value::tuple((0..512).map(|k| Value::Int(i * 512 + k)).collect());
            last = store.freeze(&v).unwrap();
            i += 1;
        }
        assert!(!m.needs_gc(), "store must stay well below its isolated soft_limit");
        assert!(m.should_collect_on_pressure(budget), "64 MiB budget threshold (4 MiB) must trigger");
        assert!(!m.should_collect_on_pressure(16 << 30), "16 GiB budget threshold (clamped at 256 MiB) must not trigger on 4.5 MiB growth");

        // Sweeping resets uncollected_growth_bytes() to 0 so pressure relief stops triggering.
        let res = m.collect(&mut |mark| {
            mark(last);
            Ok(())
        });
        assert!(res.is_ok());
        assert_eq!(store.uncollected_growth_bytes(), 0);
        assert!(!m.should_collect_on_pressure(budget), "must not re-trigger immediately after sweep");
    }
}
