//! Closure-compiled IR executor (docs/design.md §6.6).
//!
//! Each lowered function (action, predicate, compiled `FnDef`) is compiled
//! once into a tree of boxed closures, specialized by representation:
//! booleans and integers are returned unboxed, encoded values are written
//! into fixed word slots of a per-function frame (no allocation per node),
//! boxed values (`Ty::Val`) are `tlx_value::Value`s. Temps are resolved to
//! frame slots at compile time. Interpreter fallbacks (`Interp`, `ValOp`)
//! call the interpreter.
//!
//! Every IR node is covered. A function that fails to compile (an
//! internal representation mismatch) is treated as unlowered
//! and run by the interpreter.
//!
//! Entry points: actions and Init (`run_action_words`, `run_init_words`),
//! state and transition predicates (`eval_pred_words`, `eval_trans_words`), and
//! expressions over a function's temps (`ExprProg`: mixed-mode host
//! regions, `eval_region`, and the VIEW, `eval_words`).

mod compile;
mod expr;
mod frame;
mod stmt;
#[cfg(test)]
mod tests;

pub(crate) use self::compile::{rejection_fixpoint, BoolF, Code, EncF, FnProg, IntF, StmtF, ValF};
pub use self::compile::{ActionProg, Compiled, ExprProg, NotCovered, NotCoveredReason, PredProg, Program};
#[cfg(test)]
pub(crate) use self::expr::{allocation_bytes, allocations};
use self::frame::{
    acquire_bufs, prep_s1, recycle_callee_frame, recycle_spare_s1, release_bufs, BufKind, Bufs, SpareS1, SP_CONST, SP_FRAME, SP_S0, SP_S1,
};
pub(crate) use self::frame::{copy_words, move_words, Frame, FrameSize, Loc};

use std::sync::Arc;

use tlx_eval::eval::{Ctx, DefCache};
use tlx_eval::{EvalError, Interp};
use tlx_value::Value;

use super::{S0Decoder, StateKeys};
use crate::ir::*;
use crate::types::Typing;

type R<T> = Result<T, EvalError>;

/// The program a compiled function belongs to, and how it runs.
#[derive(Clone, Copy)]
pub struct Run<'a> {
    pub ip: &'a Arc<Interp>,
    pub typing: &'a Typing,
    pub prog: &'a Program,
    /// `TLCGet("level")`.
    pub level: u32,
    /// Decoder of the encoded current state (default: the layout's).
    pub decoder: Option<&'a S0Decoder<'a>>,
    /// Memo scope of pure interpreter fallbacks (0: off; `exec::memo`).
    pub memo: u64,
}

impl<'a> Run<'a> {
    /// A run over encoded states of `typing`.
    pub fn words(ip: &'a Arc<Interp>, typing: &'a Typing, prog: &'a Program, level: u32) -> Run<'a> {
        Run { ip, typing, prog, level, decoder: None, memo: 0 }
    }

    pub fn with_decoder(mut self, d: &'a S0Decoder<'a>) -> Run<'a> {
        self.decoder = Some(d);
        self
    }

    /// Memoize pure interpreter fallbacks in scope `id` (0: off; see
    /// `memo::MemoScope::exec_id`).
    pub fn with_memo(mut self, id: u64) -> Run<'a> {
        self.memo = id;
        self
    }
}

/// The execution context of a compiled function.
///
/// Implements [`Drop`] so every exit path — normal return, evaluation error,
/// and panic unwinding — drops all boxed [`Value`] references (`fr.vv`,
/// `pool[..].vv`, `s1_dec`, `spare_s1`, `s0_vals`, `cache`) and returns the
/// scrubbed buffers to their thread-local pool.
pub struct Fx<'a> {
    ip: &'a Arc<Interp>,
    t: &'a Typing,
    funcs: &'a [Option<FnProg>],
    /// Encoded current state (empty in Init).
    s0: &'a [u64],
    /// No current state (Init): state variables are read from the next
    /// state.
    init: bool,
    /// Encoded constants of the running function.
    consts: &'a [u64],
    /// Current state values (decoded on demand).
    s0_vals: Option<Arc<[Value]>>,
    decoder: Option<&'a S0Decoder<'a>>,
    /// Encoded next state, unless borrowed (`s1_ext`).
    s1: Vec<u64>,
    /// A borrowed, read-only encoded next state (a complete one, or the C
    /// code's `s1` in a mixed-mode region); None: `s1`.
    s1_ext: Option<&'a [u64]>,
    assigned: Vec<bool>,
    /// The decoded assigned next-state variables (None: not decoded yet).
    s1_dec: Vec<Option<Value>>,
    /// The next-state variables interpreter fallbacks may read (only those
    /// are decoded); None: all assigned ones.
    s1_reads: Option<&'a [u32]>,
    /// A next state is in scope (actions, transition predicates).
    has_s1: bool,
    /// Batch state-generation mode (`run_action_words` / `run_init_words`,
    /// excluding nested `ENABLED` probes): `EncModel` buffers every emitted
    /// successor into `StateBatch` before checking invariants, so statement
    /// loops over large streaming domains (`SUBSET S`, `kSubset(k, S)`) bail
    /// out to `InterpModel` instead of materializing or buffering `O(2^|S|)`.
    batch_emit: bool,
    fr: Frame,
    pool: Vec<Frame>,
    counts: Vec<u64>,
    /// Unused next-state buffers of `ENABLED`.
    spare_s1: Vec<SpareS1>,
    /// Thread-local pool that owns this activation's reusable buffers.
    buf_kind: BufKind,
    level: u32,
    depth: u32,
    calls: u64,
    /// Memo scope of pure interpreter fallbacks (0: off).
    memo: u64,
    composed: u64,
    /// The definition cache of the interpreter fallbacks (made on first
    /// use; `cache_primed`: it may hold next-state values, the next state
    /// being complete).
    cache: Option<DefCache<'a>>,
    cache_primed: bool,
}

impl Drop for Fx<'_> {
    fn drop(&mut self) {
        self.s0_vals = None;
        self.cache = None;
        let fr = match self.buf_kind {
            BufKind::Main => std::mem::take(&mut self.fr),
            // Composition frames borrow their parent's `Frame`; never pool a
            // frame into `COMPOSITION_BUFS`, and drop any remaining values on
            // unwind immediately.
            BufKind::Composition => {
                self.fr.clear_values();
                Frame::default()
            }
        };
        let bufs = Bufs {
            fr,
            pool: std::mem::take(&mut self.pool),
            s1: std::mem::take(&mut self.s1),
            assigned: std::mem::take(&mut self.assigned),
            s1_dec: std::mem::take(&mut self.s1_dec),
            counts: std::mem::take(&mut self.counts),
            spare_s1: std::mem::take(&mut self.spare_s1),
        };
        release_bufs(self.buf_kind, bufs);
    }
}

impl<'a> Fx<'a> {
    fn base(ip: &'a Arc<Interp>, t: &'a Typing, funcs: &'a [Option<FnProg>], consts: &'a [u64], buf_kind: BufKind, b: Bufs) -> Fx<'a> {
        let Bufs { fr, pool, s1, assigned, s1_dec, counts, spare_s1 } = b;
        Fx {
            ip,
            t,
            funcs,
            s0: &[],
            init: false,
            consts,
            s0_vals: None,
            decoder: None,
            s1,
            s1_ext: None,
            assigned,
            s1_dec,
            s1_reads: None,
            has_s1: false,
            batch_emit: false,
            fr,
            pool,
            counts,
            spare_s1,
            buf_kind,
            level: 0,
            depth: 0,
            calls: 0,
            memo: 0,
            composed: 0,
            cache: None,
            cache_primed: false,
        }
    }

    fn new(r: &Run<'a>, frame: FrameSize, consts: &'a [u64], has_s1: bool) -> Fx<'a> {
        let mut b = acquire_bufs(BufKind::Main);
        b.fr.fit(frame);
        let nvars = r.ip.prog.vars.len();
        prep_s1(&mut b.s1, &r.typing.layout);
        if b.assigned.len() != nvars {
            b.assigned.clear();
            b.assigned.resize(nvars, false);
        }
        debug_assert!(b.assigned.iter().all(|a| !a), "pooled assigned flags must be cleared on release");
        b.s1_dec.clear();
        b.s1_dec.resize(nvars, None);
        b.counts.clear();
        let mut fx = Fx::base(r.ip, r.typing, &r.prog.funcs, consts, BufKind::Main, b);
        fx.decoder = r.decoder;
        fx.has_s1 = has_s1;
        fx.level = r.level;
        fx.memo = r.memo;
        fx
    }

    /// A private action frame over another current state. Captured temps
    /// retain their values; definition caches and the partial next state do not.
    /// Temporaries and scratch slots are unique across the statement tree,
    /// so the child can borrow the frame buffer and return it after execution.
    fn composition_frame<'b>(&'b mut self, s0: &'b [u64], same_current: bool) -> Fx<'b> {
        let mut b = acquire_bufs(BufKind::Composition);
        prep_s1(&mut b.s1, &self.t.layout);
        b.assigned.clear();
        b.assigned.resize(self.assigned.len(), false);
        b.s1_dec.clear();
        b.s1_dec.resize(self.assigned.len(), None);
        b.counts.clear();
        b.counts.extend_from_slice(&self.counts);
        b.fr = std::mem::take(&mut self.fr);
        let mut fx = Fx::base(self.ip, self.t, self.funcs, self.consts, BufKind::Composition, b);
        fx.s0 = s0;
        // The first operand uses the parent's immutable current state.
        // Reuse its decoder without sharing any next-state/definition cache;
        // the second operand must decode its own intermediate state.
        if same_current {
            fx.s0_vals = self.s0_vals.clone();
            fx.decoder = self.decoder;
        }
        fx.has_s1 = true;
        fx.batch_emit = self.batch_emit;
        fx.level = self.level;
        fx.depth = self.depth;
        fx.calls = self.calls;
        fx
    }

    /// Return the borrowed parent [`Frame`] intact and drop `self` so the
    /// remaining scrubbed composition buffers return to `COMPOSITION_BUFS`.
    fn finish_composition(mut self) -> Frame {
        debug_assert_eq!(self.buf_kind, BufKind::Composition);
        std::mem::take(&mut self.fr)
    }

    /// Scrub boxed values from a callee [`Frame`] immediately and return it to
    /// `self.pool` if within budget.
    #[inline]
    pub(super) fn recycle_frame(&mut self, fr: Frame) {
        recycle_callee_frame(&mut self.pool, fr);
    }

    /// Scrub boxed values and assignment flags from an `ENABLED` next-state
    /// buffer immediately and return it to `self.spare_s1` if within budget.
    #[inline]
    pub(super) fn recycle_spare_s1(&mut self, sp: SpareS1) {
        recycle_spare_s1(&mut self.spare_s1, sp);
    }

    fn typing(&self) -> &'a Typing {
        self.t
    }

    /// The encoded next state.
    #[inline]
    fn s1w(&self) -> &[u64] {
        match self.s1_ext {
            Some(w) => w,
            None => &self.s1,
        }
    }

    /// The words at `l` (`n` of them).
    #[inline]
    fn get(&self, l: Loc, n: usize) -> &[u64] {
        let o = l.off();
        match l.space() {
            SP_FRAME => &self.fr.w[o..o + n],
            SP_S0 => &self.s0[o..o + n],
            SP_S1 => &self.s1w()[o..o + n],
            _ => &self.consts[o..o + n],
        }
    }

    /// Word `i` at `l`.
    #[inline]
    fn word(&self, l: Loc, i: usize) -> u64 {
        let o = l.off() + i;
        match l.space() {
            SP_FRAME => self.fr.w[o],
            SP_S0 => self.s0[o],
            SP_S1 => self.s1w()[o],
            _ => self.consts[o],
        }
    }

    /// Copy the `n` words at `src` to frame offset `dst`.
    #[inline]
    fn copy_to(&mut self, src: Loc, dst: usize, n: usize) {
        let o = src.off();
        match src.space() {
            SP_FRAME => move_words(&mut self.fr.w, o, n, dst),
            SP_S0 => copy_words(&mut self.fr.w[dst..dst + n], &self.s0[o..o + n]),
            SP_S1 => {
                let s1 = match self.s1_ext {
                    Some(w) => w,
                    None => &self.s1[..],
                };
                copy_words(&mut self.fr.w[dst..dst + n], &s1[o..o + n])
            }
            _ => copy_words(&mut self.fr.w[dst..dst + n], &self.consts[o..o + n]),
        }
    }

    /// Copy the `n` words at `src` to offset `dst` of the (owned) next
    /// state.
    #[inline]
    fn copy_to_s1(&mut self, src: Loc, dst: usize, n: usize) {
        debug_assert!(self.s1_ext.is_none(), "assignment to a borrowed next state");
        let o = src.off();
        match src.space() {
            SP_FRAME => copy_words(&mut self.s1[dst..dst + n], &self.fr.w[o..o + n]),
            SP_S0 => copy_words(&mut self.s1[dst..dst + n], &self.s0[o..o + n]),
            SP_S1 => move_words(&mut self.s1, o, n, dst),
            _ => copy_words(&mut self.s1[dst..dst + n], &self.consts[o..o + n]),
        }
    }

    /// The current state's values.
    fn s0_values(&mut self) -> R<&[Value]> {
        if self.init {
            return Err(EvalError::new("internal: current state read in Init"));
        }
        if self.s0_vals.is_none() {
            let vals = match self.decoder {
                Some(d) => d(self.s0),
                // SAFETY: valid state words with published Dyn handles.
                None => unsafe { self.typing().layout.decode_state_unchecked(self.s0) }.into(),
            };
            self.s0_vals = Some(vals);
        }
        Ok(self.s0_vals.as_deref().expect("decoded above"))
    }

    /// Decode the assigned next-state variables not decoded yet (encoded
    /// mode; only those in `s1_reads` if given).
    fn decode_s1(&mut self) {
        let t = self.t;
        let w = match self.s1_ext {
            Some(w) => w,
            None => &self.s1[..],
        };
        let (assigned, dec) = (&self.assigned, &mut self.s1_dec);
        let mut one = |i: usize| {
            if assigned[i] && dec[i].is_none() {
                dec[i] = Some(
                    // SAFETY: valid words from the matching encoder/program, with published Dyn handles.
                    unsafe { t.layout.decode_var_unchecked(i, w) },
                );
            }
        };
        match self.s1_reads {
            Some(vs) => vs.iter().for_each(|&i| one(i as usize)),
            None => (0..assigned.len()).for_each(one),
        }
    }

    /// Whether every next-state variable is assigned (primed definition
    /// values may then be cached: the next state stays fixed).
    fn s1_complete(&self) -> bool {
        self.has_s1 && self.assigned.iter().all(|a| *a)
    }

    /// Run `f` with an interpreter context for the current and next state.
    fn with_ctx<T>(&mut self, f: impl FnOnce(&Arc<Interp>, &Ctx) -> R<T>) -> R<T> {
        if self.has_s1 {
            self.decode_s1();
        }
        if self.init {
            return f(self.ip, &Ctx::init(&self.s1_dec));
        }
        self.s0_values()?;
        let s0: &[Value] = self.s0_vals.as_deref().expect("decoded above");
        if self.cache.is_none() {
            self.cache = Some(self.new_cache());
        }
        let cache = self.cache.as_ref().expect("made above");
        let cx = if self.has_s1 {
            Ctx::action(s0, &self.s1_dec, self.level).with_cache(cache)
        } else {
            Ctx::state(s0, self.level).with_cache(cache)
        };
        f(self.ip, &cx)
    }

    /// The definition cache of the interpreter fallbacks.
    fn cache(&mut self) -> &mut DefCache<'a> {
        if self.cache.is_none() {
            self.cache = Some(self.new_cache());
        }
        self.cache.as_mut().expect("made above")
    }

    /// A definition cache for this run. On encoded states it shares the
    /// memos of the current and (if complete) next state with the other
    /// runs on the same states (`def_memo`): the interpreter fallbacks of
    /// every region, predicate and action property evaluated on a state
    /// or a step compute each state-level definition once.
    fn new_cache(&self) -> DefCache<'a> {
        if !self.init {
            // (A complete next state is borrowed: transition predicates
            // and regions.)
            let s1 = self.s1_ext.filter(|_| self.cache_primed);
            DefCache::from_source(Box::new(StateKeys { ip: self.ip, layout: &self.t.layout, s0: self.s0, s1 }), self.cache_primed)
        } else if self.cache_primed {
            DefCache::default()
        } else {
            DefCache::unprimed()
        }
    }
}

/// Run a compiled action on an encoded state, handing each successor to
/// `emit` (false: stop). An error means the caller must evaluate the
/// action otherwise.
/// # Safety
/// Input words (states and region arguments) must have the program's encodings;
/// all active Dyn handles must satisfy `tlx_layout::dynval::lookup_unchecked`'s
/// valid-handle and publication contract. The typing and program must match.
pub unsafe fn run_action_words(r: &Run<'_>, a: &ActionProg, s0: &[u64], emit: &mut dyn FnMut(&[u64]) -> R<bool>) -> R<bool> {
    // SAFETY: forwarded directly to `run_action_words_with_params` with an empty parameter slice.
    unsafe { run_action_words_with_params(r, a, s0, &[], emit) }
}

/// Run a compiled (possibly parameterized) action template on an encoded state
/// with encoded parameter row `params` matching `a.params`.
/// # Safety
/// Input words (states, parameter words, and region arguments) must have the
/// program's encodings; all active Dyn handles must satisfy
/// `tlx_layout::dynval::lookup_unchecked`'s valid-handle and publication
/// contract. `params` must match the verified parameter-row layout of `a`.
pub unsafe fn run_action_words_with_params(
    r: &Run<'_>,
    a: &ActionProg,
    s0: &[u64],
    params: &[u64],
    emit: &mut dyn FnMut(&[u64]) -> R<bool>,
) -> R<bool> {
    let mut fx = Fx::new(r, a.frame, &a.consts, true);
    fx.s0 = s0;
    fx.batch_emit = true;
    let mut off = 0usize;
    for &(slot, ty) in &a.params {
        match (slot, ty) {
            (expr::Slot::I(k), Ty::Bool) => {
                fx.fr.iv[k] = (params[off] != 0) as i64;
                off += 1;
            }
            (expr::Slot::I(k), Ty::Int) => {
                fx.fr.iv[k] = params[off] as i64;
                off += 1;
            }
            (expr::Slot::W(dst, n), Ty::Enc(_)) => {
                fx.fr.w[dst..dst + n].copy_from_slice(&params[off..off + n]);
                off += n;
            }
            (slot, ty) => return Err(EvalError::new(format!("internal: unsupported action parameter {ty:?} ({slot:?})"))),
        }
    }
    debug_assert_eq!(off, params.len(), "action parameter row width mismatch");
    let mut out = |fx: &mut Fx| emit(fx.s1w());
    let res = (a.body)(&mut fx, &mut out);
    if res.is_ok() {
        fx.ip.count_composed_states(fx.composed);
    }
    res
}

/// Run compiled Init (encoded), handing each initial state to `emit`.
pub fn run_init_words(r: &Run<'_>, a: &ActionProg, emit: &mut dyn FnMut(&[u64]) -> R<bool>) -> R<bool> {
    let mut fx = Fx::new(r, a.frame, &a.consts, true);
    fx.init = true;
    fx.batch_emit = true;
    let mut out = |fx: &mut Fx| emit(fx.s1w());
    (a.body)(&mut fx, &mut out)
}

/// Evaluate a compiled state predicate on an encoded state.
/// # Safety
/// Input words (states and region arguments) must have the program's encodings;
/// all active Dyn handles must satisfy `tlx_layout::dynval::lookup_unchecked`'s
/// valid-handle and publication contract. The typing and program must match.
pub unsafe fn eval_pred_words(r: &Run<'_>, p: &PredProg, s0: &[u64]) -> R<bool> {
    let mut fx = Fx::new(r, p.frame, &p.consts, false);
    fx.s0 = s0;
    (p.body)(&mut fx)
}

/// Evaluate a compiled transition predicate (action property) on the
/// encoded step `s0` -> `s1`.
/// # Safety
/// Input words (states and region arguments) must have the program's encodings;
/// all active Dyn handles must satisfy `tlx_layout::dynval::lookup_unchecked`'s
/// valid-handle and publication contract. The typing and program must match.
pub unsafe fn eval_trans_words(r: &Run<'_>, p: &PredProg, s0: &[u64], s1: &[u64]) -> R<bool> {
    let mut fx = Fx::new(r, p.frame, &p.consts, true);
    fx.s0 = s0;
    fx.s1_ext = Some(s1);
    fx.assigned.fill(true);
    // The next state is complete: primed evaluations may be memoized too.
    fx.cache_primed = true;
    (p.body)(&mut fx)
}

/// Evaluate a compiled expression of encoded type on the encoded state
/// `s0` (a state-level context; no inputs), appending its words to `out`.
/// # Safety
/// Input words (states and region arguments) must have the program's encodings;
/// all active Dyn handles must satisfy `tlx_layout::dynval::lookup_unchecked`'s
/// valid-handle and publication contract. The typing and program must match.
pub unsafe fn eval_words(r: &Run<'_>, p: &ExprProg, s0: &[u64], out: &mut Vec<u64>) -> R<()> {
    let mut fx = Fx::new(r, p.frame, &p.consts, false);
    fx.s0 = s0;
    match &p.body {
        Code::E(f, n) => f(&mut fx).map(|l| out.extend_from_slice(fx.get(l, *n))),
        _ => Err(EvalError::new("internal: not an encoded expression")),
    }
}

/// Evaluate a mixed-mode host region (docs/mixed-mode.md §5): `s0` is
/// the current state (None in Init), `s1` the next state in scope (None
/// in state predicates), of which interpreter fallbacks read the
/// variables `s1_reads` (None: all assigned ones); `args` are the
/// region's inputs, in the order of the inputs it was compiled with.
/// # Safety
/// Input words (states and region arguments) must have the program's encodings;
/// all active Dyn handles must satisfy `tlx_layout::dynval::lookup_unchecked`'s
/// valid-handle and publication contract. The typing and program must match.
pub unsafe fn eval_region<'a>(
    r: &Run<'a>,
    p: &'a ExprProg,
    s0: Option<&'a [u64]>,
    s1: Option<super::S1View<'a>>,
    s1_reads: Option<&'a [u32]>,
    args: &tlx_native::mixed::Args<'_>,
) -> R<tlx_native::mixed::Out> {
    use tlx_native::mixed::{In, Out};
    let mut fx = Fx::new(r, p.frame, &p.consts, s1.is_some());
    match s0 {
        Some(w) => fx.s0 = w,
        None => fx.init = true,
    }
    fx.s1_reads = s1_reads;
    if let Some(v) = s1 {
        fx.s1_ext = Some(v.words);
        fx.assigned.copy_from_slice(v.assigned);
        if v.assigned.iter().all(|a| *a) {
            // A complete next state: primed evaluations may be memoized.
            fx.cache_primed = true;
        }
    }
    for (i, (slot, ty)) in p.inputs.iter().enumerate() {
        match (*slot, *ty, args.get(i)) {
            (expr::Slot::I(k), Ty::Bool, In::Int(x)) => fx.fr.iv[k] = (x != 0) as i64,
            (expr::Slot::I(k), Ty::Int, In::Int(x)) => fx.fr.iv[k] = x,
            (expr::Slot::W(off, n), Ty::Enc(_), In::Words(w)) if w.len() == n => fx.fr.w[off..off + n].copy_from_slice(w),
            (expr::Slot::V(k), Ty::Val, In::Val(v)) => fx.fr.vv[k] = Some(v.clone()),
            (slot, ty, x) => panic!("region input {i} is {x:?}, expected {ty:?} ({slot:?})"),
        }
    }
    match &p.body {
        Code::B(f) => f(&mut fx).map(Out::Bool),
        Code::I(f) => f(&mut fx).map(Out::Int),
        Code::E(f, n) => f(&mut fx).map(|l| Out::Words(fx.get(l, *n).into())),
        Code::V(f) => f(&mut fx).map(Out::Val),
    }
}

#[cfg(test)]
pub(super) struct CheckedRunner {
    ip: Arc<Interp>,
    typing: Typing,
    prog: Program,
}

#[cfg(test)]
impl CheckedRunner {
    pub(super) fn new(ip: Arc<Interp>, typing: Typing) -> Self {
        let prog = Program::new(&typing);
        Self { ip, typing, prog }
    }

    pub(super) fn encode_state(&self, vals: &[Value]) -> Vec<u64> {
        let mut w = vec![0u64; self.typing.layout.words];
        self.typing.layout.encode_state(vals, &mut w).expect("test state encodes under runner layout");
        w
    }

    pub(super) fn run_action(&self, action: &ActionFn, s0_vals: &[Value], emit: &mut dyn FnMut(&[u64]) -> R<bool>) -> R<bool> {
        let prog = self.prog.action(&self.typing, action).expect("test action compiles");
        let s0 = self.encode_state(s0_vals);
        let run = Run::words(&self.ip, &self.typing, &self.prog, 1);
        // SAFETY: `prog` was compiled from `&self.typing`/`&self.prog` and `s0` was just encoded by `self.typing.layout`.
        unsafe { run_action_words(&run, &prog, &s0, emit) }
    }

    pub(super) fn eval_pred(&self, pred: &PredFn, s0_vals: &[Value]) -> R<bool> {
        let prog = self.prog.predicate(&self.typing, pred).expect("test predicate compiles");
        let s0 = self.encode_state(s0_vals);
        let run = Run::words(&self.ip, &self.typing, &self.prog, 1);
        // SAFETY: `prog` was compiled from `&self.typing`/`&self.prog` and `s0` was just encoded by `self.typing.layout`.
        unsafe { eval_pred_words(&run, &prog, &s0) }
    }

    pub(super) fn eval_words(&self, temps: &[Ty], expr: &Expr, s0_vals: &[Value], out: &mut Vec<u64>) -> R<()> {
        let prog = self.prog.expr(&self.typing, temps, &[], expr).expect("test expression compiles");
        let s0 = self.encode_state(s0_vals);
        let run = Run::words(&self.ip, &self.typing, &self.prog, 1);
        // SAFETY: `prog` was compiled from `&self.typing`/`&self.prog` and `s0` was just encoded by `self.typing.layout`.
        unsafe { eval_words(&run, &prog, &s0, out) }
    }
}
