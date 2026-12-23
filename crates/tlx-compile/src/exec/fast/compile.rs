//! Program admission, compiled closure handles, and transitive rejection
//! fixpoint for `exec::fast`.

use super::expr;
use super::frame::FrameSize;
use super::{Fx, R};
use crate::ir::*;
use crate::types::Typing;

pub(crate) type BoolF = Box<dyn Fn(&mut Fx) -> R<bool> + Send + Sync>;
pub(crate) type IntF = Box<dyn Fn(&mut Fx) -> R<i64> + Send + Sync>;
pub(crate) type EncF = Box<dyn Fn(&mut Fx) -> R<super::Loc> + Send + Sync>;
pub(crate) type ValF = Box<dyn Fn(&mut Fx) -> R<tlx_value::Value> + Send + Sync>;
/// A statement: runs its continuation, handing complete next states to
/// the emitter; false = stop.
pub(crate) type StmtF = Box<dyn Fn(&mut Fx, &mut dyn FnMut(&mut Fx) -> R<bool>) -> R<bool> + Send + Sync>;

/// A compiled expression, by representation (`Enc` with its word count).
pub(crate) enum Code {
    B(BoolF),
    I(IntF),
    E(EncF, usize),
    V(ValF),
}

/// A compiled `FnDef`.
pub(crate) struct FnProg {
    pub(super) params: Vec<expr::Slot>,
    pub(super) body: Code,
    pub(super) frame: FrameSize,
    pub(super) consts: Box<[u64]>,
    pub(super) budgeted: bool,
}

/// A compiled action or parameterized action template.
pub struct ActionProg {
    pub(super) params: Vec<(expr::Slot, Ty)>,
    pub(super) body: StmtF,
    pub(super) frame: FrameSize,
    pub(super) consts: Box<[u64]>,
}

/// A compiled predicate.
pub struct PredProg {
    pub(super) body: BoolF,
    pub(super) frame: FrameSize,
    pub(super) consts: Box<[u64]>,
}

/// A compiled expression over the temps of a lowered function, some of
/// which are inputs (mixed-mode host regions, the VIEW).
pub struct ExprProg {
    pub(super) body: Code,
    pub(super) inputs: Vec<(expr::Slot, Ty)>,
    pub(super) frame: FrameSize,
    pub(super) consts: Box<[u64]>,
}

/// The compiled functions of a lowering.
pub struct Program {
    pub(super) funcs: Vec<Option<FnProg>>,
    /// Why each function of the typing is not compiled (`None`: it is).
    /// Cold: built once, when the program is compiled, and read only where
    /// a diagnostic is formed (docs: CODE-24); the evaluation path never
    /// touches it. The table is what a `.ok()` would otherwise erase: the
    /// cause of a function the closure executor could not lower, including
    /// the callee a transitive rejection started at.
    reasons: Vec<Option<NotCoveredReason>>,
}

/// Why a function was not compiled.
pub type NotCovered = String;

/// Why a `FnDef` of a `Program` is not executed by the closure compiler.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum NotCoveredReason {
    /// The closure compiler rejected the function body itself.
    Body(NotCovered),
    /// The function calls one that is not compiled (the executor has no
    /// cross-function fallback): `func` is the callee, `cause` why it is
    /// not compiled.
    Callee { func: u32, cause: Box<NotCoveredReason> },
}

impl NotCoveredReason {
    /// The cause, with the function names of `typing`. Cold path.
    pub fn render(&self, typing: &Typing) -> String {
        match self {
            NotCoveredReason::Body(why) => why.clone(),
            NotCoveredReason::Callee { func, cause } => {
                let name = &typing.funcs[*func as usize].name;
                format!("calls uncompiled function {name}: {}", cause.render(typing))
            }
        }
    }
}

/// Prefix of the rejection a `Compiler` with `callees: None` (a lowered
/// action, predicate or host region, whose calls are resolved against the
/// compiled functions) reports for a callee that is not compiled
/// (`expr::Compiler::call`). `Program::explain` appends the cause the
/// reason table holds; the two must stay in step.
const CALL_OF_UNCOMPILED: &str = "call of uncompiled function ";

/// How many function reasons a diagnostic note names before it counts the
/// rest (a model may have many uncompiled functions; the note stays
/// scannable and the counts still tell the whole story).
const MAX_FUNCTION_REASONS: usize = 8;

/// The rejection fixpoint the compiled backends share (audit F7): a
/// function that calls one a backend cannot translate cannot be translated
/// either, so a rejection reaches every caller transitively.
///
/// `round` is one backend pass over its own candidates: it probes them in
/// the backend's order, records each rejection in the backend's own mask
/// and diagnostics, and returns whether it rejected any. The driver repeats
/// rounds until one rejects none. Only this "iterate to a fixpoint" fact is
/// shared; the probe, the candidate order, the mask, the function ids and
/// the definition pass stay in the backend (CODE-08: share the repeated
/// semantic decision, keep representation-specific loops; ARCH-08: the
/// backends discover nativeness differently, so this is not a generic
/// emission driver).
///
/// The closure backend snapshots its candidates once per round, while the
/// two emitters read their live mask; that choice decides which callee a
/// transitive rejection names, so it stays in each round.
pub(crate) fn rejection_fixpoint(mut round: impl FnMut() -> bool) {
    while round() {}
}

/// Null every function that calls one that is not compiled, recording the
/// transitive cause in `reasons` (the closure executor has no
/// cross-function fallback, so such a call cannot be lowered). Generic in
/// the compiled payload, which the fixpoint never looks at. The round runs
/// through the shared `rejection_fixpoint`; the callee lists and the reason
/// chain are the closure backend's own.
fn close_uncompiled<T>(compiled: &mut [Option<(T, Vec<u32>)>], reasons: &mut [Option<NotCoveredReason>]) {
    rejection_fixpoint(|| {
        // The candidates of this round are judged against one snapshot, so
        // a caller names the callee that was already not compiled when the
        // round began: its cause is set by then (directly when `compile_fn`
        // rejected it, by the round that nulled it otherwise).
        let ok: Vec<bool> = compiled.iter().map(Option::is_some).collect();
        let mut changed = false;
        for (i, c) in compiled.iter_mut().enumerate() {
            let callee = match c.as_ref() {
                Some((_, callees)) => callees.iter().copied().find(|&k| !ok[k as usize]),
                None => None,
            };
            let Some(k) = callee else { continue };
            *c = None;
            if reasons[i].is_none() {
                let cause = reasons[k as usize].clone().unwrap_or(NotCoveredReason::Body("not compiled".into()));
                reasons[i] = Some(NotCoveredReason::Callee { func: k, cause: Box::new(cause) });
            }
            changed = true;
        }
        changed
    });
}

impl Program {
    /// Compile the `FnDef`s of `typing`.
    pub fn new(typing: &Typing) -> Program {
        if let Err(e) = crate::verify::enforce(crate::verify::typing(typing)) {
            let why = NotCoveredReason::Body(format!("typing did not verify: {e}"));
            return Program {
                funcs: (0..typing.funcs.len()).map(|_| None).collect(),
                reasons: (0..typing.funcs.len()).map(|_| Some(why.clone())).collect(),
            };
        }
        Self::verified(typing)
    }

    fn verified(typing: &Typing) -> Program {
        let t = typing;
        let mut compiled: Vec<Option<(FnProg, Vec<u32>)>> = Vec::with_capacity(t.funcs.len());
        let mut reasons: Vec<Option<NotCoveredReason>> = Vec::with_capacity(t.funcs.len());
        for f in &t.funcs {
            match expr::compile_fn(t, f) {
                Ok(c) => {
                    compiled.push(Some(c));
                    reasons.push(None);
                }
                Err(why) => {
                    compiled.push(None);
                    reasons.push(Some(NotCoveredReason::Body(why)));
                }
            }
        }
        close_uncompiled(&mut compiled, &mut reasons);
        Program { funcs: compiled.into_iter().map(|c| c.map(|(f, _)| f)).collect(), reasons }
    }

    /// Why function `func` is not compiled (`None`: it is). Cold path.
    pub fn reason(&self, func: u32) -> Option<&NotCoveredReason> {
        self.reasons.get(func as usize)?.as_ref()
    }

    /// `name: cause` for each uncompiled function of `typing`, at most
    /// `limit` entries followed by a count of the rest, for a diagnostic
    /// note. Cold path.
    pub fn uncovered(&self, typing: &Typing, limit: usize) -> Vec<String> {
        let mut out = Vec::new();
        let mut total = 0usize;
        for (i, reason) in self.reasons.iter().enumerate() {
            let Some(reason) = reason else { continue };
            total += 1;
            if out.len() < limit {
                out.push(format!("{}: {}", typing.funcs[i].name, reason.render(typing)));
            }
        }
        if total > out.len() {
            out.push(format!("(+{} more)", total - out.len()));
        }
        out
    }

    /// Append the cause of a callee the compiler could only name
    /// (`CALL_OF_UNCOMPILED`): a lowered action, predicate or host region
    /// calling an uncompiled function must report why that function is not
    /// compiled, not just its name. Other rejections pass through.
    fn explain(&self, typing: &Typing, error: NotCovered) -> NotCovered {
        let Some(name) = error.strip_prefix(CALL_OF_UNCOMPILED) else { return error };
        let Some(func) = typing.funcs.iter().position(|f| &*f.name == name) else { return error };
        match self.reason(func as u32) {
            Some(reason) => format!("{error} ({})", reason.render(typing)),
            None => error,
        }
    }

    pub fn action(&self, typing: &Typing, f: &ActionFn) -> Result<ActionProg, NotCovered> {
        crate::verify::enforce(crate::verify::typing(typing))?;
        crate::verify::enforce(crate::verify::action(typing, f, crate::verify::Context::Action))?;
        self.verified_action(typing, f)
    }

    /// Compile Init, which has no current-state buffer.
    pub fn init(&self, typing: &Typing, f: &ActionFn) -> Result<ActionProg, NotCovered> {
        crate::verify::enforce(crate::verify::typing(typing))?;
        crate::verify::enforce(crate::verify::action(typing, f, crate::verify::Context::Init))?;
        self.verified_action(typing, f)
    }

    fn verified_action(&self, typing: &Typing, f: &ActionFn) -> Result<ActionProg, NotCovered> {
        let mut c = expr::Compiler::new(typing, &f.temps, &self.funcs);
        c.scoped_state = f.body.has_composition();
        let params = f.params.iter().map(|t| (c.slots[*t as usize], f.temps[*t as usize])).collect();
        let body = c.stmt(&f.body).map_err(|e| self.explain(typing, e))?;
        Ok(ActionProg { params, body, frame: c.frame_size(), consts: c.take_consts() })
    }

    pub fn predicate(&self, typing: &Typing, p: &PredFn) -> Result<PredProg, NotCovered> {
        crate::verify::enforce(crate::verify::typing(typing))?;
        crate::verify::enforce(crate::verify::predicate(typing, p, crate::verify::Context::State))?;
        self.verified_predicate(typing, p)
    }

    /// Compile an action property, with both complete states available.
    pub fn transition(&self, typing: &Typing, p: &PredFn) -> Result<PredProg, NotCovered> {
        crate::verify::enforce(crate::verify::typing(typing))?;
        crate::verify::enforce(crate::verify::predicate(typing, p, crate::verify::Context::Transition))?;
        self.verified_predicate(typing, p)
    }

    fn verified_predicate(&self, typing: &Typing, p: &PredFn) -> Result<PredProg, NotCovered> {
        let mut c = expr::Compiler::new(typing, &p.temps, &self.funcs);
        c.scoped_state = p.body.has_composition();
        let body = c.bool_(&p.body).map_err(|e| self.explain(typing, e))?;
        Ok(PredProg { body, frame: c.frame_size(), consts: c.take_consts() })
    }

    /// Compile `e`, an expression of a function with temps `temps`, of
    /// which `inputs` are set by the caller.
    pub fn expr(&self, typing: &Typing, temps: &[Ty], inputs: &[Temp], e: &Expr) -> Result<ExprProg, NotCovered> {
        crate::verify::enforce(crate::verify::typing(typing))?;
        crate::verify::enforce(crate::verify::expression(typing, temps, inputs, e))?;
        let mut c = expr::Compiler::new(typing, temps, &self.funcs);
        c.scoped_state = e.has_composition();
        let body = (|| -> expr::C<Code> {
            Ok(match e.ty {
                Ty::Bool => Code::B(c.bool_(e)?),
                Ty::Int => Code::I(c.int_(e)?),
                Ty::Enc(_) => match c.expr(e)? {
                    code @ Code::E(..) => code,
                    _ => return Err(format!("expected an encoded expression ({:?})", e.ty)),
                },
                Ty::Val => Code::V(c.val(e)?),
            })
        })()
        .map_err(|x| self.explain(typing, x))?;
        let inputs = inputs.iter().map(|t| (c.slots[*t as usize], temps[*t as usize])).collect();
        Ok(ExprProg { body, inputs, frame: c.frame_size(), consts: c.take_consts() })
    }
}

/// The compiled Init, actions and predicates of a model (None: not
/// covered).
pub struct Compiled {
    pub prog: Program,
    pub init: Option<ActionProg>,
    pub actions: Vec<Option<ActionProg>>,
    pub preds: Vec<Option<PredProg>>,
    /// Transition predicates (action properties, ...).
    pub aprops: Vec<Option<PredProg>>,
}

impl Compiled {
    /// Compile `init`, `actions` and the predicates; a note on what was
    /// not covered (and why) is added to `notes`.
    pub fn new(
        typing: &Typing,
        init: Option<&ActionFn>,
        actions: &[Option<ActionFn>],
        preds: &[PredFn],
        aprops: &[PredFn],
        notes: &mut Vec<String>,
    ) -> Compiled {
        match crate::verify::enforce(crate::verify::Program::new(typing, init, actions, preds, aprops)) {
            Ok(p) => Self::from_verified(&p, notes),
            Err(e) => {
                notes.push(format!("IR verification failed; interpreting model: {e}"));
                Self::empty(actions.len(), preds.len(), aprops.len())
            }
        }
    }

    pub(crate) fn empty(actions: usize, preds: usize, aprops: usize) -> Self {
        Self {
            prog: Program { funcs: Vec::new(), reasons: Vec::new() },
            init: None,
            actions: (0..actions).map(|_| None).collect(),
            preds: (0..preds).map(|_| None).collect(),
            aprops: (0..aprops).map(|_| None).collect(),
        }
    }

    pub fn from_verified(p: &crate::verify::Program<'_>, notes: &mut Vec<String>) -> Self {
        let (typing, init, actions, preds, aprops) = (p.typing(), p.init(), p.actions(), p.predicates(), p.transitions());
        let prog = Program::verified(typing);

        let lowered = actions.iter().filter(|a| a.is_some()).count();
        let mut why: Vec<String> = Vec::new();
        let init = init.and_then(|a| prog.verified_action(typing, a).map_err(|e| why.push(format!("{}: {e}", a.name))).ok());
        let actions: Vec<Option<ActionProg>> = actions
            .iter()
            .map(|a| {
                let a = a.as_ref()?;
                prog.verified_action(typing, a).map_err(|e| why.push(format!("{}: {e}", a.name))).ok()
            })
            .collect();
        let preds: Vec<Option<PredProg>> =
            preds.iter().map(|p| prog.verified_predicate(typing, p).map_err(|e| why.push(format!("{}: {e}", p.name))).ok()).collect();
        let aprops: Vec<Option<PredProg>> =
            aprops.iter().map(|p| prog.verified_predicate(typing, p).map_err(|e| why.push(format!("{}: {e}", p.name))).ok()).collect();
        let fns = prog.funcs.iter().filter(|f| f.is_some()).count();
        if !why.is_empty() || fns < prog.funcs.len() {
            // The functions the closure compiler could not lower, with the
            // cause `Program::verified` retained (a caller of an
            // uncompiled function is one of them, and names its callee's
            // cause).
            why.extend(prog.uncovered(typing, MAX_FUNCTION_REASONS));
            notes.push(format!(
                "IR closures: {}/{} lowered actions, {}/{} predicates, {}/{} transition predicates, {}/{} functions compiled{}",
                actions.iter().filter(|a| a.is_some()).count(),
                lowered,
                preds.iter().filter(|p| p.is_some()).count(),
                preds.len(),
                aprops.iter().filter(|p| p.is_some()).count(),
                aprops.len(),
                fns,
                prog.funcs.len(),
                if why.is_empty() { String::new() } else { format!(" (not: {})", why.join("; ")) }
            ));
        }
        Compiled { prog, init, actions, preds, aprops }
    }
}
