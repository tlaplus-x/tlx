use std::fmt;

use tlx_runtime::ErrorKind;
use tlx_sema::hir::Span;
use tlx_value::{ValueError, ValueErrorKind};

/// Startup / configuration error categories that TLC reports with specific
/// message codes and exit statuses (`tlc2.output.EC`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ConfigErrorKind {
    /// A constant `PROPERTY` valued `FALSE` or a constant `INVARIANT`,
    /// `CONSTRAINT` or `ACTION_CONSTRAINT` not valued `TRUE`
    /// (`EC.TLC_CONFIG_ID_HAS_VALUE`, exit 151).
    IdHasValue,
    /// A constant `VIEW` (or `_POSSIBLE`) definition where TLC requires a
    /// non-constant operator (`EC.TLC_CONFIG_ID_MUST_NOT_BE_CONSTANT` = 2233,
    /// also used by TLC for a constant view, exit 151).
    ViewConstant,
    /// A conjunct of a `SPECIFICATION` or `PROPERTY` is trivially `FALSE`
    /// (`EC.TLC_CONFIG_SPEC_IS_TRIVIAL`, exit 151).
    SpecTrivial,
    /// A temporal `PROPERTY` is trivially true (e.g. quantified over `{}`)
    /// (`EC.TLC_LIVE_FORMULA_TAUTOLOGY`, exit 77).
    Tautology,
    /// A configuration with no next-state action also has invariants,
    /// action properties or temporal properties requiring one
    /// (`EC.TLC_CONFIG_MISSING_NEXT`, exit 151).
    MissingNext,
    /// A malformed configuration combination or an undefined configuration
    /// identifier (an `EC.TLC_CONFIG_*` configuration error, exit 151).
    ConfigGeneral,
    /// A startup resource bound hit while binding configuration data, such as
    /// a `.cfg` set exceeding `-maxSetSize` (reported as a setup error, not an
    /// undefined configuration name).
    ConfigLimit,
    /// A TLA+ expression evaluation error raised during startup model/liveness
    /// translation (`EXIT_EVAL_ERROR`, exit 75; `AssertFailed` keeps exit 14
    /// and `IntegerTooBig` exit 255).
    Eval,
}

/// An evaluation error. Boxed: results of evaluation are moved through
/// every level of the evaluator, and the error is rare (`EResult<Value>`
/// is a third of the size with the box).
#[derive(Clone, Debug)]
pub struct EvalError(Box<EvalErrorData>);

/// Internal evaluator abort classification (speculative probe aborts and
/// recursion-depth overflow). Never cached in `ThunkMemo`, `const_cache`, or
/// lazy-function memos; speculative aborts are also never consumed by
/// `AssertError` or surfaced as user-visible TLA+ errors.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum InternalAbort {
    None,
    FuelExhausted,
    SplitSideEffect,
    DepthOverflow,
}

#[derive(Clone, Debug)]
pub struct EvalErrorData {
    pub message: String,
    /// Innermost source location, when known.
    pub span: Option<Span>,
    /// The class of the error (how TLC reports it).
    pub kind: ErrorKind,
    /// Startup / configuration error category, when known.
    pub config: Option<ConfigErrorKind>,
    /// Whether the failure occurred while materializing a plain-domain
    /// function for state fingerprinting (TLC's `FcnLambdaValue.toFcnRcd()`
    /// wrapping the body error in `FingerprintException`).
    pub in_fingerprint: bool,
    abort: InternalAbort,
}

impl std::ops::Deref for EvalError {
    type Target = EvalErrorData;

    fn deref(&self) -> &EvalErrorData {
        &self.0
    }
}

impl std::ops::DerefMut for EvalError {
    fn deref_mut(&mut self) -> &mut EvalErrorData {
        &mut self.0
    }
}

impl EvalError {
    #[cold]
    fn make(message: String, span: Option<Span>, kind: ErrorKind) -> EvalError {
        EvalError(Box::new(EvalErrorData { message, span, kind, config: None, in_fingerprint: false, abort: InternalAbort::None }))
    }

    pub fn new(message: impl Into<String>) -> EvalError {
        EvalError::make(message.into(), None, ErrorKind::General)
    }

    pub fn at(message: impl Into<String>, span: Span) -> EvalError {
        EvalError::make(message.into(), Some(span), ErrorKind::General)
    }

    pub fn of_kind(kind: ErrorKind, message: impl Into<String>) -> EvalError {
        EvalError::make(message.into(), None, kind)
    }

    #[cold]
    pub fn config(config: ConfigErrorKind, message: impl Into<String>) -> EvalError {
        EvalError(Box::new(EvalErrorData {
            message: message.into(),
            span: None,
            kind: ErrorKind::General,
            config: Some(config),
            in_fingerprint: false,
            abort: InternalAbort::None,
        }))
    }

    /// Speculative evaluation ran out of its deterministic step budget.
    /// Construct only through the shared TLS fuel path (`charge_eval_fuel`)
    /// or `From<ValueError>` when TLS already marks exhaustion.
    #[cold]
    pub(crate) fn fuel_exhausted() -> EvalError {
        EvalError(Box::new(EvalErrorData {
            message: tlx_value::fuel::FUEL_EXHAUSTED_MSG.into(),
            span: None,
            kind: ErrorKind::General,
            config: None,
            in_fingerprint: false,
            abort: InternalAbort::FuelExhausted,
        }))
    }

    /// Speculative action-splitting probe refused an irreversible external
    /// side effect (file write or external command).
    #[cold]
    pub(crate) fn split_side_effect_aborted() -> EvalError {
        EvalError(Box::new(EvalErrorData {
            message: "speculative action split refused external side effect".into(),
            span: None,
            kind: ErrorKind::General,
            config: None,
            in_fingerprint: false,
            abort: InternalAbort::SplitSideEffect,
        }))
    }

    /// Structurally tagged recursion-depth / stack-guard overflow error
    /// (`CODE-04`, `CODE-13`).
    #[cold]
    pub(crate) fn depth_overflow(message: impl Into<String>, span: Option<Span>) -> EvalError {
        EvalError(Box::new(EvalErrorData {
            message: message.into(),
            span,
            kind: ErrorKind::General,
            config: None,
            in_fingerprint: false,
            abort: InternalAbort::DepthOverflow,
        }))
    }

    /// Whether this error is a speculative-probe step-budget abort.
    #[inline]
    pub fn is_fuel_exhausted(&self) -> bool {
        self.0.abort == InternalAbort::FuelExhausted
    }

    /// Whether this error is an internal speculative-probe abort (step fuel
    /// exhaustion or refused external I/O during action splitting).
    #[inline]
    pub(crate) fn is_speculative_abort(&self) -> bool {
        matches!(self.0.abort, InternalAbort::FuelExhausted | InternalAbort::SplitSideEffect)
    }

    /// Whether this error is structurally tagged as a recursion-depth overflow.
    #[inline]
    pub(crate) fn is_depth_error(&self) -> bool {
        self.0.abort == InternalAbort::DepthOverflow
    }

    /// Whether this error is an internal evaluator abort (recursion-depth guard
    /// or speculative probe abort) that must never be deferred as a lazy
    /// argument error or cached in `ThunkMemo` / `const_cache` / lazy memos.
    #[inline]
    pub(crate) fn is_non_cacheable_abort(&self) -> bool {
        self.is_speculative_abort() || crate::depth::is_depth_error(self)
    }

    /// Reconstruct an active thread-local speculative abort (fuel exhaustion or
    /// refused split I/O) when converting across a `ValueError` boundary.
    #[inline]
    pub(crate) fn active_speculative_abort() -> Option<EvalError> {
        if crate::interp::eval_fuel_exhausted() {
            return Some(EvalError::fuel_exhausted());
        }
        if crate::interp::split_probe_aborted() {
            return Some(EvalError::split_side_effect_aborted());
        }
        None
    }

    /// The message, consuming the error.
    pub fn into_message(self) -> String {
        self.0.message
    }

    /// Attach `span` if no location is known yet.
    #[cold]
    pub fn with_span(mut self, span: Span) -> EvalError {
        if self.span.is_none() {
            self.span = Some(span);
        }
        self
    }

    /// Attach startup error category `config` if none is set yet, preserving
    /// the error's message, span and `ErrorKind`.
    #[cold]
    pub fn with_config(mut self, config: ConfigErrorKind) -> EvalError {
        if self.config.is_none() {
            self.config = Some(config);
        }
        self
    }

    /// Record that this failure came from materializing a plain-domain
    /// function for state fingerprinting (TLC's `FingerprintException`).
    #[cold]
    pub fn in_fingerprint(mut self) -> EvalError {
        self.0.in_fingerprint = true;
        self
    }
}

impl From<ValueError> for EvalError {
    fn from(e: ValueError) -> EvalError {
        if let Some(abort) = EvalError::active_speculative_abort() {
            return abort;
        }
        let kind = match e.kind {
            ValueErrorKind::General => ErrorKind::General,
            ValueErrorKind::FunctionDomain => ErrorKind::FunctionDomain,
            ValueErrorKind::DivisionByZero => ErrorKind::DivisionByZero,
            ValueErrorKind::ArgumentError => ErrorKind::ArgumentError,
            ValueErrorKind::Overflow => ErrorKind::Overflow,
            ValueErrorKind::NullPowerNull => ErrorKind::NullPowerNull,
            ValueErrorKind::ApplyEmptySeq => ErrorKind::ApplyEmptySeq,
        };
        let depth_origin = e.origin::<crate::depth::DepthOrigin>().map(|o| o.0);
        let in_fingerprint = e.in_fingerprint;
        let message = e.into_message();
        let err = if let Some(span) = depth_origin { EvalError::depth_overflow(message, span) } else { EvalError::of_kind(kind, message) };
        if in_fingerprint {
            err.in_fingerprint()
        } else {
            err
        }
    }
}

/// For value operations that evaluate expressions (lazy values): the kind
/// survives where values have it.
impl From<EvalError> for ValueError {
    fn from(e: EvalError) -> ValueError {
        let kind = match e.kind {
            ErrorKind::FunctionDomain => ValueErrorKind::FunctionDomain,
            ErrorKind::DivisionByZero => ValueErrorKind::DivisionByZero,
            ErrorKind::ArgumentError => ValueErrorKind::ArgumentError,
            ErrorKind::Overflow => ValueErrorKind::Overflow,
            ErrorKind::NullPowerNull => ValueErrorKind::NullPowerNull,
            ErrorKind::ApplyEmptySeq => ValueErrorKind::ApplyEmptySeq,
            _ => ValueErrorKind::General,
        };
        let is_depth = e.is_depth_error();
        let span = e.span;
        let in_fingerprint = e.in_fingerprint;
        let message = e.into_message();
        let v = ValueError::of_kind(kind, message);
        let v = if is_depth { v.with_origin(std::sync::Arc::new(crate::depth::DepthOrigin(span))) } else { v };
        if in_fingerprint {
            v.in_fingerprint()
        } else {
            v
        }
    }
}

impl fmt::Display for EvalError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(&self.message)
    }
}

pub type EResult<T> = Result<T, EvalError>;
