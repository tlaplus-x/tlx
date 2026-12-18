use std::fmt;

use tlx_runtime::ErrorKind;
use tlx_sema::hir::Span;
use tlx_value::{ValueError, ValueErrorKind};

/// Startup / configuration error categories that TLC reports with specific
/// message codes and exit statuses (`tlc2.output.EC`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ConfigErrorKind {
    /// A `PROPERTY` is a constant-level definition valued `FALSE`
    /// (`EC.TLC_CONFIG_ID_HAS_VALUE`, exit 151).
    PropertyFalse,
    /// A conjunct of a `SPECIFICATION` or `PROPERTY` is trivially `FALSE`
    /// (`EC.TLC_CONFIG_SPEC_IS_TRIVIAL`, exit 151).
    SpecTrivial,
    /// A temporal `PROPERTY` is trivially true (e.g. quantified over `{}`)
    /// (`EC.TLC_LIVE_FORMULA_TAUTOLOGY`, exit 77).
    Tautology,
    /// A TLA+ expression evaluation error raised during startup model/liveness
    /// translation (`EXIT_EVAL_ERROR`, exit 75).
    Eval,
}

/// An evaluation error. Boxed: results of evaluation are moved through
/// every level of the evaluator, and the error is rare (`EResult<Value>`
/// is a third of the size with the box).
#[derive(Clone, Debug)]
pub struct EvalError(Box<EvalErrorData>);

#[derive(Clone, Debug)]
pub struct EvalErrorData {
    pub message: String,
    /// Innermost source location, when known.
    pub span: Option<Span>,
    /// The class of the error (how TLC reports it).
    pub kind: ErrorKind,
    /// Startup / configuration error category, when known.
    pub config: Option<ConfigErrorKind>,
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
        EvalError(Box::new(EvalErrorData { message, span, kind, config: None }))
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
        EvalError(Box::new(EvalErrorData { message: message.into(), span: None, kind: ErrorKind::General, config: Some(config) }))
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
}

impl From<ValueError> for EvalError {
    fn from(e: ValueError) -> EvalError {
        let kind = match e.kind {
            ValueErrorKind::General => ErrorKind::General,
            ValueErrorKind::FunctionDomain => ErrorKind::FunctionDomain,
            ValueErrorKind::DivisionByZero => ErrorKind::DivisionByZero,
            ValueErrorKind::ArgumentError => ErrorKind::ArgumentError,
            ValueErrorKind::Overflow => ErrorKind::Overflow,
            ValueErrorKind::NullPowerNull => ErrorKind::NullPowerNull,
            ValueErrorKind::ApplyEmptySeq => ErrorKind::ApplyEmptySeq,
        };
        EvalError::of_kind(kind, e.into_message())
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
        ValueError::of_kind(kind, e.into_message())
    }
}

impl fmt::Display for EvalError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(&self.message)
    }
}

pub type EResult<T> = Result<T, EvalError>;
