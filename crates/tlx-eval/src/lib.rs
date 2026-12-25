//! tlx-eval: the reference interpreter (design.md §5) — constant evaluation,
//! TLC-style Init/Next enumeration, and an interpreted `Model`.

mod apply;
mod bags;
mod builtins;
mod code;
mod depth;
pub mod enumerate;
pub mod env;
pub mod error;
pub mod eval;
mod except;
mod exists_subset;
pub mod interp;
mod java_order;
mod lazy;
mod let_walk;
mod memo;
pub mod model;
pub mod natives;
mod random;
mod seqfilter;
pub mod strings;
mod subsetfilter;

pub use error::{ConfigErrorKind, EvalError};
pub use interp::{HoldMark, Interp, RunStats, SavedRegisters, SimConfig, SpecInfo};
pub use let_walk::{check_let_scoped, check_let_scoped_slice, LetWalkLimits};
pub use model::{FpMode, InterpModel, StateVals};
pub use natives::json::to_json;
