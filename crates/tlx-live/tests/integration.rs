//! Consolidated integration test binary for `tlx-live`.
//!
//! `Cargo.toml` sets `autotests = false` so all 5 integration test modules
//! compile `tests/common/mod.rs` once and link into a single binary.

mod common;

mod direct;
mod direct_memory;
mod hand;
mod random;
mod scale;
