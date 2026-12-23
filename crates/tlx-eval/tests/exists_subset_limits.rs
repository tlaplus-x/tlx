//! `-maxSetSize` interaction of existential-binder narrowing: skipping a
//! subset or a binder must not hide the quantifier-domain or image-set
//! construction errors TLC raises for the skipped evaluation.
//!
//! The limit is process-wide, so the tests in this binary are serialized.

use std::sync::{Mutex, MutexGuard, OnceLock};

use tlx_eval::{Interp, InterpModel};
use tlx_value::limits;

struct MaxSetSizeGuard(i64);

impl Drop for MaxSetSizeGuard {
    fn drop(&mut self) {
        limits::set_max_set_size(self.0);
    }
}

fn limit_lock() -> MutexGuard<'static, ()> {
    static LOCK: OnceLock<Mutex<()>> = OnceLock::new();
    LOCK.get_or_init(|| Mutex::new(())).lock().unwrap_or_else(|e| e.into_inner())
}

fn with_limit_unlocked(f: impl FnOnce()) {
    let _reset = MaxSetSizeGuard(limits::max_set_size());
    limits::set_max_set_size(10);
    f();
}

/// Run `f` under `-maxSetSize 10`, restoring the prior limit on return or panic.
fn with_limit(f: impl FnOnce()) {
    let _guard = limit_lock();
    with_limit_unlocked(f);
}

fn load(body: &str, cfg: &str) -> InterpModel {
    let dir = tlx_testkit::TempDir::new("exists-subset-limits");
    let path = dir.write("M.tla", &tlx_testkit::module("M", body));
    let prog = tlx_sema::Program::load(&path, &[]).unwrap_or_else(|e| panic!("{e:?}"));
    let cfg = tlx_front::cfg::parse_cfg(cfg).unwrap();
    let ip = Interp::new(prog, cfg).unwrap_or_else(|e| panic!("{e}"));
    InterpModel::new(ip).unwrap_or_else(|e| panic!("{e}"))
}

const CFG: &str = "INIT Init\nNEXT Next\n";

/// The first successor-generation error of the model's first action.
fn successor_error(body: &str, s0: Vec<tlx_value::Value>) -> String {
    let model = load(body, CFG);
    let action = &model.actions()[0];
    let mut out = Vec::new();
    let err = model
        .ip
        .successors(&s0, 0, action, &mut |s1| {
            out.push(s1.to_vec());
            Ok(true)
        })
        .err();
    err.unwrap_or_else(|| panic!("expected an error, emitted {out:?}")).to_string()
}

#[test]
fn elided_domain_keeps_the_materialization_limit_error() {
    with_limit(|| {
        // An 11-element set former is above the limit: enumerating the
        // quantifier domain raises, so the unused binder may not be dropped.
        let body = r#"
EXTENDS Integers, FiniteSets
VARIABLES x
Init == x = 0
Next == \E unused \in {i \in 1..11 : TRUE} : UNCHANGED x
"#;
        let err = successor_error(body, vec![tlx_value::Value::Int(0)]);
        assert!(err.contains("too many elements"), "{err}");
    });
}

#[test]
fn image_bound_keeps_the_set_construction_limit_error() {
    with_limit(|| {
        // Building `{0 : b \in E}` appends one element per binding, so a
        // subset with more than 10 elements raises while `|E| >= 12` would
        // otherwise skip it.
        let body = r#"
EXTENDS Integers, FiniteSets
VARIABLES x, base
Init == x = 0 /\ base = 1..18
Next ==
  \E E \in SUBSET base :
    /\ Cardinality({0 : b \in E}) >= 12
    /\ x' = E
    /\ base' = base
"#;
        let base = tlx_value::Value::Set((1..=18).map(tlx_value::Value::Int).collect());
        let err = successor_error(body, vec![tlx_value::Value::Int(0), base]);
        assert!(err.contains("too many elements"), "{err}");
    });
}

#[test]
fn with_limit_restores_max_set_size_on_unwind() {
    let _guard = limit_lock();
    let prev = limits::max_set_size();
    let res = std::panic::catch_unwind(|| {
        with_limit_unlocked(|| {
            assert_eq!(limits::max_set_size(), 10);
            panic!("abort inside with_limit");
        });
    });
    assert!(res.is_err());
    assert_eq!(limits::max_set_size(), prev);
}
