//! Read-only external inputs (`JsonDeserialize`, `NdJsonDeserialize`,
//! `CSVRecords`, `CSVRead`) are constant-level and read once per argument
//! tuple when the program contains no writer or external-command builtin; a
//! program that writes keeps them volatile and re-reads the mutated file. Each
//! `Interp` registers its `InputCache` as a `tlx_runtime::cache_mem::Shrinker`
//! so Stage 1 memory pressure reclaims it synchronously even when idle.

use std::path::PathBuf;
use std::sync::{Arc, Mutex, MutexGuard};

use tlx_eval::env::Env;
use tlx_eval::error::EResult;
use tlx_eval::eval::Ctx;
use tlx_eval::Interp;
use tlx_runtime::cache_mem;
use tlx_sema::builtins::Builtin as B;
use tlx_sema::hir::{DefId, Expr, ExprKind, OpRef, RootSymbol};
use tlx_sema::Program;
use tlx_value::Value;

const NDJSON: &str = "{\"v\":7}\n{\"v\":8}\n";

/// What `ndJsonDeserialize` returns for `NDJSON`.
const TRACE: &str = "<<[v |-> 7], [v |-> 8]>>";

/// A spec that reads `d.ndjson` through a 0-ary constant (`Log`) and through
/// an operator of one argument (`Read`), plus the definitions `extra`.
struct Fixture {
    /// Owns the temporary directory holding the spec and the input file.
    _dir: tlx_testkit::TempDir,
    ip: Arc<Interp>,
    data: PathBuf,
    log: DefId,
    read: DefId,
}

fn fixture(extra: &str) -> Fixture {
    fixture_with_cfg(extra, "")
}

/// `fixture`, with the `.cfg` text `cfg` (for `Def <- Other` redirects).
fn fixture_with_cfg(extra: &str, cfg: &str) -> Fixture {
    let dir = tlx_testkit::TempDir::new("read_only_inputs");
    let data = dir.write("d.ndjson", NDJSON);
    let body = format!(
        r#"EXTENDS Json
P == "{path}"
Log == ndJsonDeserialize(P)
Read(x) == ndJsonDeserialize(x)
{extra}
"#,
        path = data.display()
    );
    let path = dir.write("M.tla", &tlx_testkit::module("M", &body));
    let mut prog = Program::load(&path, &[]).unwrap_or_else(|e| panic!("{e:?}"));
    let lookup = |prog: &mut Program, name: &str| match prog.lookup_root(name) {
        Some(RootSymbol::Def(d)) => d,
        _ => panic!("no definition {name}"),
    };
    let log = lookup(&mut prog, "Log");
    let read = lookup(&mut prog, "Read");
    let cfg = tlx_front::cfg::parse_cfg(cfg).unwrap_or_else(|e| panic!("{e:?}"));
    let ip = Interp::new(prog, cfg).unwrap_or_else(|e| panic!("{e}"));
    Fixture { _dir: dir, ip, data, log, read }
}

fn apply(ip: &Arc<Interp>, d: DefId, args: Vec<Expr>) -> EResult<tlx_value::Value> {
    ip.eval(&Expr::new(ExprKind::Apply { op: OpRef::Def(d), args }, Default::default()), &Env::default(), &Ctx::NONE)
}

fn read(ip: &Arc<Interp>, d: DefId, path: &str) -> EResult<tlx_value::Value> {
    apply(ip, d, vec![Expr::new(ExprKind::Str(path.into()), Default::default())])
}

#[test]
fn pure_reader_program_folds_and_reads_once() {
    let _lock = serialize();
    let f = fixture("");
    let ip = &f.ip;
    assert!(ip.inputs_immutable(), "the program only reads");
    // The 0-ary constant is evaluated once at startup, and the operator's
    // result depends only on its argument.
    assert!(ip.is_const_def(f.log), "Log is evaluated once at startup");
    assert!(ip.is_pure_def(f.log), "Log is constant-level");
    assert!(!ip.def_effectful(f.log), "Log has no effect of its own");
    assert!(ip.is_pure_def(f.read), "Read is constant-level: it only reads");
    assert!(!ip.def_effectful(f.read));

    let path = f.data.to_str().unwrap();
    assert_eq!(apply(ip, f.log, vec![]).unwrap().to_string(), TRACE);
    assert_eq!(read(ip, f.read, path).unwrap().to_string(), TRACE);

    // The input is read once: later evaluations of the same path keep the
    // value even after the bytes change or the file is gone.
    std::fs::write(&f.data, "{\"v\":99}\n").unwrap();
    assert_eq!(read(ip, f.read, path).expect("memoized read").to_string(), TRACE);
    std::fs::remove_file(&f.data).unwrap();
    assert_eq!(read(ip, f.read, path).expect("memoized read").to_string(), TRACE);
    assert_eq!(apply(ip, f.log, vec![]).expect("cached constant").to_string(), TRACE);
}

#[test]
fn writer_makes_readers_volatile_and_reread() {
    let _lock = serialize();
    let f = fixture("Write == JsonSerialize(P, <<1>>)");
    let ip = &f.ip;
    assert!(!ip.inputs_immutable(), "the program writes P");
    // TLC evaluates a 0-ary constant-level definition once at startup even
    // when it reads a file; tlx keeps that (docs/compat.md).
    assert!(ip.is_const_def(f.log), "Log is still evaluated once at startup");
    assert!(!ip.is_pure_def(f.log), "Log is not constant-level in a writing program");
    assert!(ip.def_effectful(f.log), "Log re-reads when the program writes");
    assert!(!ip.is_pure_def(f.read), "Read is volatile: the file may change");
    assert!(ip.def_effectful(f.read));

    let path = f.data.to_str().unwrap();
    assert_eq!(read(ip, f.read, path).unwrap().to_string(), TRACE);
    // A non-constant read is not cached: the same path reads the file again
    // and sees the bytes the program wrote.
    std::fs::write(&f.data, "{\"v\":99}\n").unwrap();
    assert_eq!(read(ip, f.read, path).unwrap().to_string(), "<<[v |-> 99]>>");
    std::fs::remove_file(&f.data).unwrap();
    assert!(read(ip, f.read, path).is_err(), "a volatile read must touch the file again");
}

/// A writer that only appears in a module-level `ASSUME`: `prog.assumes` is
/// not a definition, but it can still write (`tests/specs/SJ2.tla`).
#[test]
fn a_writer_only_in_an_assume_is_detected() {
    let _lock = serialize();
    let f = fixture("ASSUME JsonSerialize(P, <<1>>)");
    assert!(!f.ip.inputs_immutable(), "an ASSUME that writes is still a write");
    assert!(!f.ip.is_pure_def(f.read), "Read is volatile when an ASSUME writes");
}

#[test]
fn assumption_writer_is_detected_and_anonymous_axiom_is_ignored() {
    let _lock = serialize();
    let f_assump = fixture("ASSUMPTION JsonSerialize(P, <<1>>)");
    assert!(!f_assump.ip.inputs_immutable(), "an ASSUMPTION that writes is still a write");
    assert!(!f_assump.ip.is_pure_def(f_assump.read), "Read is volatile when an ASSUMPTION writes");

    let f_axiom = fixture("AXIOM JsonSerialize(P, <<1>>)");
    assert!(f_axiom.ip.inputs_immutable(), "an anonymous AXIOM never executes and must not taint inputs_immutable");
    assert!(f_axiom.ip.is_pure_def(f_axiom.read), "Read stays pure when only an anonymous AXIOM mentions a writer");

    let f_named_axiom = fixture("AXIOM W == JsonSerialize(P, <<1>>)");
    assert!(!f_named_axiom.ip.inputs_immutable(), "a named AXIOM binds a callable def in prog.defs");
}

/// A `.cfg` that redirects a user operator to a writer
/// (`CONSTANTS Write <- JsonSerialize`).
#[test]
fn a_cfg_redirected_writer_is_detected() {
    let _lock = serialize();
    let f = fixture_with_cfg("Write(p, v) == TRUE\nStep(v) == Write(P, v)", "CONSTANTS Write <- JsonSerialize\n");
    assert!(!f.ip.inputs_immutable(), "a redirected writer is still a write");
    assert!(!f.ip.is_pure_def(f.read), "Read is volatile when a redirected operator writes");
}

/// Process-wide `cache_mem` shrinker/epoch state is shared across tests in this
/// file; serialize tests that touch it.
static CACHE_MEM: Mutex<()> = Mutex::new(());

fn serialize() -> MutexGuard<'static, ()> {
    CACHE_MEM.lock().unwrap_or_else(|e| e.into_inner())
}

/// Resets `cache_mem` pressure shift on drop (`CODE-12`).
struct ResetPressure;

impl Drop for ResetPressure {
    fn drop(&mut self) {
        cache_mem::reset_pressure();
    }
}

fn reset_pressure() -> ResetPressure {
    cache_mem::reset_pressure();
    ResetPressure
}

/// A spec that only reads files (`EXTENDS CSV`), plus `extra` definitions,
/// next to the small file `d.csv` and the two-column file `big.csv`.
struct CsvFixture {
    _dir: tlx_testkit::TempDir,
    ip: Arc<Interp>,
    file: PathBuf,
    big: PathBuf,
}

fn csv_fixture(extra: &str) -> CsvFixture {
    csv_ext_fixture("CSV", extra)
}

/// `csv_fixture` with the extra modules `extends` (e.g. `Integers`).
fn csv_ext_fixture(extends: &str, extra: &str) -> CsvFixture {
    let dir = tlx_testkit::TempDir::new("read_only_inputs");
    let file = dir.write("d.csv", "a,b\nc,d\n");
    let rows: String = std::iter::repeat_n("1,2\n", 12_000).collect();
    let big = dir.write("big.csv", &rows);
    let body = format!("EXTENDS {extends}\nP == \"{}\"\n{extra}\n", file.display());
    let path = dir.write("M.tla", &tlx_testkit::module("M", &body));
    let prog = Program::load(&path, &[]).unwrap_or_else(|e| panic!("{e:?}"));
    let ip = Interp::new(prog, Default::default()).unwrap_or_else(|e| panic!("{e}"));
    CsvFixture { _dir: dir, ip, file, big }
}

/// `CSVRead(columns, delimiter, file)` on evaluated arguments.
fn csv_read(ip: &Arc<Interp>, columns: &[&str], delim: &str, path: &str) -> EResult<Value> {
    let cols = Value::tuple(columns.iter().map(|c| Value::str(c)).collect());
    ip.builtin_on_values(B::CsvRead, vec![cols, Value::str(delim), Value::str(path)], &Ctx::NONE)
}

/// `CSVRead`'s three arguments are all part of the cache key: the cached
/// result is returned without touching the changed file, and a different
/// column set or delimiter reads the file again.
#[test]
fn csv_read_is_cached_by_all_three_arguments() {
    let _lock = serialize();
    let f = csv_fixture("");
    let ip = &f.ip;
    assert!(ip.inputs_immutable(), "the program only reads");
    let path = f.file.to_str().unwrap();
    let first = csv_read(ip, &["x", "y"], ",", path).expect("read");
    assert_eq!(first.to_string(), "<<[x |-> \"a\", y |-> \"b\"], [x |-> \"c\", y |-> \"d\"]>>");

    // The same three arguments are served from the cache after the file
    // changed.
    std::fs::write(&f.file, "e;f\ng;h\n").unwrap();
    assert_eq!(csv_read(ip, &["x", "y"], ",", path).expect("cached read"), first);

    // The delimiter is part of the key: this reads the file again.
    let other = csv_read(ip, &["x", "y"], ";", path).expect("read");
    assert_eq!(other.to_string(), "<<[x |-> \"e\", y |-> \"f\"], [x |-> \"g\", y |-> \"h\"]>>");
    // So are the columns: this is another entry, not `other`.
    let one = csv_read(ip, &["x"], ";", path).expect("read");
    assert_eq!(one.to_string(), "<<[x |-> \"e\"], [x |-> \"g\"]>>");
}

/// A program that writes keeps the readers volatile: `CSVRead` re-reads the
/// mutated file instead of caching the first result, even for the same three
/// arguments (a hit would be observable).
#[test]
fn csv_read_is_not_cached_when_the_program_writes() {
    let _lock = serialize();
    let f = csv_fixture("Write == CSVWrite(\"%s\", <<1>>, P)");
    let ip = &f.ip;
    assert!(!ip.inputs_immutable(), "the program writes a file");
    let path = f.file.to_str().unwrap();
    assert_eq!(
        csv_read(ip, &["x", "y"], ",", path).expect("read").to_string(),
        "<<[x |-> \"a\", y |-> \"b\"], [x |-> \"c\", y |-> \"d\"]>>"
    );
    std::fs::write(&f.file, "e,f\ng,h\n").unwrap();
    assert_eq!(
        csv_read(ip, &["x", "y"], ",", path).expect("read").to_string(),
        "<<[x |-> \"e\", y |-> \"f\"], [x |-> \"g\", y |-> \"h\"]>>"
    );
}

/// `CSVRead` takes a function over `1..n` as its columns sequence
/// (`force_seq`); a computed columns argument is cached by its values too.
#[test]
fn csv_read_caches_function_valued_columns() {
    let _lock = serialize();
    let f = csv_fixture("");
    let ip = &f.ip;
    let path = f.file.to_str().unwrap();
    let cols = Value::tuple(vec![Value::str("x"), Value::str("y")]).into_fcn_rcd();
    let read = || ip.builtin_on_values(B::CsvRead, vec![cols.clone(), Value::str(","), Value::str(path)], &Ctx::NONE);
    let first = read().expect("read");
    assert_eq!(first.to_string(), "<<[x |-> \"a\", y |-> \"b\"], [x |-> \"c\", y |-> \"d\"]>>");
    std::fs::write(&f.file, "e,f\ng,h\n").unwrap();
    assert_eq!(read().expect("cached read"), first, "the function-valued columns are keyed by value");
}

/// Calling `cache_mem::shrink()` synchronously clears an idle `Interp`'s
/// `InputCache` (dropping its `HashMap` capacity to `0` without needing
/// another `CSVRead` call first), and dropping `Interp` unregisters its
/// `ShrinkerGuard`.
#[test]
fn pressure_shrink_clears_idle_input_cache_and_drop_unregisters_shrinker() {
    let _lock = serialize();
    let _reset = reset_pressure();
    // Drain any prior TLS populated flag from earlier tests in this binary.
    let _ = cache_mem::shrink();
    cache_mem::reset_pressure();

    let f = csv_fixture("");
    assert!(cache_mem::has_populated(), "registered Interp shrinker marks cache_mem populated");
    let big = f.big.to_str().unwrap();
    let rows = csv_read(&f.ip, &["x", "y"], ",", big).expect("read");
    assert!(matches!(&rows, Value::Tuple(rs) if rs.len() == 12_000), "the big file was read");
    assert!(f.ip.input_cache_capacity() > 0, "cache holds allocated buckets before shrink");

    // Stage 1 pressure clears the idle cache synchronously before any new read.
    assert!(cache_mem::shrink(), "populated InputCache must report shrunk");
    assert_eq!(f.ip.input_cache_capacity(), 0, "shrink must drop InputCache HashMap capacity to 0 while idle");
    assert!(!cache_mem::shrink(), "second shrink on now-empty InputCache must return false");

    // Mutate the file and read again: must observe the new file contents.
    let changed: String = std::iter::repeat_n("9,8\n", 12_000).collect();
    std::fs::write(&f.big, changed).unwrap();
    let again = csv_read(&f.ip, &["x", "y"], ",", big).expect("read");
    assert_ne!(again, rows, "post-shrink read must not serve evicted entry");
    assert!(f.ip.input_cache_capacity() > 0);

    // Dropping Interp unregisters its ShrinkerGuard immediately.
    drop(f);
    assert!(!cache_mem::has_populated(), "dropping Interp must unregister its ShrinkerGuard");
}

/// `CSVRead` forces a computed columns argument exactly once: a failure is
/// propagated with the call, not retried by the reader (a second attempt
/// could repeat an effect or turn the error into a success).
#[test]
fn csv_read_propagates_a_columns_error_without_retrying() {
    use std::sync::atomic::{AtomicUsize, Ordering};

    use tlx_value::LazyFcn;

    #[derive(Debug)]
    struct FailingCols(Arc<AtomicUsize>);

    impl LazyFcn for FailingCols {
        fn domain(&self) -> tlx_value::Result<Value> {
            Ok(Value::Set(vec![Value::Int(1)].into()))
        }

        fn apply(&self, _: &Value) -> tlx_value::Result<Value> {
            if self.0.fetch_add(1, Ordering::SeqCst) == 0 {
                Err(tlx_value::ValueError::new("the columns computation fails on its first application"))
            } else {
                Ok(Value::str("x"))
            }
        }
    }

    let _lock = serialize();
    let f = csv_fixture("");
    let calls = Arc::new(AtomicUsize::new(0));
    let cols = Value::LazyFcn(Arc::new(FailingCols(calls.clone())));
    let path = f.file.to_str().unwrap();
    let err =
        f.ip.builtin_on_values(B::CsvRead, vec![cols, Value::str(","), Value::str(path)], &Ctx::NONE)
            .expect_err("the first columns error is propagated");
    assert_eq!(err.message, "the columns computation fails on its first application");
    assert_eq!(calls.load(Ordering::SeqCst), 1, "the columns are forced once, not retried by the reader");
}

/// Stage 1 `cache_mem::shrink()` clears both the shared `InputCache` (via its
/// `Shrinker`) and the thread-local constant-context memo (via `epoch()`).
#[test]
fn pressure_shrink_reclaims_both_memo_and_input_cache() {
    let _lock = serialize();
    let _reset = reset_pressure();
    let f = csv_ext_fixture("CSV, Integers", "Big(k) == [i \\in 1..50 |-> i + k]");
    let big = f.ip.root_def("Big").expect("Big");
    let v1 = apply(&f.ip, big, vec![Expr::new(ExprKind::Num(1), Default::default())]).expect("Big");
    let path = f.file.to_str().unwrap();
    let r1 = csv_read(&f.ip, &["x", "y"], ",", path).expect("read");
    assert!(f.ip.input_cache_capacity() > 0);

    let e0 = cache_mem::epoch();
    assert!(cache_mem::shrink());
    assert_eq!(cache_mem::epoch(), e0 + 1);
    assert_eq!(f.ip.input_cache_capacity(), 0, "InputCache cleared synchronously");

    // Mutate file and verify InputCache re-reads while memo recomputes cleanly.
    std::fs::write(&f.file, "m,n\np,q\n").unwrap();
    let r2 = csv_read(&f.ip, &["x", "y"], ",", path).expect("read");
    assert_ne!(r2, r1);
    let v2 = apply(&f.ip, big, vec![Expr::new(ExprKind::Num(1), Default::default())]).expect("Big");
    assert_eq!(v2, v1);
}
