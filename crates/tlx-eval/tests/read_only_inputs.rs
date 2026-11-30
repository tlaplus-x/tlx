//! Read-only external inputs (`JsonDeserialize`, `NdJsonDeserialize`,
//! `CSVRecords`, `CSVRead`) are constant-level and read once per argument
//! tuple when the program contains no writer or external-command builtin; a
//! program that writes keeps them volatile and re-reads the mutated file. The
//! cache bounds and publishes its bytes with the evaluation caches' allowance
//! (`tlx_runtime::cache_mem`).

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

/// A `.cfg` that redirects a user operator to a writer
/// (`CONSTANTS Write <- JsonSerialize`).
#[test]
fn a_cfg_redirected_writer_is_detected() {
    let _lock = serialize();
    let f = fixture_with_cfg("Write(p, v) == TRUE\nStep(v) == Write(P, v)", "CONSTANTS Write <- JsonSerialize\n");
    assert!(!f.ip.inputs_immutable(), "a redirected writer is still a write");
    assert!(!f.ip.is_pure_def(f.read), "Read is volatile when a redirected operator writes");
}

/// The `cache_mem` allowance and gauge are process-wide; serialize the tests
/// of this file (each one reads or fills an external-input cache).
static CACHE_MEM: Mutex<()> = Mutex::new(());

fn serialize() -> MutexGuard<'static, ()> {
    CACHE_MEM.lock().unwrap_or_else(|e| e.into_inner())
}

/// Clears the allowance (no limit) and restores the default afterwards.
struct Unlimited;

impl Drop for Unlimited {
    fn drop(&mut self) {
        cache_mem::set_allowance(usize::MAX, 1);
    }
}

fn unlimited() -> Unlimited {
    cache_mem::set_allowance(usize::MAX, 1);
    Unlimited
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

/// The input cache registers its bytes with `tlx_runtime::cache_mem` and
/// releases them when a shrunken allowance is enforced on the next access —
/// including a would-be hit.
#[test]
fn a_shrunken_allowance_is_enforced_on_the_next_access() {
    let _lock = serialize();
    let _unlimited = unlimited();
    let f = csv_fixture("");
    let before = cache_mem::gauge().bytes();
    let big = f.big.to_str().unwrap();
    let rows = csv_read(&f.ip, &["x", "y"], ",", big).expect("read");
    assert!(matches!(&rows, Value::Tuple(rs) if rs.len() == 12_000), "the big file was read");
    let peak = cache_mem::gauge().bytes();
    assert!(peak >= before + (1 << 20), "the cache published its bytes: {peak} vs {before}");

    // Change the file and shrink the allowance below what the cache holds:
    // even the same three arguments must not be served from the cache.
    let changed: String = std::iter::repeat_n("9,8\n", 12_000).collect();
    std::fs::write(&f.big, changed).unwrap();
    cache_mem::set_allowance(cache_mem::MIN_SHARE, 1);
    let again = csv_read(&f.ip, &["x", "y"], ",", big).expect("read");
    assert_ne!(again, rows, "an over-allowance cache must not serve a hit");
    assert_eq!(cache_mem::gauge().bytes(), before, "clearing released the published bytes");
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

/// The interpreter memo and the read-only input cache are two evaluation
/// caches that share one allowance (`cache_mem::allowance`) with the compiled
/// tier's memo: each admission checks the combined published bytes, and an
/// access that finds the combined bytes over the allowance drops its cache.
#[test]
fn the_evaluation_caches_share_one_allowance() {
    let _lock = serialize();
    let _unlimited = unlimited();
    // 16 MiB for the evaluation caches of one worker.
    cache_mem::set_allowance(16 << 20, 1);
    let f = csv_ext_fixture("CSV, Integers", "Big(k) == [i \\in 1..4000 |-> i + k]");
    let big = f.ip.root_def("Big").expect("Big");
    // ~10 MiB of individually admissible (~128 KiB) memoized results.
    for k in 0..80 {
        apply(&f.ip, big, vec![Expr::new(ExprKind::Num(k.into()), Default::default())]).expect("Big");
    }
    let after_memo = cache_mem::gauge().bytes();
    assert!(after_memo >= 8 << 20, "the memo published its bytes: {after_memo}");
    // ~960 KiB reads in sub-1-MiB entries, ~11 MiB in total: they may not be
    // admitted on top of the memo just because each cache is locally valid.
    let rows: String = std::iter::repeat_n("1,2\n", 10_000).collect();
    for i in 0..12 {
        let path = f._dir.write(&format!("fill{i}.csv"), &rows);
        csv_read(&f.ip, &["x", "y"], ",", path.to_str().unwrap()).expect("read");
    }
    let combined = cache_mem::gauge().bytes();
    assert!(combined >= after_memo, "the input cache published its bytes: {combined}");
    assert!(
        combined <= cache_mem::allowance() + (1 << 20),
        "both caches together stay within the shared allowance: {combined} vs {}",
        cache_mem::allowance()
    );
    // Shrinking the allowance and accessing both caches reclaims them.
    cache_mem::set_allowance(4 << 20, 1);
    apply(&f.ip, big, vec![Expr::new(ExprKind::Num(500), Default::default())]).expect("Big");
    csv_read(&f.ip, &["x"], ",", f.file.to_str().unwrap()).expect("read");
    let after_shrink = cache_mem::gauge().bytes();
    assert!(
        after_shrink <= cache_mem::allowance() + (1 << 20),
        "the shrunken allowance is enforced: {after_shrink} vs {}",
        cache_mem::allowance()
    );
    assert!(after_shrink < combined, "reclamation released bytes: {after_shrink} vs {combined}");
}
