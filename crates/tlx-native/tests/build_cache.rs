//! Native-code build caching: failed builds clean up, concurrent builds
//! compile once, and the cache stays within its size limit (`TLX_CACHE_MB`).

use std::fs::File;
use std::path::{Path, PathBuf};
use std::time::{Duration, SystemTime};

use tlx_native::build::{build, cached, prune_cache, start, BuildOptions};

/// A cache slot `name` holding `kib` KiB, last used `age` ago.
fn slot(cache: &Path, name: &str, kib: usize, age: Duration) {
    let dir = cache.join(name);
    std::fs::create_dir_all(&dir).unwrap();
    std::fs::write(dir.join("model.c"), vec![b'x'; kib << 10]).unwrap();
    File::open(&dir).unwrap().set_modified(SystemTime::now() - age).unwrap();
}

#[test]
fn prune_removes_the_least_recently_used_slots() {
    let dir = tlx_testkit::TempDir::new("native-prune");
    let cache = dir.path().join("cache");
    let hour = Duration::from_secs(3600);
    slot(&cache, "000000000000000a", 100, 5 * hour);
    slot(&cache, "000000000000000b", 100, 4 * hour);
    slot(&cache, "000000000000000c", 100, 3 * hour);
    slot(&cache, "000000000000000d", 100, 2 * hour);
    slot(&cache, "000000000000000e", 100, Duration::from_secs(10));
    // (Not a slot: never removed, not counted.)
    std::fs::create_dir_all(cache.join("other")).unwrap();
    std::fs::write(cache.join("other/big"), vec![0u8; 1 << 20]).unwrap();
    let keep = cache.join("000000000000000a");
    // 500 KiB in slots, limit 250 KiB: a (being built) and e (recent) stay;
    // b, c and d go (oldest first) until the rest fits.
    assert_eq!(prune_cache(&cache, &keep, 250 << 10), 3);
    let mut left: Vec<_> = std::fs::read_dir(&cache).unwrap().map(|e| e.unwrap().file_name().into_string().unwrap()).collect();
    left.sort();
    assert_eq!(left, ["000000000000000a", "000000000000000e", "other"]);
    // Within the limit: nothing to do.
    assert_eq!(prune_cache(&cache, &keep, 1 << 30), 0);
}

// ---------------------------------------------------------------------------
// Concurrent builds: one compiler run at a time (the others wait for it),
// and a build nobody waits for still lands in the cache.

const SRC: &str = "int tlx_concurrent_build_test(int x) { return x + 1; }\n";

/// A scratch directory, and build options whose compiler is a script that
/// logs each run into `runs` and pauses (so that builds overlap) before
/// running the real compiler.
fn setup(name: &str) -> (tlx_testkit::TempDir, BuildOptions) {
    use std::os::unix::fs::PermissionsExt;
    let dir = tlx_testkit::TempDir::new(&format!("native-{name}"));
    let real = BuildOptions::default().cc;
    let script = dir.join("cc.sh");
    std::fs::write(&script, format!("#!/bin/sh\necho run >> '{}'\nsleep 1\nexec {real} \"$@\"\n", dir.join("runs").display())).unwrap();
    std::fs::set_permissions(&script, std::fs::Permissions::from_mode(0o755)).unwrap();
    let opts = BuildOptions { cc: script.display().to_string(), cache_dir: dir.join("cache"), ..Default::default() };
    (dir, opts)
}

/// How many times the compiler ran.
fn runs(dir: &Path) -> usize {
    std::fs::read_to_string(dir.join("runs")).map_or(0, |s| s.lines().count())
}

#[test]
fn concurrent_builds_compile_once() {
    let (dir, opts) = setup("concurrent");
    let libs: Vec<Result<PathBuf, String>> = std::thread::scope(|s| {
        let hs: Vec<_> = (0..4).map(|_| s.spawn(|| build(SRC, &opts))).collect();
        hs.into_iter().map(|h| h.join().unwrap()).collect()
    });
    let first = libs[0].clone().expect("build");
    assert!(libs.iter().all(|l| l.as_ref() == Ok(&first)), "{libs:?}");
    assert_eq!(runs(dir.path()), 1, "the compiler ran more than once");
}

#[test]
fn unawaited_build_completes_into_the_cache() {
    let (dir, opts) = setup("unawaited");
    drop(start(SRC, &opts).expect("start"));
    assert!(cached(SRC, &opts).is_none(), "the build finished too early for the test");
    // Another build of the library waits for the first one.
    let lib = build(SRC, &opts).expect("build");
    assert_eq!(cached(SRC, &opts), Some(lib));
    assert_eq!(runs(dir.path()), 1, "the compiler ran more than once");
}

// ---------------------------------------------------------------------------
// A failed C build must remove its temporary source, output and log files,
// and still report the compiler error.

/// A translation unit the C compiler always rejects.
const BROKEN: &str = "#error forced failure\n";

#[test]
fn failed_build_removes_temporaries() {
    let dir = tlx_testkit::TempDir::new("native-failed");
    let cache = dir.join("cache");
    let opts = BuildOptions { cache_dir: cache.clone(), ..Default::default() };
    let err = build(BROKEN, &opts).expect_err("the build must fail");
    assert!(err.contains("C compilation failed") && err.contains("forced failure"), "unexpected error: {err}");
    // Only the ABI header and the build lock of the cache slot may remain:
    // the temporary source, the (possibly partial) output and the log of
    // this build must be gone.
    let mut names = Vec::new();
    for slot in std::fs::read_dir(&cache).expect("cache dir") {
        for f in std::fs::read_dir(slot.expect("slot").path()).expect("slot dir") {
            names.push(f.expect("entry").file_name().to_string_lossy().into_owned());
        }
    }
    names.sort();
    assert_eq!(names, ["build.lock", "tlx_abi.h"], "temporary files left in the cache: {names:?}");
}

/// A compiler that fails after writing a partial library, or exits zero
/// without producing one, must never publish a cache hit.
#[test]
fn incomplete_compiler_output_is_rejected() {
    use std::os::unix::fs::PermissionsExt;

    for (name, command) in [("partial", "printf partial > \"$TLX_TMP\"; echo forced failure >&2; exit 7"), ("missing", "exit 0")] {
        let dir = tlx_testkit::TempDir::new(&format!("native-incomplete-{name}"));
        let script = dir.join("cc.sh");
        std::fs::write(&script, format!("#!/bin/sh\ntrap 'printf \"%s\\n\" \"$?\" > \"$0.exit\"' 0\nprintf '%s\\n' \"$0\" \"$@\" > \"$0.argv\"\npwd > \"$0.cwd\"\nprintf '%s\\n' \"$TLX_TMP\" \"$TLX_LIB\" \"$TLX_SRC\" \"$TLX_LOG\" \"$TLX_KEEP\" > \"$0.env\"\n{command}\n")).unwrap();
        std::fs::set_permissions(&script, std::fs::Permissions::from_mode(0o755)).unwrap();
        let opts = BuildOptions { cc: script.display().to_string(), opt: "-O0".into(), debug: false, cache_dir: dir.join("cache") };
        let error = build("int model(void) { return 0; }", &opts).expect_err("incomplete output must fail");
        assert!(error.contains("C compilation failed"), "{error}");
        if name == "partial" {
            assert!(error.contains("forced failure"), "{error}");
        }
        assert_eq!(std::fs::read_to_string(script.with_extension("sh.exit")).unwrap().trim(), if name == "partial" { "7" } else { "0" });
        let env = std::fs::read_to_string(script.with_extension("sh.env")).unwrap();
        let paths: Vec<_> = env.lines().collect();
        assert_eq!(paths.len(), 5);
        let slot = std::path::Path::new(paths[0]).parent().unwrap();
        let argv = std::fs::read_to_string(script.with_extension("sh.argv")).unwrap();
        let expected = [
            opts.cc.as_str(),
            "-O0",
            "-std=c11",
            "-fPIC",
            "-shared",
            "-fno-strict-aliasing",
            "-Wno-unused",
            "-I",
            slot.to_str().unwrap(),
            "-o",
            paths[0],
            paths[2],
        ];
        assert_eq!(argv.lines().collect::<Vec<_>>(), expected);
        assert_eq!(
            std::fs::read_to_string(script.with_extension("sh.cwd")).unwrap().trim(),
            std::env::current_dir().unwrap().to_str().unwrap()
        );
        assert_eq!(std::path::Path::new(paths[1]).parent(), Some(slot));
        assert_eq!(std::path::Path::new(paths[3]).parent(), Some(slot));
        assert_eq!(std::path::Path::new(paths[4]), slot.join("model.c"));
        for path in paths {
            assert!(!std::path::Path::new(path).exists(), "incomplete build left {path}");
        }
        assert!(tlx_native::build::cached("int model(void) { return 0; }", &opts).is_none());
    }
}
