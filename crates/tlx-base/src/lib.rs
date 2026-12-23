//! Shared infrastructure of tlx: building blocks with no TLA+ semantics,
//! used by several crates. A leaf crate:
//! it depends on no tlx crate.

pub mod abi;
pub mod bytes;
pub mod counter;
pub mod diag;
pub mod disjoint_sets;
pub mod format;
pub mod frame;
pub mod hash;
pub mod heap;
pub mod knobs;
pub mod math;
pub mod padded;
pub mod par;
pub mod partition;
pub mod rng;
pub mod sort;
pub mod stack;
pub mod sync {
    pub use parking_lot::{RwLock, RwLockReadGuard, RwLockWriteGuard};
}
pub mod time;

/// Safe private-directory resolution shared by the cache, spill and proof
/// writers (`CODE-06`, `CODE-07`).
///
/// `HOME` is accepted only when non-empty, so `HOME=""` never resolves a
/// cache to `./.cache/tlx` in the working directory. When no usable home
/// cache exists, the fallback is a per-user directory `$TMPDIR/<prefix>-<uid>`
/// created with mode `0700` and validated with `lstat` (regular directory,
/// current uid, no group/other bits, owner rwx) so a pre-created symlink or
/// shared directory is refused instead of followed.
pub mod paths {
    use std::ffi::OsString;
    use std::io;
    use std::path::{Path, PathBuf};

    fn nonempty_home(value: Option<OsString>) -> Option<PathBuf> {
        value.filter(|home| !home.is_empty()).map(PathBuf::from)
    }

    /// `$HOME` when it is set to a non-empty value.
    pub fn home() -> Option<PathBuf> {
        nonempty_home(std::env::var_os("HOME"))
    }

    /// `$HOME/.cache/<app>` when `HOME` is non-empty and that directory can be
    /// created; otherwise the validated private fallback
    /// `$TMPDIR/<fallback_prefix>-<uid>`.
    pub fn user_cache_dir(app: &str, fallback_prefix: &str) -> io::Result<PathBuf> {
        user_cache_dir_in(std::env::var_os("HOME"), &std::env::temp_dir(), app, fallback_prefix)
    }

    fn user_cache_dir_in(home: Option<OsString>, tmp_root: &Path, app: &str, fallback_prefix: &str) -> io::Result<PathBuf> {
        if let Some(home) = nonempty_home(home) {
            let dir = home.join(".cache").join(app);
            if std::fs::create_dir_all(&dir).is_ok() {
                return Ok(dir);
            }
        }
        private_tmp_dir_in(tmp_root, fallback_prefix)
    }

    /// Validate (creating if absent) the private per-user directory
    /// `<tmp_root>/<prefix>-<uid>` under `$TMPDIR`.
    pub fn private_tmp_dir(prefix: &str) -> io::Result<PathBuf> {
        private_tmp_dir_in(&std::env::temp_dir(), prefix)
    }

    /// `private_tmp_dir` with an explicit temporary root (for tests and
    /// callers that already resolved one).
    pub fn private_tmp_dir_in(tmp_root: &Path, prefix: &str) -> io::Result<PathBuf> {
        #[cfg(unix)]
        {
            unix::private_tmp_dir_in(tmp_root, prefix)
        }
        #[cfg(not(unix))]
        {
            let dir = tmp_root.join(prefix);
            std::fs::create_dir_all(&dir)?;
            Ok(dir)
        }
    }

    #[cfg(unix)]
    mod unix {
        use std::fs::DirBuilder;
        use std::io;
        use std::os::unix::fs::{DirBuilderExt, MetadataExt, PermissionsExt};
        use std::path::{Path, PathBuf};

        /// Determine the current effective UID in `tmp_root` without `unsafe`
        /// FFI by creating an exclusive `0600` probe file and inspecting its
        /// inode.
        fn current_uid_in(tmp_root: &Path, prefix: &str) -> io::Result<u32> {
            use std::fs::OpenOptions;
            use std::os::unix::fs::OpenOptionsExt;
            use std::sync::atomic::{AtomicU64, Ordering};

            static PROBE: AtomicU64 = AtomicU64::new(0);
            let pid = std::process::id();
            for _ in 0..1_000 {
                let n = PROBE.fetch_add(1, Ordering::Relaxed);
                let probe = tmp_root.join(format!(".tlx-{prefix}-uid.{pid}.{n}"));
                match OpenOptions::new().write(true).create_new(true).mode(0o600).open(&probe) {
                    Ok(file) => {
                        let uid = file.metadata().map(|m| m.uid());
                        drop(file);
                        let _ = std::fs::remove_file(&probe);
                        return uid;
                    }
                    Err(err) if err.kind() == io::ErrorKind::AlreadyExists => continue,
                    Err(err) => return Err(err),
                }
            }
            Err(io::Error::new(io::ErrorKind::AlreadyExists, "cannot reserve a temporary uid probe file"))
        }

        pub(super) fn private_tmp_dir_in(tmp_root: &Path, prefix: &str) -> io::Result<PathBuf> {
            let uid = current_uid_in(tmp_root, prefix)?;
            let dir = tmp_root.join(format!("{prefix}-{uid}"));
            match DirBuilder::new().mode(0o700).create(&dir) {
                Ok(()) => {}
                Err(err) if err.kind() == io::ErrorKind::AlreadyExists => {}
                Err(err) => return Err(err),
            }
            // `symlink_metadata` is `lstat`: reject symlinks instead of following them.
            let meta = std::fs::symlink_metadata(&dir)?;
            if !meta.file_type().is_dir() {
                return Err(io::Error::new(
                    io::ErrorKind::PermissionDenied,
                    format!("fallback path is not a directory: {}", dir.display()),
                ));
            }
            if meta.uid() != uid {
                return Err(io::Error::new(
                    io::ErrorKind::PermissionDenied,
                    format!("fallback directory is not owned by current user: {}", dir.display()),
                ));
            }
            let mode = meta.permissions().mode();
            if (mode & 0o077) != 0 || (mode & 0o700) != 0o700 {
                return Err(io::Error::new(
                    io::ErrorKind::PermissionDenied,
                    format!("fallback directory must have private 0700 permissions: {}", dir.display()),
                ));
            }
            Ok(dir)
        }
    }

    #[cfg(test)]
    mod tests {
        use super::*;
        use std::ffi::OsString;
        use std::io;
        use std::path::{Path, PathBuf};

        struct Scratch(PathBuf);
        impl Drop for Scratch {
            fn drop(&mut self) {
                let _ = std::fs::remove_dir_all(&self.0);
            }
        }
        fn scratch(name: &str) -> Scratch {
            let root =
                Path::new(env!("CARGO_MANIFEST_DIR")).join("../../target/tmp-paths-test").join(format!("{name}-{}", std::process::id()));
            let _ = std::fs::remove_dir_all(&root);
            std::fs::create_dir_all(&root).unwrap();
            Scratch(root)
        }

        #[test]
        fn empty_home_uses_private_fallback_not_working_directory() {
            assert!(nonempty_home(Some(OsString::new())).is_none());
            let root = scratch("empty-home");
            let dir = user_cache_dir_in(Some(OsString::new()), &root.0, "tlx", "tlx-cache").unwrap();
            assert!(dir.starts_with(&root.0), "expected fallback under tmp root, got {}", dir.display());
            assert_ne!(dir, PathBuf::from(".cache/tlx"));
            assert!(dir.is_dir());
            let unset = user_cache_dir_in(None, &root.0, "tlx", "tlx-cache").unwrap();
            assert_eq!(dir, unset);
        }

        #[test]
        fn nonempty_home_uses_home_cache_when_created() {
            let root = scratch("home-cache");
            let home = root.0.join("home");
            std::fs::create_dir_all(&home).unwrap();
            let dir = user_cache_dir_in(Some(home.clone().into()), &root.0, "tlx", "tlx-cache").unwrap();
            assert_eq!(dir, home.join(".cache").join("tlx"));
            // An unwritable/uncreatable home cache falls back instead of failing or using CWD.
            let blocked = root.0.join("blocked");
            std::fs::create_dir_all(&blocked).unwrap();
            std::fs::write(blocked.join(".cache"), "not a directory").unwrap();
            let fallback = user_cache_dir_in(Some(blocked.into()), &root.0, "tlx", "tlx-cache").unwrap();
            assert!(fallback.starts_with(&root.0));
            assert!(fallback.file_name().unwrap().to_str().unwrap().starts_with("tlx-cache-"));
        }

        #[cfg(unix)]
        #[test]
        fn private_fallback_is_0700_and_rejects_loose_modes_and_symlinks() {
            use std::os::unix::fs::{symlink, MetadataExt, PermissionsExt};

            let root = scratch("private-fallback");
            let dir = private_tmp_dir_in(&root.0, "tlx-cache").unwrap();
            let name = dir.file_name().unwrap().to_str().unwrap().to_string();
            assert!(name.starts_with("tlx-cache-"), "{name}");
            let meta = std::fs::symlink_metadata(&dir).unwrap();
            assert!(meta.file_type().is_dir());
            assert_eq!(meta.uid(), std::fs::symlink_metadata(&root.0).unwrap().uid());
            assert_eq!(meta.permissions().mode() & 0o777, 0o700);
            assert_eq!(name, format!("tlx-cache-{}", meta.uid()));
            assert_eq!(private_tmp_dir_in(&root.0, "tlx-cache").unwrap(), dir);

            std::fs::set_permissions(&dir, std::fs::Permissions::from_mode(0o755)).unwrap();
            let err = private_tmp_dir_in(&root.0, "tlx-cache").unwrap_err();
            assert_eq!(err.kind(), io::ErrorKind::PermissionDenied);

            std::fs::set_permissions(&dir, std::fs::Permissions::from_mode(0o701)).unwrap();
            let err = private_tmp_dir_in(&root.0, "tlx-cache").unwrap_err();
            assert_eq!(err.kind(), io::ErrorKind::PermissionDenied);

            std::fs::remove_dir(&dir).unwrap();
            let target = root.0.join("target");
            std::fs::create_dir(&target).unwrap();
            std::fs::set_permissions(&target, std::fs::Permissions::from_mode(0o700)).unwrap();
            symlink(&target, &dir).unwrap();
            let err = private_tmp_dir_in(&root.0, "tlx-cache").unwrap_err();
            assert_eq!(err.kind(), io::ErrorKind::PermissionDenied);
        }
    }
}
