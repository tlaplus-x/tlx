//! Persist the mandatory Lean output before an optimized search starts.
//! This module never invokes Lean or another verification process.

use std::fs::OpenOptions;
use std::io::{self, Write};
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};

use tlx_eval::model::{InterpModel, ProofCertKind, ReductionPipeline};

use crate::out::{self, code};

/// Persist every stage's mandatory Lean certificate in `pipeline` under
/// `proofdir` (or the default content-addressed cache).
///
/// For `0` or `1` stage, emits the exact `Optimization.lean` layout and
/// `Lean output: ...` line. For `>= 2` orthogonal stages, persists stage 0 as
/// `Optimization.lean` and each subsequent stage `idx` deterministically as
/// `<idx>_<rule>.lean`, reporting every emitted path.
pub(crate) fn emit_pipeline(
    model: &InterpModel,
    proofdir: Option<&Path>,
    pipeline: &ReductionPipeline,
) -> Result<Vec<PathBuf>, std::process::ExitCode> {
    if pipeline.is_empty() {
        let contents = tlx_sema::optimize::projection_lean(
            &model.ip.prog,
            &model.ip.cfg,
            None,
            &[],
            model.view_expr(),
            None,
            model.ordered_projection(),
            model.mathematical_counter_arithmetic(),
        );
        let path = write_named(proofdir, "Optimization.lean", &contents).map_err(|e| {
            out::error(code::GENERAL, &format!("Cannot write mandatory optimization Lean output: {e}"));
            std::process::ExitCode::from(2)
        })?;
        let coverage = coverage_description(None, model.has_projected_symmetry());
        out::info(code::GENERAL, &format!("Lean output: {} (not verified; {coverage}).", path.display()));
        return Ok(vec![path]);
    }

    let single = pipeline.len() == 1;
    let mut rendered = Vec::with_capacity(pipeline.len());
    for (idx, stage) in pipeline.stages.iter().enumerate() {
        let filename = stage_filename(idx, stage.rule);
        let ordered = (single || stage.certificate.kind == ProofCertKind::OrderedAllocation).then(|| model.ordered_projection()).flatten();
        let math_counter = stage.uses_mathematical_counter_arithmetic() || (single && model.mathematical_counter_arithmetic());
        let contents = tlx_sema::optimize::projection_lean(
            &model.ip.prog,
            &model.ip.cfg,
            Some(stage.rule),
            &stage.details,
            model.view_expr(),
            Some((stage.certificate.kind, stage.certificate.lean.as_str())),
            ordered,
            math_counter,
        );
        rendered.push((filename, contents));
    }
    let paths = write_bundle(proofdir, &rendered).map_err(|e| {
        out::error(code::GENERAL, &format!("Cannot write mandatory optimization Lean output: {e}"));
        std::process::ExitCode::from(2)
    })?;
    for (stage, path) in pipeline.stages.iter().zip(paths.iter()) {
        let coverage = coverage_description(Some(stage.certificate.kind), model.has_projected_symmetry());
        out::info(code::GENERAL, &format!("Lean output: {} (not verified; {coverage}).", path.display()));
    }
    Ok(paths)
}

fn stage_filename(idx: usize, rule: &str) -> String {
    if idx == 0 {
        return "Optimization.lean".into();
    }
    let sanitized: String = rule.chars().map(|c| if c.is_ascii_alphanumeric() || c == '-' || c == '_' { c } else { '_' }).collect();
    format!("{idx}_{sanitized}.lean")
}

/// Human-readable coverage line for `Lean output: ...`, driven exhaustively by
/// [`ProofCertKind`] without scraping rendered Lean text.
pub(crate) fn coverage_description(kind: Option<ProofCertKind>, has_projected_symmetry: bool) -> &'static str {
    match kind {
        None => "no reduction applied; rule algebra only",
        Some(ProofCertKind::Erasure) if has_projected_symmetry => {
            "parametric unobserved-state rule-IR certificate composed with declared cfg SYMMETRY; declared SYMMETRY, lowering and runtime remain trusted"
        }
        Some(ProofCertKind::Erasure) => "parametric unobserved-state rule-IR certificate; lowering and runtime remain trusted",
        Some(ProofCertKind::ErasedTemporal) => {
            "parametric temporal unobserved-state rule-IR certificate; lowering and runtime remain trusted"
        }
        Some(ProofCertKind::PhaseField) => "parametric phase-field rule-IR certificate; lowering and runtime remain trusted",
        Some(ProofCertKind::SequenceLength) => "parametric sequence-length rule-IR certificate; lowering and runtime remain trusted",
        Some(ProofCertKind::History) => "parametric history rule-IR certificate; lowering and runtime remain trusted",
        Some(ProofCertKind::RelativeAge) => "parametric relative-age rule-IR certificate; lowering and runtime remain trusted",
        Some(ProofCertKind::OrderedAllocation) => "parametric ordered-allocation rule-IR certificate; lowering and runtime remain trusted",
        Some(ProofCertKind::ThresholdCounter) => "parametric threshold-counter rule-IR certificate; lowering and runtime remain trusted",
        Some(ProofCertKind::Confluence) => "parametric well-founded tau-confluence rule-IR certificate; lowering and runtime remain trusted",
        Some(ProofCertKind::ConfluenceSymmetry) => {
            "parametric tau-confluence/symmetry composition rule-IR certificate; lowering, totality, group closure and runtime remain trusted"
        }
        Some(ProofCertKind::EquivSymmetry) => {
            "parametric equivariant-symmetry rule-IR certificate; lowering, totality, group closure and runtime remain trusted"
        }
        Some(ProofCertKind::SubgroupSymmetry) => {
            "parametric constant-stabilizing subgroup-symmetry rule-IR certificate; lowering, totality, group closure and runtime remain trusted"
        }
        Some(ProofCertKind::ChooseSymmetry) => {
            "parametric choice-symmetry rule-IR certificate; lowering, totality, group closure and runtime remain trusted"
        }
        Some(ProofCertKind::KeyedChooseSymmetry) => {
            "parametric keyed-FD choice-symmetry rule-IR certificate; lowering, totality, group closure and runtime remain trusted"
        }
        Some(ProofCertKind::FreshAllocSymmetry) if has_projected_symmetry => {
            "parametric fresh-slot allocator orbit-symmetry and reconstructible-VIEW rule-IR certificate; lowering, totality, group closure and runtime remain trusted"
        }
        Some(ProofCertKind::FreshAllocSymmetry) => {
            "parametric fresh-slot allocator orbit-symmetry rule-IR certificate; lowering, totality, group closure and runtime remain trusted"
        }
        Some(ProofCertKind::TemporalSymmetry) => {
            "parametric temporal equivariant-symmetry rule-IR certificate; lowering, totality, group closure and runtime remain trusted"
        }
        Some(ProofCertKind::TemporalSubgroupSymmetry) => {
            "parametric constant-stabilizing temporal subgroup-symmetry rule-IR certificate; lowering, totality, group closure and runtime remain trusted"
        }
        Some(ProofCertKind::PartialTemporalSymmetry) => {
            "parametric error-equivariant temporal symmetry rule-IR certificate; lowering, error-equivariance gating, group closure and runtime remain trusted"
        }
        Some(ProofCertKind::PartialTemporalSubgroupSymmetry) => {
            "parametric error-equivariant constant-stabilizing temporal subgroup-symmetry rule-IR certificate; lowering, error-equivariance gating, group closure and runtime remain trusted"
        }
        Some(ProofCertKind::ErasedEquivSymmetry) => {
            "parametric erasure/equivariant-symmetry composition certificate; lowering, totality, group closure and runtime remain trusted"
        }
        Some(ProofCertKind::FieldSymmetry) => {
            "parametric phase-field/equivariant-symmetry composition certificate; lowering, totality, group closure and runtime remain trusted"
        }
        Some(ProofCertKind::ThresholdSymmetry) => {
            "parametric threshold-counter/equivariant-symmetry composition certificate; lowering, totality, group closure and runtime remain trusted"
        }
        Some(ProofCertKind::DerivedState) => "parametric inductively-derived-state rule-IR certificate; lowering and runtime remain trusted",
        Some(ProofCertKind::SequentialProjection) => {
            "parametric sequentially-composed state-projection rule-IR certificate; lowering and runtime remain trusted"
        }
        Some(ProofCertKind::SequentialSymmetry) => {
            "parametric sequentially-composed state-projection/equivariant-symmetry composition certificate; lowering, totality, group closure and runtime remain trusted"
        }
        Some(ProofCertKind::SweepLine) => {
            "parametric zero-regress sweep-line progress-measure rule-IR certificate; lowering and runtime remain trusted"
        }
        Some(ProofCertKind::StubbornPor) => {
            "parametric guard-based stubborn-set and BFS sleep-set POR rule-IR certificate; lowering and runtime remain trusted"
        }
        Some(ProofCertKind::MessageCount) => {
            "parametric message-count projection rule-IR certificate; lowering and runtime remain trusted"
        }
        Some(ProofCertKind::MessageCountTemporal) => {
            "parametric temporal message-count projection rule-IR certificate; lowering and runtime remain trusted"
        }
        Some(ProofCertKind::MessageCountSymmetry) => {
            "parametric message-count/equivariant-symmetry composition certificate; lowering, totality, group closure and runtime remain trusted"
        }
        Some(ProofCertKind::MessageCountTemporalSymmetry) => {
            "parametric temporal message-count/equivariant-symmetry composition certificate; lowering, totality, group closure and runtime remain trusted"
        }
    }
}

/// Persist one or more Lean stage files together in one content-addressed slot
/// directory (`Optimization.lean` plus any `1_<rule>.lean` siblings) under
/// `proofdir` (when explicitly given) or under the default content-addressed
/// cache (`$TLX_CACHE/proofs`, else `~/.cache/tlx/proofs`, falling back to a
/// private per-user directory `$TMPDIR/tlx-proofs-<uid>` with mode `0700` on
/// Unix, or `$TMPDIR/tlx-proofs` elsewhere, if the default cache location is
/// unwritable).
fn write_bundle(proofdir: Option<&Path>, files: &[(String, String)]) -> io::Result<Vec<PathBuf>> {
    if let Some(dir) = proofdir {
        return write_in_bundle(dir, files);
    }
    let env = tlx_base::knobs::Env::process();
    if let Some(cache) = env.path("TLX_CACHE") {
        return write_in_bundle(&cache.join("proofs"), files);
    }
    let primary = tlx_base::paths::home().map(|home| home.join(".cache").join("tlx").join("proofs"));
    if let Some(dir) = primary {
        match write_in_bundle(&dir, files) {
            Ok(paths) => return Ok(paths),
            Err(first) => {
                let fallback = tlx_base::paths::private_tmp_dir("tlx-proofs")?;
                if let Ok(paths) = write_in_bundle(&fallback, files) {
                    return Ok(paths);
                }
                return Err(first);
            }
        }
    }
    let fallback = tlx_base::paths::private_tmp_dir("tlx-proofs")?;
    write_in_bundle(&fallback, files)
}

fn write_named(proofdir: Option<&Path>, filename: &str, contents: &str) -> io::Result<PathBuf> {
    let mut paths = write_bundle(proofdir, &[(filename.to_owned(), contents.to_owned())])?;
    Ok(paths.remove(0))
}

/// Content-addressed write under `base/<key>/<filename>` for all files in a
/// pipeline bundle. Identical bundles reuse the existing slot; distinct bundles
/// never overwrite an existing file (even on hash collision or concurrent runs).
fn write_in_bundle(base: &Path, files: &[(String, String)]) -> io::Result<Vec<PathBuf>> {
    std::fs::create_dir_all(base)?;
    let key = bundle_content_key(files);
    'slots: for suffix in 0u32..10_000 {
        let slot = if suffix == 0 { base.join(&key) } else { base.join(format!("{key}-{suffix}")) };
        std::fs::create_dir_all(&slot)?;
        for (filename, contents) in files {
            let path = slot.join(filename);
            if let Ok(existing) = std::fs::read(&path) {
                if existing != contents.as_bytes() {
                    continue 'slots;
                }
            }
        }
        let mut paths = Vec::with_capacity(files.len());
        for (filename, contents) in files {
            let path = slot.join(filename);
            if let Ok(existing) = std::fs::read(&path) {
                if existing == contents.as_bytes() {
                    paths.push(path);
                    continue;
                }
                continue 'slots;
            }
            let tmp = write_exclusive_tmp(&slot, filename, contents.as_bytes())?;
            if !link_or_create_new(&tmp, &path, contents.as_bytes(), |src, dst| std::fs::hard_link(src, dst))? {
                continue 'slots;
            }
            paths.push(path);
        }
        return Ok(paths);
    }
    Err(io::Error::new(io::ErrorKind::AlreadyExists, "cannot reserve a fresh Lean output directory"))
}

fn bundle_content_key(files: &[(String, String)]) -> String {
    if files.len() == 1 {
        return content_key(files[0].1.as_bytes());
    }
    let mut combined = Vec::new();
    for (name, contents) in files {
        combined.extend_from_slice(&(name.len() as u64).to_le_bytes());
        combined.extend_from_slice(name.as_bytes());
        combined.extend_from_slice(&(contents.len() as u64).to_le_bytes());
        combined.extend_from_slice(contents.as_bytes());
    }
    content_key(&combined)
}

fn acquire_slot_lock(path: &Path) -> io::Result<std::fs::File> {
    let lock_path = path.with_extension("lean.lock");
    let mut opts = OpenOptions::new();
    opts.create(true).write(true);
    #[cfg(unix)]
    {
        use std::os::unix::fs::OpenOptionsExt;
        opts.mode(0o600);
    }
    let file = opts.open(&lock_path)?;
    // OS-managed advisory lock: automatically released by the kernel on drop or crash,
    // so an interrupted writer can never leave a permanently wedged slot.
    file.lock()?;
    Ok(file)
}

/// Publish `tmp` to `path` without overwriting any existing file.
/// Returns `Ok(true)` if `path` now holds `contents` (newly published or
/// deduplicated against identical bytes), `Ok(false)` if another writer owns
/// `path` with distinct bytes (caller should advance to the next slot), or
/// `Err(e)` on I/O failure. Always removes `tmp`.
fn link_or_create_new(
    tmp: &Path,
    path: &Path,
    contents: &[u8],
    hard_link: impl FnOnce(&Path, &Path) -> io::Result<()>,
) -> io::Result<bool> {
    match hard_link(tmp, path) {
        Ok(()) => {
            let _ = std::fs::remove_file(tmp);
            Ok(true)
        }
        Err(e) if e.kind() == io::ErrorKind::AlreadyExists => {
            let _ = std::fs::remove_file(tmp);
            Ok(std::fs::read(path).is_ok_and(|existing| existing == contents))
        }
        Err(e) if matches!(e.kind(), io::ErrorKind::Unsupported | io::ErrorKind::PermissionDenied) => {
            // Filesystems without hard links report Unsupported or EPERM (PermissionDenied on
            // Linux FAT/vfat/etc.). Serialize per-slot publication with an exclusive lock file
            // and atomically rename the already-complete `tmp` file so readers never observe
            // partial/truncated contents and concurrent identical runs deduplicate cleanly.
            let _lock = match acquire_slot_lock(path) {
                Ok(guard) => guard,
                Err(err) => {
                    let _ = std::fs::remove_file(tmp);
                    return Err(err);
                }
            };
            match std::fs::read(path) {
                Ok(existing) => {
                    let _ = std::fs::remove_file(tmp);
                    Ok(existing == contents)
                }
                Err(err) if err.kind() == io::ErrorKind::NotFound => {
                    if let Err(ren_err) = std::fs::rename(tmp, path) {
                        let _ = std::fs::remove_file(tmp);
                        return Err(ren_err);
                    }
                    Ok(true)
                }
                Err(err) => {
                    let _ = std::fs::remove_file(tmp);
                    Err(err)
                }
            }
        }
        Err(e) => {
            let _ = std::fs::remove_file(tmp);
            Err(e)
        }
    }
}

fn write_exclusive_tmp(slot: &Path, filename: &str, contents: &[u8]) -> io::Result<PathBuf> {
    for _ in 0..1_000 {
        let tmp = unique_tmp(slot, filename);
        let mut opts = OpenOptions::new();
        opts.write(true).create_new(true);
        #[cfg(unix)]
        {
            use std::os::unix::fs::OpenOptionsExt;
            opts.mode(0o600);
        }
        match opts.open(&tmp) {
            Ok(mut file) => {
                if let Err(err) = file.write_all(contents) {
                    let _ = std::fs::remove_file(&tmp);
                    return Err(err);
                }
                return Ok(tmp);
            }
            Err(err) if err.kind() == io::ErrorKind::AlreadyExists => continue,
            Err(err) => return Err(err),
        }
    }
    Err(io::Error::new(io::ErrorKind::AlreadyExists, "cannot reserve a fresh temporary Lean output file"))
}

fn unique_tmp(slot: &Path, filename: &str) -> PathBuf {
    static NEXT: AtomicU64 = AtomicU64::new(0);
    let n = NEXT.fetch_add(1, Ordering::Relaxed);
    slot.join(format!("{filename}.tmp.{}.{n}", std::process::id()))
}

/// 128-bit content hash (32 lowercase hex chars) from two independent 64-bit
/// hashes plus length, avoiding any external crypto dependency.
fn content_key(bytes: &[u8]) -> String {
    let h1 = tlx_base::hash::hash_bytes(bytes);
    let mut h2: u64 = 0xcbf2_9ce4_8422_2325 ^ (bytes.len() as u64);
    for &b in bytes.iter().rev() {
        h2 ^= u64::from(b);
        h2 = h2.wrapping_mul(0x0100_0000_01b3);
    }
    format!("{h1:016x}{h2:016x}")
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn coverage_description_covers_every_proof_cert_kind_exhaustively() {
        assert_eq!(coverage_description(None, false), "no reduction applied; rule algebra only");
        assert_eq!(coverage_description(None, true), "no reduction applied; rule algebra only");

        let mut seen = std::collections::HashSet::new();
        for kind in ProofCertKind::ALL {
            let plain = coverage_description(Some(kind), false);
            let projected = coverage_description(Some(kind), true);
            assert!(plain.starts_with("parametric "), "{kind:?}: {plain}");
            assert!(projected.starts_with("parametric "), "{kind:?}: {projected}");
            if matches!(kind, ProofCertKind::Erasure | ProofCertKind::FreshAllocSymmetry) {
                assert_ne!(plain, projected, "{kind:?} must distinguish projected-symmetry composition");
            } else {
                assert_eq!(plain, projected, "{kind:?} description should not depend on has_projected_symmetry");
            }
            seen.insert(kind);
        }
        assert_eq!(seen.len(), ProofCertKind::ALL.len());
        assert!(coverage_description(Some(ProofCertKind::Erasure), true).contains("declared cfg SYMMETRY"));
        assert!(coverage_description(Some(ProofCertKind::FreshAllocSymmetry), true).contains("reconstructible-VIEW"));
        assert!(coverage_description(Some(ProofCertKind::ChooseSymmetry), false).contains("choice-symmetry"));
        assert!(coverage_description(Some(ProofCertKind::KeyedChooseSymmetry), false).contains("keyed-FD choice-symmetry"));
        assert!(coverage_description(Some(ProofCertKind::TemporalSymmetry), false).contains("temporal equivariant-symmetry"));
        assert!(coverage_description(Some(ProofCertKind::TemporalSubgroupSymmetry), false).contains("temporal subgroup-symmetry"));
    }

    #[cfg(unix)]
    #[test]
    fn private_fallback_dir_enforces_owner_only_0700_and_rejects_symlinks() {
        use std::os::unix::fs::{symlink, MetadataExt, PermissionsExt};

        let root = tlx_testkit::TempDir::new("proofs-fallback");
        let dir = tlx_base::paths::private_tmp_dir_in(root.path(), "tlx-proofs").expect("create private fallback dir");
        let name = dir.file_name().unwrap().to_str().unwrap();
        assert!(name.starts_with("tlx-proofs-"), "expected per-user dir name, got {name}");
        let meta = std::fs::symlink_metadata(&dir).unwrap();
        assert!(meta.file_type().is_dir());
        assert_eq!(meta.permissions().mode() & 0o777, 0o700);
        assert_eq!(name, format!("tlx-proofs-{}", meta.uid()));

        // Reusing an existing valid 0700 owner directory succeeds.
        assert_eq!(tlx_base::paths::private_tmp_dir_in(root.path(), "tlx-proofs").unwrap(), dir);

        // Loose group/other permissions must be refused.
        std::fs::set_permissions(&dir, std::fs::Permissions::from_mode(0o755)).unwrap();
        let err = tlx_base::paths::private_tmp_dir_in(root.path(), "tlx-proofs").unwrap_err();
        assert_eq!(err.kind(), io::ErrorKind::PermissionDenied);

        // A symlink at the fallback path must be refused.
        std::fs::remove_dir(&dir).unwrap();
        let target = root.join("target");
        std::fs::create_dir(&target).unwrap();
        std::fs::set_permissions(&target, std::fs::Permissions::from_mode(0o700)).unwrap();
        symlink(&target, &dir).unwrap();
        let err = tlx_base::paths::private_tmp_dir_in(root.path(), "tlx-proofs").unwrap_err();
        assert_eq!(err.kind(), io::ErrorKind::PermissionDenied);
    }

    #[test]
    fn exclusive_tmp_retries_without_truncating_preexisting_file() {
        let root = tlx_testkit::TempDir::new("proofs-exclusive-tmp");
        let contents = "-- lean proof payload\n";
        let key = content_key(contents.as_bytes());
        let slot = root.join(&key);
        std::fs::create_dir_all(&slot).unwrap();

        // Pre-create a block of candidate temp filenames so the first create_new
        // attempt(s) collide regardless of other tests sharing NEXT in this process.
        let pid = std::process::id();
        let mut decoys = Vec::new();
        for n in 0u64..16 {
            let decoy = slot.join(format!("Optimization.lean.tmp.{pid}.{n}"));
            std::fs::write(&decoy, "do-not-truncate").unwrap();
            decoys.push(decoy);
        }

        let path = write_named(Some(root.path()), "Optimization.lean", contents).expect("write_named retries past existing tmp");
        assert_eq!(std::fs::read_to_string(&path).unwrap(), contents);
        for decoy in decoys {
            assert_eq!(std::fs::read_to_string(&decoy).unwrap(), "do-not-truncate", "pre-existing temp file must not be truncated");
        }
    }

    #[test]
    fn emit_pipeline_persists_single_and_multi_stage_certificates_deterministically() {
        use tlx_eval::model::{AppliedReductionStage, SymmetryCertificate};

        let spec = "---- MODULE PipeEmit ----\nVARIABLE x\nInit == x = 0\nNext == x' = x\nInv == x = 0\n====\n";
        let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\n";
        let spec_dir = tlx_testkit::TempDir::with_spec("proofs-pipeline-spec", spec, cfg);
        let prog = tlx_sema::Program::load(&spec_dir.join("PipeEmit.tla"), &[]).unwrap();
        let ip = tlx_eval::Interp::new(prog, tlx_front::cfg::parse_cfg(cfg).unwrap()).unwrap();
        let model = InterpModel::new(ip).unwrap();
        let out_dir = tlx_testkit::TempDir::new("proofs-pipeline-emit");

        // 0-stage emits Optimization.lean with rule = "none".
        let empty = ReductionPipeline::default();
        let zero_paths = emit_pipeline(&model, Some(out_dir.path()), &empty).expect("0-stage emit");
        assert_eq!(zero_paths.len(), 1);
        assert_eq!(zero_paths[0].file_name().unwrap(), "Optimization.lean");
        let zero_text = std::fs::read_to_string(&zero_paths[0]).unwrap();
        assert!(zero_text.contains(r#"def rule : String := "none""#), "{zero_text}");

        // 1-stage emits Optimization.lean preserving the exact legacy layout.
        let mut single = ReductionPipeline::default();
        single.push(AppliedReductionStage::new(
            "phase-field-projection",
            vec!["buf".into()],
            None,
            SymmetryCertificate::new(ProofCertKind::PhaseField, "\n-- phase cert payload\n".into()),
        ));
        let single_dir = tlx_testkit::TempDir::new("proofs-pipeline-single");
        let one_paths = emit_pipeline(&model, Some(single_dir.path()), &single).expect("1-stage emit");
        assert_eq!(one_paths.len(), 1);
        assert_eq!(one_paths[0].file_name().unwrap(), "Optimization.lean");
        let one_text = std::fs::read_to_string(&one_paths[0]).unwrap();
        assert!(one_text.contains(r#"def rule : String := "phase-field-projection""#), "{one_text}");
        assert!(one_text.contains("-- phase cert payload"), "{one_text}");

        // 2-stage persists stage 0 as Optimization.lean and stage 1 as 1_<rule>.lean.
        let mut multi = single;
        multi.push(AppliedReductionStage::new(
            "tau-confluence-prioritization",
            vec!["Prep".into()],
            None,
            SymmetryCertificate::new(ProofCertKind::Confluence, "\n-- confluence cert payload\n".into()),
        ));
        let multi_dir = tlx_testkit::TempDir::new("proofs-pipeline-multi");
        let two_paths = emit_pipeline(&model, Some(multi_dir.path()), &multi).expect("2-stage emit");
        assert_eq!(two_paths.len(), 2);
        assert_eq!(two_paths[0].file_name().unwrap(), "Optimization.lean");
        assert_eq!(two_paths[1].file_name().unwrap(), "1_tau-confluence-prioritization.lean");
        assert_ne!(two_paths[0], two_paths[1]);
        let stage0 = std::fs::read_to_string(&two_paths[0]).unwrap();
        let stage1 = std::fs::read_to_string(&two_paths[1]).unwrap();
        assert!(stage0.contains(r#"def rule : String := "phase-field-projection""#), "{stage0}");
        assert!(stage0.contains("-- phase cert payload"), "{stage0}");
        assert!(stage1.contains(r#"def rule : String := "tau-confluence-prioritization""#), "{stage1}");
        assert!(stage1.contains("-- confluence cert payload"), "{stage1}");

        // Re-emitting the exact same pipeline deduplicates to identical paths.
        let repeat_paths = emit_pipeline(&model, Some(multi_dir.path()), &multi).expect("idempotent re-emit");
        assert_eq!(repeat_paths, two_paths);
    }

    #[test]
    fn link_or_create_new_falls_back_on_permission_denied_and_unsupported() {
        for kind in [io::ErrorKind::PermissionDenied, io::ErrorKind::Unsupported] {
            let root = tlx_testkit::TempDir::new("proofs-link-fallback");
            let contents = b"-- lean certificate payload\n";

            // 1. Fresh destination succeeds via create_new fallback and removes tmp.
            let tmp = write_exclusive_tmp(root.path(), "Optimization.lean", contents).unwrap();
            let dst = root.join("Optimization.lean");
            let published = link_or_create_new(&tmp, &dst, contents, |_, _| Err(io::Error::new(kind, "no hard links")))
                .expect("fallback create_new should succeed");
            assert!(published, "expected Ok(true) for fresh publish ({kind:?})");
            assert!(!tmp.exists(), "tmp file must be removed after fallback ({kind:?})");
            assert_eq!(std::fs::read(&dst).unwrap(), contents);
            #[cfg(unix)]
            {
                use std::os::unix::fs::PermissionsExt;
                assert_eq!(std::fs::symlink_metadata(&dst).unwrap().permissions().mode() & 0o777, 0o600);
            }

            // 2. Identical existing destination deduplicates without error and removes tmp.
            let tmp2 = write_exclusive_tmp(root.path(), "Optimization.lean", contents).unwrap();
            let deduped = link_or_create_new(&tmp2, &dst, contents, |_, _| Err(io::Error::new(kind, "no hard links")))
                .expect("matching-bytes dedup should succeed");
            assert!(deduped, "expected Ok(true) for matching-bytes dedup ({kind:?})");
            assert!(!tmp2.exists(), "tmp file must be removed after dedup ({kind:?})");
            assert_eq!(std::fs::read(&dst).unwrap(), contents);

            // 3. Distinct existing destination is never overwritten; returns Ok(false).
            let other = b"-- distinct certificate payload\n";
            let tmp3 = write_exclusive_tmp(root.path(), "Optimization.lean", other).unwrap();
            let collided = link_or_create_new(&tmp3, &dst, other, |_, _| Err(io::Error::new(kind, "no hard links")))
                .expect("distinct-bytes collision should return Ok(false)");
            assert!(!collided, "expected Ok(false) on distinct existing bytes ({kind:?})");
            assert!(!tmp3.exists(), "tmp file must be removed after collision ({kind:?})");
            assert_eq!(std::fs::read(&dst).unwrap(), contents, "existing distinct file must never be overwritten ({kind:?})");

            // 4. Error from fallback create_new is propagated cleanly (missing parent -> NotFound).
            let tmp4 = write_exclusive_tmp(root.path(), "Optimization.lean", contents).unwrap();
            let missing_dst = root.join("missing-dir").join("Optimization.lean");
            let err = link_or_create_new(&tmp4, &missing_dst, contents, |_, _| Err(io::Error::new(kind, "no hard links")))
                .expect_err("create_new failure must propagate");
            assert_eq!(err.kind(), io::ErrorKind::NotFound);
            assert!(!tmp4.exists(), "tmp file must be removed on fallback error ({kind:?})");
        }

        // 5. When create_new itself fails with PermissionDenied, propagate PermissionDenied cleanly.
        #[cfg(unix)]
        {
            use std::os::unix::fs::MetadataExt;
            use std::os::unix::fs::PermissionsExt;
            let root = tlx_testkit::TempDir::new("proofs-link-fallback-ro");
            if std::fs::symlink_metadata(root.path()).map(|m| m.uid()).ok() != Some(0) {
                let ro_dir = root.join("readonly");
                std::fs::create_dir(&ro_dir).unwrap();
                std::fs::set_permissions(&ro_dir, std::fs::Permissions::from_mode(0o500)).unwrap();
                let contents = b"-- lean certificate payload\n";
                let tmp = write_exclusive_tmp(root.path(), "Optimization.lean", contents).unwrap();
                let dst = ro_dir.join("Optimization.lean");
                let err = link_or_create_new(&tmp, &dst, contents, |_, _| {
                    Err(io::Error::new(io::ErrorKind::PermissionDenied, "EPERM from link(2)"))
                })
                .expect_err("unwritable destination must propagate PermissionDenied");
                assert_eq!(err.kind(), io::ErrorKind::PermissionDenied);
                assert!(!tmp.exists(), "tmp file must be removed on PermissionDenied fallback failure");
                // Restore write bit so TempDir cleanup succeeds.
                std::fs::set_permissions(&ro_dir, std::fs::Permissions::from_mode(0o700)).unwrap();
            }
        }
    }
}
