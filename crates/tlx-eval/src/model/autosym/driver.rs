//! Automatic symmetry, subgroup, and state-projection orchestration
//! (`tlx_eval::model::autosym`).
//!
//! Runs static symmetry analysis, `CHOOSE` promotion, product/subgroup
//! selection, `.cfg` `SYMMETRY` augmentation, and bounded projection-vs-symmetry
//! comparison, returning a structured [`ReductionOutcome`] so the CLI stays a
//! thin diagnostic/proof-emission adapter (`ARCH-01`, `CODE-03`).

use std::collections::{BTreeSet, HashSet};
use std::sync::Arc;
use std::time::{Duration, Instant};

use tlx_value::{ScalarsetLayout, SymAtom, Value};

use super::augment::apply_augmented;
use super::product::{
    candidate_keys, certify_choose_groups, certify_fresh_alloc_groups, certify_groups, eligible_proven, CertifiedProduct, MAX_ORDER,
};
use super::subgroup::{certify_subgroups, CertifiedSubgroup};
use super::{analyze, sym_group_from_candidate, Analysis, SetResult, Verdict};
use crate::model::symcheck::{self, Bounds};
use crate::model::{InterpModel, ProjectionMode, ReducedProbe, ReductionPipeline, SymLayoutSpec, ViewKind};

/// The time the bounded cross-check of an applied group may take.
pub(super) const CROSS_CHECK_TIME: Duration = Duration::from_millis(20);

/// Bounds of the profitability probe of competing candidate factors: one
/// bounded walk of admitted states (filtered by state and action constraints)
/// to see which proven groups move states, without a second full cross-check
/// cost.
const EFFECT_PROBE_STATES: usize = 256;
const EFFECT_PROBE_DEPTH: u32 = 6;
const EFFECT_PROBE_EDGES: usize = 10_000;
const EFFECT_PROBE_TIME: Duration = Duration::from_millis(10);

/// Bounds for the bounded BFS comparison between an uncomposable projection
/// (`phase-field-projection` / `threshold-counter-projection`) and a competing
/// certified automatic symmetry.
const COMPARE_PROBE_STATES: usize = 1024;
const COMPARE_PROBE_DEPTH: u32 = 8;
const COMPARE_PROBE_EDGES: usize = 20_000;
const COMPARE_PROBE_TIME: Duration = Duration::from_millis(20);

/// Options controlling automatic symmetry, default-mode Class-A projections,
/// and `-optimize` projection selection.
#[derive(Clone, Debug, Default)]
pub struct ReductionOptions {
    /// `-tlc`: compute suggestion only; do not apply any reduction.
    pub tlc: bool,
    /// `-noautosymmetry`: disable default-mode automatic symmetry.
    pub noautosymmetry: bool,
    /// `-noproject`: disable automatic default-mode state projections and
    /// tau-confluence prioritization (while keeping automatic symmetry active
    /// and allowing explicit `-optimize`).
    pub noproject: bool,
    /// `-optimize`: enable the full certified state-projection suite (including
    /// mathematical-integer reductions).
    pub optimize: bool,
    /// Disable explorer-level reductions (`stubborn-por`, `sweep-line-progress`)
    /// when the primary exploration cannot run them (e.g. `-interp -dump`
    /// observed search, `-recover`, or `-coverage`), so applied-stage reporting
    /// and emitted certificates match the traversal that actually runs.
    pub skip_explorer_reductions: bool,
    /// Testing override (`TLX_AUTOSYM_FORCE`): candidate names treated as proven.
    pub forced: Vec<String>,
}

/// A symmetry applied to the search.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Applied {
    /// The group, as TLA+ text (`Permutations(RM) x Permutations(Acceptor)`).
    pub group: String,
}

/// Structured diagnostics and phase timings produced during reduction selection.
#[derive(Clone, Debug, Default)]
pub struct ReductionReport {
    /// Lines for the `"auto symmetry"` `-stats` section.
    pub stats_lines: Vec<String>,
    /// Phase timings to record in `-stats`.
    pub phases: Vec<(&'static str, Duration)>,
}

impl ReductionReport {
    /// Render the `"auto symmetry"` `-stats` section text, if any line was recorded.
    pub fn stats_section(&self) -> Option<String> {
        if self.stats_lines.is_empty() {
            return None;
        }
        let mut text = String::new();
        for line in &self.stats_lines {
            text.push_str(line);
            text.push('\n');
        }
        Some(text)
    }
}

/// Result of [`apply_reductions`].
#[derive(Clone, Debug)]
pub enum ReductionKind {
    /// `-tlc` mode: no reduction applied, with an optional user-facing suggestion line.
    Suggestion(Option<String>),
    /// Default / `-optimize` mode: composable pipeline of certified reductions
    /// plus optional installed symmetry summary.
    Applied { pipeline: ReductionPipeline, symmetry: Option<Applied> },
}

/// Successful outcome of [`apply_reductions`].
#[derive(Clone, Debug)]
pub struct ReductionOutcome {
    pub kind: ReductionKind,
    pub report: ReductionReport,
}

/// Internal witness before attaching the accumulated [`ReductionReport`].
pub(super) struct CrossCheckWitness {
    pub(super) group: String,
    pub(super) added_to_declared: bool,
    pub(super) part: String,
    pub(super) permutation: String,
}

/// A bounded cross-check found a counterexample to a statically proven
/// symmetry group (an internal soundness error, exit 101 in the CLI).
#[derive(Clone, Debug)]
pub struct CrossCheckFailure {
    pub group: String,
    pub added_to_declared: bool,
    pub part: String,
    pub permutation: String,
    pub report: ReductionReport,
}

impl CrossCheckFailure {
    fn from_witness(w: CrossCheckWitness, report: ReductionReport) -> Self {
        Self { group: w.group, added_to_declared: w.added_to_declared, part: w.part, permutation: w.permutation, report }
    }
}

struct PrecertifiedFull {
    names: Vec<String>,
    group_text: String,
    certificate: crate::model::SymmetryCertificate,
}

enum Precertified {
    Full(PrecertifiedFull),
    Subgroup(CertifiedSubgroup),
}

#[derive(Clone, Copy)]
struct SymApplyPolicy<'a> {
    off: bool,
    allow_orbit: bool,
    fast_orbit_only: bool,
    forced: &'a [&'a str],
}

fn orbit_group_allowed(
    gens: &[std::collections::HashMap<SymAtom, Value>],
    cert: &crate::model::SymmetryCertificate,
    fast_orbit_only: bool,
) -> bool {
    !fast_orbit_only || !cert.kind.is_orbit_simulation() || crate::model::symmetry::Group::is_fast_default_orbit_gens(gens)
}

fn orbit_guard_note(group: &str) -> String {
    format!("{group}: fresh-slot allocator orbit symmetry not applied in default mode (requires -optimize for unfactorized >16-element or >16-coset groups)")
}

/// Run automatic symmetry analysis, optional `-optimize` state projection,
/// certified product/subgroup selection, `.cfg` `SYMMETRY` augmentation, and
/// bounded projection-vs-symmetry comparison on `model`.
pub fn apply_reductions(model: &mut InterpModel, opts: &ReductionOptions) -> Result<ReductionOutcome, Box<CrossCheckFailure>> {
    let mut report = ReductionReport::default();
    let mut an = analyze(model);
    let allow_orbit = !opts.tlc && !opts.noautosymmetry;
    let fast_orbit_only = !opts.optimize;

    // Promote `CHOOSE`-rejected candidates only when a connected Lean
    // choice-symmetry certificate (`ChooseSymCertificate`, or `FreshAllocSymCertificate`
    // subject to the fast-canonicalization guard in default mode) proves them statically.
    let mut precertified: Option<Precertified> = None;
    let mut promote_notes: Vec<String> = Vec::new();
    if (opts.tlc || !opts.noautosymmetry)
        && opts.forced.is_empty()
        && model.live.is_empty()
        && not_applicable(model, &an).is_none()
        && an.sets.iter().any(|s| matches!(&s.choose_verdict, Some(Verdict::Proven { .. })))
    {
        precertified = promote_certified_choices(model, &mut an, allow_orbit, fast_orbit_only, &mut promote_notes);
    }
    report.phases.push(("auto symmetry analysis", an.elapsed));
    record_analysis_lines(&an, &mut report.stats_lines);
    report.stats_lines.extend(promote_notes);

    if opts.tlc {
        let suggestion = tlc_suggestion(model, &an, precertified.as_ref(), allow_orbit);
        return Ok(ReductionOutcome { kind: ReductionKind::Suggestion(suggestion), report });
    }

    // Projection keeps priority when it composes with symmetry or reduces more
    // states. Pass eligible proven symmetry keys into state projection so
    // dead-field sentinels avoid moved keys and preserve VIEW equivariance.
    // When a projection does not compose with an eligible certified symmetry
    // group, compare both reduced graphs on a bounded probe so no projection
    // displaces a stronger certified symmetry.
    let sym_eligible = !opts.noautosymmetry && not_applicable(model, &an).is_none();
    let eligible_sets = if sym_eligible { eligible_proven(&an) } else { Vec::new() };
    let sym_keys = collect_sym_keys(&eligible_sets, sym_eligible, &an);
    let mut sym_ints: std::collections::BTreeSet<i32> = eligible_sets
        .iter()
        .flat_map(|s| s.candidate.elems.iter())
        .filter_map(|v| match v {
            tlx_value::Value::Int(n) => i32::try_from(*n).ok(),
            _ => None,
        })
        .collect();
    if sym_eligible {
        for sg in &an.subgroups {
            for sort in &sg.sorts {
                for atom in sort {
                    if let tlx_value::SymAtom::Int(n) = atom {
                        sym_ints.insert(*n);
                    }
                }
            }
        }
    }

    let proj_mode = if opts.optimize {
        Some(ProjectionMode::FullOptimize)
    } else if !opts.tlc && !opts.noproject {
        Some(ProjectionMode::DefaultSafe)
    } else {
        None
    };

    let unprojected =
        (proj_mode.is_some() && (!eligible_sets.is_empty() || (sym_eligible && !an.subgroups.is_empty()))).then(|| model.clone());
    let declared_unprojected = (proj_mode.is_some() && model.has_symmetry()).then(|| model.clone());
    let mut projected = proj_mode
        .and_then(|mode| {
            if model.has_symmetry() {
                model.project_with_declared_symmetry(&sym_keys, &sym_ints, mode)
            } else {
                model.project_state_with_sym_keys_and_ints(&sym_keys, &sym_ints, mode)
            }
        })
        .map(|(rule, _)| rule);
    let reusable = if projected.is_none() { precertified.take() } else { None };
    let forced_refs: Vec<&str> = opts.forced.iter().map(String::as_str).collect();
    let sym_policy = SymApplyPolicy { off: opts.noautosymmetry, allow_orbit, fast_orbit_only, forced: &forced_refs };

    let mut apply_notes = Vec::new();
    let mut applied = match apply_symmetry(model, &mut an, sym_policy, reusable, &mut apply_notes, &mut report.phases) {
        Ok(a) => a,
        Err(w) => {
            for note in apply_notes {
                if !report.stats_lines.contains(&note) {
                    report.stats_lines.push(note);
                }
            }
            return Err(Box::new(CrossCheckFailure::from_witness(w, report)));
        }
    };

    // If a non-`Erasure` projection (`phase-field-projection`,
    // `derived-state-projection`, or `sequential-state-projection`) over an
    // active declared `.cfg` `SYMMETRY` did not receive a connected composed
    // symmetry certificate (`applied.is_none()`), fail closed rather than
    // running an uncertified projection under `SYMMETRY`: revert and retry
    // `Erasure`-only fallback (which preserves the existing sanity-probed
    // declared-symmetry path) or stay on the verbatim declared search.
    if applied.is_none() && projected.is_some_and(|r| r != "unobserved-state-projection") && model.has_symmetry() {
        let failed_rule = projected.unwrap();
        if let Some(orig) = declared_unprojected.clone() {
            *model = orig;
        }
        projected = model.project_unobserved_with_declared_symmetry(&sym_keys).map(|(rule, _)| rule);
        apply_notes.push(format!("{failed_rule}: not composed with declared SYMMETRY (no connected symmetry certificate)"));
        if projected.is_some() {
            applied = match apply_symmetry(model, &mut an, sym_policy, None, &mut apply_notes, &mut report.phases) {
                Ok(a) => a,
                Err(w) => {
                    for note in apply_notes {
                        if !report.stats_lines.contains(&note) {
                            report.stats_lines.push(note);
                        }
                    }
                    return Err(Box::new(CrossCheckFailure::from_witness(w, report)));
                }
            };
        }
    }

    // When `unobserved-state-projection` composed with an uncertified declared
    // `.cfg` `SYMMETRY` (`applied.is_none()`), run a bounded `symcheck` sanity
    // probe if no `declared_broken` choice blocked static checking: revert to
    // the verbatim declared search if the user's `SYMMETRY` is violated.
    if applied.is_none() && projected.is_some() && model.has_symmetry() {
        let should_probe = an.declared_broken.as_deref().is_none_or(|why| !why.contains("CHOOSE"));
        if should_probe {
            let bounds = Bounds { time: Some(CROSS_CHECK_TIME), ..Bounds::default() };
            let t0 = Instant::now();
            let check = symcheck::check(model, &bounds);
            report.phases.push(("declared symmetry projection probe", t0.elapsed()));
            let broken = match check {
                Ok(r) => r.witness.map(|w| format!("{} ({})", w.part, w.permutation)),
                Err(e) => Some(e.message),
            };
            if let Some(why) = broken {
                if let Some(orig) = declared_unprojected {
                    *model = orig;
                }
                projected = None;
                apply_notes.push(format!("unobserved-state-projection: not composed with declared SYMMETRY ({why})"));
            }
        }
    }

    if applied.is_none() {
        if let (Some(proj_rule), Some(sym_model)) = (projected, unprojected) {
            let mut sym_report = ReductionReport::default();
            let race_policy = SymApplyPolicy { off: false, allow_orbit, fast_orbit_only, forced: &forced_refs };
            let race = race_projection_vs_symmetry(model, sym_model, proj_rule, &an, race_policy, precertified, &mut sym_report);
            report.phases.extend(sym_report.phases);
            match race {
                Ok(Some((sym_model, sym_applied))) => {
                    *model = sym_model;
                    applied = Some(sym_applied);
                    apply_notes = sym_report.stats_lines;
                }
                Ok(None) => {}
                Err(w) => {
                    report.stats_lines.extend(sym_report.stats_lines);
                    return Err(Box::new(CrossCheckFailure::from_witness(w, report)));
                }
            }
        } else if projected.is_none() && !model.has_symmetry() && (!sym_keys.is_empty() || !sym_ints.is_empty()) {
            // Symmetry certification declined; retry standalone projection /
            // confluence without symmetry-key phase avoidance so an uncertifiable
            // symmetry candidate never suppresses a valid standalone reduction.
            if let Some(mode) = proj_mode {
                let empty_keys = std::collections::BTreeSet::new();
                let empty_ints = std::collections::BTreeSet::new();
                let _ = model.project_state_with_sym_keys_and_ints(&empty_keys, &empty_ints, mode);
            }
        }
    }

    // Install certified guard-based stubborn-set / BFS sleep-set POR
    // (`StubbornPorCertificate.lean`) or an orthogonal zero-regress sweep-line
    // progress measure (`SweepLineCertificate.lean`) under `-optimize` after
    // any state projection and symmetry have settled.
    //
    // Precedence: active stubborn-set reduction (`stubborn_active`) takes
    // priority over sweep-line; otherwise sweep-line takes priority over
    // sleep-sets-only POR (since `tlx-runtime` disables sweep-line whenever
    // `TransitionPor` is active).
    if opts.optimize && !opts.tlc && !opts.noproject && !opts.skip_explorer_reductions {
        let t_por = Instant::now();
        let prepared_por = model.prepare_stubborn_por(opts.optimize, opts.tlc, opts.noproject);
        if let Some(por) = prepared_por {
            if por.stubborn_active {
                let details = model.commit_stubborn_por(por);
                report.phases.push(("stubborn POR synthesis", t_por.elapsed()));
                apply_notes.push(format!("stubborn-por: {}", details.join(", ")));
            } else {
                let t_sw = Instant::now();
                if let Some(terms) = model.install_sweep_line(opts.optimize, opts.tlc, opts.noproject) {
                    report.phases.push(("sweep-line progress synthesis", t_sw.elapsed()));
                    apply_notes.push(format!("sweep-line-progress: {}", terms.join(" + ")));
                } else if por.sleep_enabled {
                    let details = model.commit_stubborn_por(por);
                    report.phases.push(("stubborn POR synthesis", t_por.elapsed()));
                    apply_notes.push(format!("stubborn-por: {}", details.join(", ")));
                }
            }
        } else {
            let t_sw = Instant::now();
            if let Some(terms) = model.install_sweep_line(opts.optimize, opts.tlc, opts.noproject) {
                report.phases.push(("sweep-line progress synthesis", t_sw.elapsed()));
                apply_notes.push(format!("sweep-line-progress: {}", terms.join(" + ")));
            }
        }
    }

    for note in apply_notes {
        if !report.stats_lines.contains(&note) {
            report.stats_lines.push(note);
        }
    }
    Ok(ReductionOutcome { kind: ReductionKind::Applied { pipeline: model.reduction_pipeline().clone(), symmetry: applied }, report })
}

fn record_analysis_lines(an: &Analysis, lines: &mut Vec<String>) {
    for s in an.proven() {
        lines.push(format!("{}: proven {}", s.candidate.name, s.group_text().unwrap_or_default()));
    }
    for sg in &an.subgroups {
        lines.push(format!("{}: proven {}", sg.candidates.join(", "), sg.group_text()));
    }
    lines.extend(an.rejections());
    for e in &an.effects {
        lines.push(format!("not applicable: {e}"));
    }
}

fn tlc_suggestion(model: &InterpModel, an: &Analysis, precertified: Option<&Precertified>, allow_orbit: bool) -> Option<String> {
    // With a `VIEW`, TLC's verbatim path (least orbit state, then the view)
    // needs the view to be a symmetry-compatible encoding of the whole
    // state: only a full-retention tuple is a bijection. An omitting tuple's
    // certified composition is a default-mode reduction, not advice to
    // declare the group, so it gets no suggestion.
    if model.has_non_identity_view() {
        return None;
    }
    let cert_group = if model.live.is_empty() {
        if !an.group_text().is_empty() && not_applicable(model, an).is_none() {
            let text = match precertified {
                Some(Precertified::Full(pc)) => Some(pc.group_text.clone()),
                Some(Precertified::Subgroup(sub)) => Some(sub.text.clone()),
                None => {
                    let eligible = eligible_proven(an);
                    let full_res = certify_groups(model, &eligible, allow_orbit);
                    let full_ord = full_res.as_ref().map_or(1u128, |(sel, _)| sel.iter().fold(1u128, |o, s| o * s.group_order()));
                    if let Some(sub) = certify_subgroups(model, &an.subgroups, &eligible, full_ord, allow_orbit) {
                        Some(sub.text)
                    } else {
                        full_res.map(|(sel, _)| sel.iter().filter_map(|s| s.group_text()).collect::<Vec<_>>().join(" x "))
                    }
                }
            };
            Some(text)
        } else {
            Some(None)
        }
    } else {
        None
    };
    an.suggestion_for(cert_group.as_ref().map(|o| o.as_deref()))
}

fn collect_sym_keys(eligible_sets: &[&SetResult], sym_eligible: bool, an: &Analysis) -> BTreeSet<Arc<str>> {
    let mut sym_keys: BTreeSet<Arc<str>> = eligible_sets
        .iter()
        .flat_map(|s| {
            s.candidate.elems.iter().filter_map(|e| SymAtom::from_any_value(e).and_then(|a| a.sym_opt()).map(|sym| Arc::from(sym.as_str())))
        })
        .collect();
    if sym_eligible {
        for sg in &an.subgroups {
            for sort in &sg.sorts {
                for atom in sort {
                    if let Some(sym) = atom.sym_opt() {
                        sym_keys.insert(Arc::from(sym.as_str()));
                    }
                }
            }
        }
    }
    sym_keys
}

fn race_projection_vs_symmetry(
    proj_model: &InterpModel,
    mut sym_model: InterpModel,
    proj_rule: &'static str,
    an: &Analysis,
    policy: SymApplyPolicy<'_>,
    precertified: Option<Precertified>,
    sym_report: &mut ReductionReport,
) -> Result<Option<(InterpModel, Applied)>, CrossCheckWitness> {
    let mut an_sym = an.clone();
    let Some(sym_applied) =
        apply_symmetry(&mut sym_model, &mut an_sym, policy, precertified, &mut sym_report.stats_lines, &mut sym_report.phases)?
    else {
        return Ok(None);
    };
    let t0 = Instant::now();
    let keep_proj = match (
        proj_model.probe_reduced_size(COMPARE_PROBE_STATES, COMPARE_PROBE_DEPTH, COMPARE_PROBE_EDGES, COMPARE_PROBE_TIME),
        sym_model.probe_reduced_size(COMPARE_PROBE_STATES, COMPARE_PROBE_DEPTH, COMPARE_PROBE_EDGES, COMPARE_PROBE_TIME),
    ) {
        (Some(proj_probe), Some(sym_probe)) => projection_beats_sym(&proj_probe, &sym_probe),
        _ => false,
    };
    sym_report.phases.push(("projection vs symmetry probe", t0.elapsed()));
    if !keep_proj {
        sym_report.stats_lines.push(format!("{proj_rule}: not applied (bounded probe did not show fewer states than certified symmetry)"));
        Ok(Some((sym_model, sym_applied)))
    } else {
        Ok(None)
    }
}

/// Return `true` only when the bounded probes affirmatively show that the
/// projection explores strictly fewer states than the competing certified
/// symmetry. Ties, timeouts, and inconclusive incomplete prefixes keep the
/// default certified symmetry.
pub(crate) fn projection_beats_sym(proj: &ReducedProbe, sym: &ReducedProbe) -> bool {
    proj.strictly_smaller_than(sym)
}

/// Probe which eligible candidate groups move at least one admitted state
/// within the effect-probe budget, wiring certified `ScalarsetLayout`s for
/// `Int` scalarset candidates into [`symcheck::probe_movement_with_layout`].
fn probe_candidate_movement(model: &InterpModel, eligible: &[&SetResult], phases: &mut Vec<(&'static str, Duration)>) -> Vec<bool> {
    let group_gens: Vec<Vec<_>> = eligible.iter().map(|s| s.generators()).collect();
    let owned_layouts: Vec<Option<Vec<ScalarsetLayout>>> = eligible
        .iter()
        .map(|s| {
            if !s.full() || !s.candidate.elems.first().is_some_and(|v| matches!(v, Value::Int(_))) {
                return None;
            }
            let atoms = candidate_keys(s);
            let group = sym_group_from_candidate(&model.ip, &s.candidate, &atoms)?;
            model.symmetry_certificate_with_layout(std::slice::from_ref(&group)).and_then(|(_, layouts)| layouts)
        })
        .collect();
    let layout_refs: Vec<Option<&[ScalarsetLayout]>> = owned_layouts.iter().map(|opt| opt.as_deref()).collect();
    let bounds = Bounds {
        states: EFFECT_PROBE_STATES,
        depth: EFFECT_PROBE_DEPTH,
        edges: EFFECT_PROBE_EDGES,
        time: Some(EFFECT_PROBE_TIME),
        ..Bounds::default()
    };
    let t0 = Instant::now();
    let res = symcheck::probe_movement_with_layout(model, &group_gens, Some(&layout_refs), &bounds);
    phases.push(("auto symmetry effect probe", t0.elapsed()));
    let mut moved = res.unwrap_or_else(|_| vec![true; eligible.len()]);
    // Only `Int` scalarsets without a certified position layout fall back
    // conservatively to potentially moving, since `Plain` layout leaves
    // integers unpermuted.
    for (idx, s) in eligible.iter().enumerate() {
        if s.candidate.elems.first().is_some_and(|v| matches!(v, Value::Int(_))) && owned_layouts[idx].is_none() {
            moved[idx] = true;
        }
    }
    moved
}

/// Certify the largest disjoint full-symmetric product, iteratively dropping
/// inert selected factors that displace an unselected productive factor.
fn select_full_product<'a>(
    model: &InterpModel,
    eligible: &[&'a SetResult],
    policy: SymApplyPolicy<'_>,
    mut precertified: Option<PrecertifiedFull>,
    pending_notes: &mut Vec<String>,
    phases: &mut Vec<(&'static str, Duration)>,
) -> Option<(Vec<&'a SetResult>, CertifiedProduct)> {
    if eligible.is_empty() {
        return None;
    }
    let mut movement: Option<Vec<bool>> = None;
    let mut excluded: Vec<String> = Vec::new();
    let mut fallback: Option<(Vec<&'a SetResult>, CertifiedProduct)> = None;
    loop {
        let remaining: Vec<&'a SetResult> = eligible.iter().copied().filter(|s| !excluded.contains(&s.candidate.name)).collect();
        let reused = if policy.forced.is_empty() {
            precertified.take().and_then(|pc| {
                let sel = pc
                    .names
                    .iter()
                    .map(|name| remaining.iter().copied().find(|s| s.candidate.name == *name))
                    .collect::<Option<Vec<_>>>()?;
                Some((sel, CertifiedProduct { certificate: pc.certificate, layouts: SymLayoutSpec::default() }))
            })
        } else {
            None
        };
        let Some((selected, cert_out)) = reused.or_else(|| certify_groups(model, &remaining, policy.allow_orbit)) else {
            if let Some(prev) = fallback.take() {
                pending_notes.clear();
                return Some(prev);
            }
            return None;
        };
        let unselected: Vec<&'a SetResult> =
            remaining.iter().copied().filter(|s| s.full() && !selected.iter().any(|chosen| std::ptr::eq(*s, *chosen))).collect();
        if !unselected.is_empty() {
            let moved = movement.get_or_insert_with(|| probe_candidate_movement(model, eligible, phases));
            let is_moved = |s: &SetResult| eligible.iter().position(|e| std::ptr::eq(*e, s)).is_none_or(|idx| moved[idx]);
            let inert: Vec<&'a SetResult> = selected.iter().copied().filter(|s| !is_moved(s)).collect();
            let displaced = !inert.is_empty() && unselected.iter().any(|s| is_moved(s));
            if displaced {
                for s in &inert {
                    pending_notes.push(format!(
                        "{}: not applied (its permutations fix every admitted state the bounded probe reached, and it would displace a productive group)",
                        s.candidate.name
                    ));
                    excluded.push(s.candidate.name.clone());
                }
                if fallback.is_none() {
                    fallback = Some((selected, cert_out));
                }
                continue;
            }
        }
        return Some((selected, cert_out));
    }
}

/// Apply the proven symmetry of `an` to `model` when it is allowed: the
/// safety search only (no temporal properties), no unsupported VIEW, and no
/// builtin whose output or result depends on the states explored. A declared
/// `.cfg` `SYMMETRY` is enlarged when the proven candidates extend it
/// (`apply_augmented`); otherwise no automatic group is applied. Before an
/// automatic group is installed, a bounded check of it runs as a cross-check
/// of the proof; a witness returns `Err(CrossCheckWitness)`.
fn apply_symmetry(
    model: &mut InterpModel,
    an: &mut Analysis,
    policy: SymApplyPolicy<'_>,
    precertified: Option<Precertified>,
    notes: &mut Vec<String>,
    phases: &mut Vec<(&'static str, Duration)>,
) -> Result<Option<Applied>, CrossCheckWitness> {
    if policy.off {
        notes.push("not applied: -noautosymmetry".into());
        return Ok(None);
    }
    an.force(policy.forced);
    if model.has_symmetry() {
        if let Some(why) = not_applicable_with(model, an, true) {
            notes.push(format!("not applied: {why}"));
            return Ok(None);
        }
        return apply_augmented(model, an, notes, phases);
    }
    if let Some(why) = not_applicable(model, an) {
        notes.push(format!("not applied: {why}"));
        return Ok(None);
    }
    let proven: Vec<&SetResult> = an.proven().collect();
    let has_subgroups = !an.subgroups.is_empty();
    if proven.is_empty() && !has_subgroups {
        return Ok(None);
    }
    let eligible = eligible_proven(an);
    for s in proven.iter().filter(|s| s.group_order() > MAX_ORDER) {
        notes.push(format!("{}: not applied (the group would have more than {MAX_ORDER} elements)", s.candidate.name));
    }
    if eligible.is_empty() && !has_subgroups {
        return Ok(None);
    }

    let (precert_full, precert_sub) = match precertified {
        Some(Precertified::Full(full)) => (Some(full), None),
        Some(Precertified::Subgroup(sub)) => (None, Some(sub)),
        None => (None, None),
    };
    let subgroups_allowed = has_subgroups && !model.has_automatic_projection() && !matches!(model.classify_view(), ViewKind::Custom);
    let max_full_order = eligible.iter().fold(1u128, |o, s| o.saturating_mul(s.group_order()));

    let mut pending_notes = Vec::new();
    let (full_choice, mut sub_choice) =
        if subgroups_allowed && policy.forced.is_empty() && precert_sub.as_ref().is_some_and(|sub| sub.order >= max_full_order) {
            (None, precert_sub)
        } else {
            let full_choice = select_full_product(model, &eligible, policy, precert_full, &mut pending_notes, phases);
            let full_order = full_choice.as_ref().map_or(1u128, |(sel, _)| sel.iter().fold(1u128, |o, s| o * s.group_order()));
            let sub_choice = if subgroups_allowed {
                precert_sub
                    .filter(|sub| policy.forced.is_empty() && sub.order > full_order)
                    .or_else(|| certify_subgroups(model, &an.subgroups, &eligible, full_order, policy.allow_orbit))
            } else {
                None
            };
            (full_choice, sub_choice)
        };

    if let Some(sub) = &sub_choice {
        if !orbit_group_allowed(&sub.gens, &sub.certificate, policy.fast_orbit_only) {
            notes.push(orbit_guard_note(&sub.text));
            sub_choice = None;
        }
    }

    let (gens, text, certificate, layouts) = if let Some(sub) = sub_choice {
        (sub.gens, sub.text, sub.certificate, sub.layouts)
    } else if let Some((selected, cert)) = full_choice {
        let gens: Vec<_> = selected.iter().flat_map(|s| s.generators()).collect();
        let text = selected.iter().filter_map(|s| s.group_text()).collect::<Vec<_>>().join(" x ");
        if !orbit_group_allowed(&gens, &cert.certificate, policy.fast_orbit_only) {
            notes.push(orbit_guard_note(&text));
            return Ok(None);
        }
        notes.extend(pending_notes);
        (gens, text, cert.certificate, cert.layouts)
    } else {
        if model.has_view() {
            notes.push("not applied: no connected Lean certificate covers automatic symmetry over the cfg VIEW (an omitted variable may be live in a retained predicate or update)".into());
        } else {
            notes.push("not applied: no connected Lean certificate for automatic symmetry".into());
        }
        return Ok(None);
    };

    let bounds = Bounds { time: Some(CROSS_CHECK_TIME), ..Bounds::default() };
    let t0 = Instant::now();
    let check = if certificate.kind.is_orbit_simulation() {
        symcheck::check_orbit_perms(model, gens.clone(), &bounds)
    } else {
        symcheck::check_perms_with_spec(model, gens.clone(), layouts.as_ref(), &bounds)
    };
    phases.push(("auto symmetry cross-check", t0.elapsed()));
    match check {
        Ok(r) => {
            if let Some(w) = r.witness {
                return Err(CrossCheckWitness { group: text, added_to_declared: false, part: w.part, permutation: w.permutation });
            }
        }
        Err(e) => {
            notes.push(format!("not applied: cross-check failed ({})", e.message));
            return Ok(None);
        }
    }
    let prior_stage = (model.has_automatic_projection() || model.tau_action_count() > 0)
        .then(|| model.reduction_pipeline().primary_stage().cloned())
        .flatten();
    if let Err(e) = model.apply_symmetry_with_spec(gens, layouts) {
        notes.push(format!("not applied: {}", e.message));
        return Ok(None);
    }
    // A declared tuple `VIEW` that omits certified-erasable variables is keyed
    // by the orbit of the projected value (the composed certificate's key)
    // instead of a whole-state least representative, which would refine the
    // certified quotient and could lose counterexample replay.
    if matches!(model.classify_view(), ViewKind::OmittingTuple(_)) {
        model.install_view_projection();
    }
    if let Some(stage) = prior_stage {
        model.record_composed_symmetry_stage(stage, certificate);
    } else {
        model.record_symmetry_stage(vec![text.clone()], certificate);
    }
    Ok(Some(Applied { group: text }))
}

fn promote_full_choice(an: &mut Analysis, selected: &[&SetResult], certificate: crate::model::SymmetryCertificate) -> Option<Precertified> {
    let names: Vec<String> = selected.iter().map(|s| s.candidate.name.clone()).collect();
    let certified_names: HashSet<&str> = names.iter().map(String::as_str).collect();
    let mut promoted_any = false;
    for s in &mut an.sets {
        if certified_names.contains(s.candidate.name.as_str()) {
            if let Some(v @ Verdict::Proven { .. }) = &s.choose_verdict {
                s.verdict = v.clone();
                promoted_any = true;
            }
        }
    }
    if !promoted_any {
        return None;
    }
    let all_eligible_covered =
        an.proven().filter(|s| s.group_order() <= MAX_ORDER && s.full()).all(|s| certified_names.contains(s.candidate.name.as_str()));
    if !all_eligible_covered {
        return None;
    }
    let group_text = selected.iter().filter_map(|s| s.group_text()).collect::<Vec<_>>().join(" x ");
    Some(Precertified::Full(PrecertifiedFull { names, group_text, certificate }))
}

fn promote_certified_choices(
    model: &InterpModel,
    an: &mut Analysis,
    allow_orbit: bool,
    fast_orbit_only: bool,
    notes: &mut Vec<String>,
) -> Option<Precertified> {
    let mut trial = an.clone();
    let mut has_promotable = false;
    for s in &mut trial.sets {
        if let Some(v @ Verdict::Proven { .. }) = &s.choose_verdict {
            s.verdict = v.clone();
            has_promotable = true;
        }
    }
    if !has_promotable {
        return None;
    }
    let eligible = eligible_proven(&trial);
    if let Some((selected, certificate)) = certify_choose_groups(model, &eligible, false) {
        return promote_full_choice(an, &selected, certificate);
    }
    if !allow_orbit {
        return None;
    }
    // Coupled subgroup + fresh-slot allocator `CHOOSE`: prefer the joint
    // subgroup certification when it satisfies the default-mode fast-orbit
    // guard (or `-optimize` is active), threading `CertifiedSubgroup` through
    // `Precertified` so `apply_symmetry` does not re-run it.
    if !an.subgroups.is_empty() && !matches!(model.classify_view(), ViewKind::Custom) {
        let base_order = eligible_proven(an).iter().fold(1u128, |o, s| o.saturating_mul(s.group_order()));
        if let Some(sub) = certify_subgroups(model, &trial.subgroups, &eligible, base_order, true) {
            if orbit_group_allowed(&sub.gens, &sub.certificate, fast_orbit_only) {
                let promoted_set: HashSet<&str> = sub.full_names.iter().map(String::as_str).collect();
                for s in &mut an.sets {
                    if promoted_set.contains(s.candidate.name.as_str()) {
                        if let Some(v @ Verdict::Proven { .. }) = &s.choose_verdict {
                            s.verdict = v.clone();
                        }
                    }
                }
                return Some(Precertified::Subgroup(sub));
            }
            notes.push(orbit_guard_note(&sub.text));
        }
    }
    if let Some((selected, certificate)) = certify_fresh_alloc_groups(model, &eligible) {
        return promote_full_choice(an, &selected, certificate);
    }
    None
}

/// Why no symmetry is applied to `model` at all, if so.
fn not_applicable(model: &InterpModel, an: &Analysis) -> Option<String> {
    not_applicable_with(model, an, false)
}

/// Like [`not_applicable`]; `allow_declared` permits a declared `.cfg`
/// `SYMMETRY` when the caller certifies it (alone or as a superset) instead of
/// keeping the declaration uncertified.
fn not_applicable_with(model: &InterpModel, an: &Analysis, allow_declared: bool) -> Option<String> {
    if !allow_declared && model.has_symmetry() {
        return Some("the cfg declares a SYMMETRY".into());
    }
    if !model.has_automatic_projection() {
        // A declared tuple `VIEW` that is a permutation of the state variables
        // is a bijection on states, and one that omits variables composes with
        // certified erasure; both are certified below. Under an active declared
        // `.cfg` `SYMMETRY`, only a full-retention bijective tuple `VIEW` is
        // eligible for certification; any other view keeps the original search.
        match model.classify_view() {
            ViewKind::None | ViewKind::IdentityTuple(_) => {}
            ViewKind::OmittingTuple(_) if model.has_symmetry() => {
                return Some("the cfg has a non-bijective VIEW".into());
            }
            ViewKind::OmittingTuple(_) => {}
            ViewKind::Custom if model.has_symmetry() => {
                return Some("the cfg has a non-bijective VIEW".into());
            }
            ViewKind::Custom => {
                return Some("the cfg VIEW is not a tuple of distinct state variables".into());
            }
        }
    }
    if !model.live.is_empty()
        && !model.has_temporal_state_projection()
        && (model.has_automatic_projection() || model.has_non_identity_view())
    {
        return Some("the cfg VIEW omits state variables (not supported for temporal symmetry)".into());
    }
    if let Some(e) = an.effects.first() {
        return Some(format!("the output or results depend on the states explored ({e})"));
    }
    if an.incomplete {
        return Some("the analysis is incomplete".into());
    }
    None
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn projection_probe_keeps_symmetry_on_inconclusive_or_tied_prefixes() {
        // Measured projection win (both completed, e.g., 2-actor 9 vs 10): projection wins.
        assert!(projection_beats_sym(
            &ReducedProbe { distinct: 9, completed: true, cumulative_by_depth: vec![1, 5, 9] },
            &ReducedProbe { distinct: 10, completed: true, cumulative_by_depth: vec![1, 5, 10] },
        ));
        // Equal completed tie: keep default symmetry.
        assert!(!projection_beats_sym(
            &ReducedProbe { distinct: 10, completed: true, cumulative_by_depth: vec![1, 5, 10] },
            &ReducedProbe { distinct: 10, completed: true, cumulative_by_depth: vec![1, 5, 10] },
        ));
        // Equal incomplete prefix (e.g., deterministic startup exhausting depth cap): keep symmetry.
        let startup = ReducedProbe { distinct: 9, completed: false, cumulative_by_depth: vec![1, 2, 3, 4, 5, 6, 7, 8, 9] };
        assert!(!projection_beats_sym(&startup, &startup));
        // Projection completes strictly smaller than symmetry's incomplete cap: projection wins.
        assert!(projection_beats_sym(
            &ReducedProbe { distinct: 400, completed: true, cumulative_by_depth: vec![1, 50, 400] },
            &ReducedProbe { distinct: 1025, completed: false, cumulative_by_depth: vec![1, 100] },
        ));
        // Projection finishes but symmetry timed out before reaching projection's count: inconclusive, keep symmetry.
        assert!(!projection_beats_sym(
            &ReducedProbe { distinct: 400, completed: true, cumulative_by_depth: vec![1, 50, 400] },
            &ReducedProbe { distinct: 200, completed: false, cumulative_by_depth: vec![1, 100] },
        ));
        // Symmetry finishes while projection is incomplete: keep symmetry.
        assert!(!projection_beats_sym(
            &ReducedProbe { distinct: 1025, completed: false, cumulative_by_depth: vec![1, 100] },
            &ReducedProbe { distinct: 378, completed: true, cumulative_by_depth: vec![1, 20, 378] },
        ));
        // No comparable shared BFS level (e.g., symmetry timed out during Init): keep symmetry.
        assert!(!projection_beats_sym(
            &ReducedProbe { distinct: 343, completed: false, cumulative_by_depth: vec![343] },
            &ReducedProbe { distinct: 5, completed: false, cumulative_by_depth: vec![] },
        ));
        // Equal shared prefix with an extra level on projection side: keep symmetry.
        assert!(!projection_beats_sym(
            &ReducedProbe { distinct: 20, completed: false, cumulative_by_depth: vec![1, 5, 20] },
            &ReducedProbe { distinct: 5, completed: false, cumulative_by_depth: vec![1, 5] },
        ));
        // Strict win at deepest shared completed BFS level: projection wins.
        assert!(projection_beats_sym(
            &ReducedProbe { distinct: 20, completed: false, cumulative_by_depth: vec![1, 5, 20] },
            &ReducedProbe { distinct: 8, completed: false, cumulative_by_depth: vec![1, 8] },
        ));
    }
}
