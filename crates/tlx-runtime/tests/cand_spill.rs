//! A worker's representative candidates go to disk as each segment fills
//! (Stage 4 of memory pressure, `-spill always`), so the memory a wide level
//! costs does not wait for the next worker tick. The level still resolves to
//! the BFS representatives of one worker: the same counts, depth, and
//! outdegree.

use tlx_runtime::io::{Spill, SpillConfig, SpillMode};
use tlx_runtime::{explore, Caps, Model, ModelError, Options, Outcome, StateCodec, StateFormat};
use tlx_testkit::report::{project, ComparisonPolicy, Counts, Projection};
use tlx_testkit::TempDir;

/// Expansions of the initial level: the search's depth.
const LEVELS: u32 = 6;
/// Successors of a state (its class's shares of the next level).
const OUT: u32 = 4;
/// Narrow levels (a segment holds a record or two) and wide ones (many).
const WIDTHS: [u32; 2] = [40, 600];

/// A state `(level, index, hidden)`: the fingerprint ignores the hidden
/// component (as under an uncertified `VIEW`/`SYMMETRY`), so a class has
/// several states and which one represents it decides the successors.
struct Grid {
    levels: u32,
    width: u32,
}

impl StateCodec<(u32, u32, u32)> for Grid {
    fn words(&self) -> usize {
        3
    }
    fn encode(&self, &(level, index, hidden): &(u32, u32, u32), out: &mut [u64]) -> u64 {
        out.copy_from_slice(&[(level as u64) << 32 | index as u64, hidden as u64, 0]);
        self.fingerprint(&(level, index, hidden))
    }
    fn decode(&self, words: &[u64], _depth: u32, _fp: u64) -> (u32, u32, u32) {
        ((words[0] >> 32) as u32, words[0] as u32, words[1] as u32)
    }
}

impl Model for Grid {
    type State = (u32, u32, u32);
    tlx_runtime::model_without_checks!(but coarse_fingerprint);

    fn init_states(&self, out: &mut dyn FnMut((u32, u32, u32))) -> Result<(), ModelError> {
        for index in 0..self.width {
            out((0, index, index % 4));
        }
        Ok(())
    }

    fn successors(
        &self,
        &(level, index, hidden): &(u32, u32, u32),
        out: &mut dyn FnMut((u32, u32, u32), u32) -> bool,
    ) -> Result<(), ModelError> {
        if level + 1 >= self.levels {
            return Ok(());
        }
        for j in 0..OUT {
            let next = (index + j) % self.width;
            // (Which representative is kept changes how many successors a
            // class has: the ordered search must pick the BFS-first one.)
            if !(next + hidden).is_multiple_of(7) && !out((level + 1, next, (next + hidden) % 4), j) {
                return Ok(());
            }
        }
        Ok(())
    }

    fn fingerprint(&self, &(level, index, _): &(u32, u32, u32)) -> u64 {
        ((level as u64) << 32 | index as u64).wrapping_mul(0x9E37_79B9_7F4A_7C15) ^ 0xBEEF
    }

    fn coarse_fingerprint(&self) -> bool {
        true
    }

    fn check_invariants(&self, _s: &(u32, u32, u32)) -> Result<Option<usize>, ModelError> {
        Ok(None)
    }

    fn invariant_names(&self) -> &[String] {
        &[]
    }

    fn action_names(&self) -> &[String] {
        &[]
    }

    fn render(&self, &(level, index, hidden): &(u32, u32, u32)) -> String {
        format!("({level},{index},{hidden})")
    }

    fn caps(&self) -> Caps<'_, (u32, u32, u32)> {
        Caps { format: Some(StateFormat::Words(self)), ..Default::default() }
    }
}

fn summary(r: &tlx_runtime::Report<(u32, u32, u32)>) -> Projection<(u32, u32, u32)> {
    project(r, ComparisonPolicy { outdegree: Counts::Always, ..ComparisonPolicy::COUNTS_AND_LENGTH })
}

fn opts(workers: usize, seg_bytes: usize, spill: Spill) -> Options {
    let mut o = Options { workers, check_deadlock: false, spill, ..Default::default() };
    o.queue.seg_bytes = seg_bytes;
    o
}

fn spill(scratch: &TempDir, name: &str, mode: SpillMode, f: impl FnOnce(&mut SpillConfig)) -> Spill {
    let mut cfg = SpillConfig { mode, dir: Some(scratch.path().join(name)), ..Default::default() };
    f(&mut cfg);
    Spill::new(cfg)
}

/// Segments of one record and of several, `-spill always`: the spilled
/// candidates resolve to the representatives, counts, and outdegrees of one
/// worker.
#[test]
fn eagerly_spilled_candidates_resolve_as_one_worker() {
    let scratch = TempDir::new("cand-spill");
    for (width, seg_bytes) in [(WIDTHS[0], 64), (WIDTHS[1], 256)] {
        let m = Grid { levels: LEVELS, width };
        let one = summary(&explore(&m, &opts(1, seg_bytes, Spill::new(SpillConfig { mode: SpillMode::Off, ..Default::default() }))));
        assert_eq!(one.outcome, Outcome::Ok);
        assert_eq!(one.counts.as_ref().map(|c| c.distinct), Some((LEVELS * width) as u64));
        for workers in [2, 4, 8] {
            let sp = spill(&scratch, "always", SpillMode::Always, |_| {});
            let r = explore(&m, &opts(workers, seg_bytes, sp.clone()));
            assert_eq!(summary(&r), one, "workers={workers}, width={width}, seg_bytes={seg_bytes}");
            let c = sp.counters();
            assert!(
                c.blocks > 0 && c.read > 0,
                "workers={workers}, width={width}, seg_bytes={seg_bytes}: segments written and read back: {c:?}"
            );
            sp.wait_for_writes();
            sp.wait_for_reads();
            assert!(sp.error().is_none(), "workers={workers}: {:?}", sp.error());
        }
    }
}

/// A failed write of the candidates' segments stops the search with a clean
/// IO outcome instead of dropping candidates.
#[test]
fn a_failed_candidate_write_stops_the_search() {
    let scratch = TempDir::new("cand-spill-error");
    let m = Grid { levels: LEVELS, width: WIDTHS[0] };
    for workers in [2, 4] {
        let sp = spill(&scratch, "fail", SpillMode::Always, |c| c.fail_after = Some(0));
        let r = explore(&m, &opts(workers, 64, sp.clone()));
        match &r.outcome {
            Outcome::Io(msg) => assert!(msg.contains("injected write error"), "{workers} workers: {msg}"),
            o => panic!("{workers} workers: expected an IO failure, got {o:?}"),
        }
        assert!(r.stats.distinct < (LEVELS * WIDTHS[0]) as u64, "the search stopped early");
        sp.wait_for_writes();
    }
}
