//! The manifest of a checkpoint (`MANIFEST`): its format.

use tlx_value::ser::{Reader, Writer};

use super::Segments;
use crate::explore::resume::BaseCounters;
use crate::explore::{Outcome, OutdegreeHist, OUTDEGREE_BUCKETS};

/// The version of the manifest's contents.
const VERSION: u64 = 5;

/// The wire tag of a checkpointed invariant violation (`-continue`).
pub(super) const CONTINUED_INVARIANT: u8 = 0;

/// The wire tag of a checkpointed action-property violation (`-continue`).
pub(super) const CONTINUED_ACTION_PROP: u8 = 1;

// The manifest's `ManifestContinued.kind` tags must stay distinct (`ARCH-07`).
const _: () = assert!(CONTINUED_INVARIANT != CONTINUED_ACTION_PROP);

/// The kind of a continued violation (`-continue`) recorded before the
/// checkpoint: its tag is part of the manifest's wire format.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum ContinuedKind {
    Invariant,
    ActionProperty,
}

impl ContinuedKind {
    /// The manifest tag of this kind.
    pub(super) fn to_tag(self) -> u8 {
        match self {
            ContinuedKind::Invariant => CONTINUED_INVARIANT,
            ContinuedKind::ActionProperty => CONTINUED_ACTION_PROP,
        }
    }

    /// The kind of manifest tag `tag`, or `None` if it is not one.
    pub(super) fn from_tag(tag: u8) -> Option<ContinuedKind> {
        match tag {
            CONTINUED_INVARIANT => Some(ContinuedKind::Invariant),
            CONTINUED_ACTION_PROP => Some(ContinuedKind::ActionProperty),
            _ => None,
        }
    }
}

/// A continued violation (`-continue`) recorded before the checkpoint.
#[derive(Clone, Debug)]
pub(super) struct ManifestContinued {
    pub(super) kind: ContinuedKind,
    pub(super) name: String,
    pub(super) at: u64,
    pub(super) expand_level: u32,
    pub(super) in_init: bool,
    pub(super) state_depth: u32,
    /// Checkpoint-normalized words of an unarchived encoded state (empty if
    /// archived, archive disabled, or object-format model).
    pub(super) words: Vec<u64>,
    pub(super) fp: u64,
}

impl ManifestContinued {
    /// The kind and name of the `-continue` violation `outcome` records, or
    /// `None` if a checkpoint does not keep that outcome.
    pub(super) fn from_outcome(outcome: &Outcome) -> Option<(ContinuedKind, &str)> {
        Some(match outcome {
            Outcome::InvariantViolated(name) => (ContinuedKind::Invariant, name),
            Outcome::ActionPropertyViolated(name) => (ContinuedKind::ActionProperty, name),
            _ => return None,
        })
    }

    /// The `-continue` violation this manifest entry records.
    pub(super) fn outcome(&self) -> Outcome {
        match self.kind {
            ContinuedKind::Invariant => Outcome::InvariantViolated(self.name.clone()),
            ContinuedKind::ActionProperty => Outcome::ActionPropertyViolated(self.name.clone()),
        }
    }
}

/// A file of the seen set's fingerprints (ascending).
#[derive(Clone, Debug)]
pub(super) struct FpSection {
    pub(super) name: String,
    pub(super) count: u64,
    /// It continues the previous one: their fingerprints are ascending
    /// together (the parts of the table).
    pub(super) joined: bool,
}

/// The manifest of a checkpoint.
#[derive(Clone)]
pub(super) struct Manifest {
    pub(super) number: u64,
    pub(super) identity: Vec<(String, String)>,
    /// The workers of the checkpointed search.
    pub(super) workers: usize,
    /// Stable history shard IDs are the dense range `0..shards`.
    /// Independent of the number of workers taking this checkpoint.
    pub(super) shards: usize,
    /// The depth of the queued states.
    pub(super) level: u32,
    /// The counters (its depth: of the search so far; the `-coverage`
    /// counts so far, empty if not counting).
    pub(super) base: BaseCounters,
    pub(super) distinct: u64,
    pub(super) queued: u64,
    /// The queue has the BFS positions of its states.
    pub(super) ordered: bool,
    /// The archive is complete (files `archive-<w>`).
    pub(super) archive: bool,
    /// The liveness edges are recorded (files `edges-<shard>`).
    pub(super) edges: bool,
    /// The states of the levels below this one were expanded before a
    /// resume (after a layout miss), and their liveness edges are recorded
    /// only at the end of the search, from the archive (`Shared::live_pre`);
    /// 0 if none.
    pub(super) pre_level: u32,
    /// The words of the encoded states (0: `Persist` bytes).
    pub(super) words: usize,
    /// The files of the seen set (the runs, then the parts of the table).
    pub(super) fp_sections: Vec<FpSection>,
    /// The files of the queue, in claim order.
    pub(super) queue_files: Vec<String>,
    /// The streams (`trace-<shard>`, ...) and their segments.
    pub(super) streams: Vec<(String, Segments)>,
    /// The files, with their sizes.
    pub(super) files: Vec<(String, u64)>,
    /// The model's files (`model-<name>`).
    pub(super) model_files: Vec<String>,
    /// Per worker, `Checkpointed::worker_snapshot`; `Checkpointed::main_snapshot`.
    pub(super) snapshots: Vec<Vec<u8>>,
    pub(super) main: Vec<u8>,
    /// Continued violations (`-continue`) recorded before this checkpoint.
    pub(super) continued: Vec<ManifestContinued>,
}

impl Manifest {
    pub(super) fn encode(&self) -> Vec<u8> {
        let mut w = Writer::new();
        w.uvar(VERSION);
        w.uvar(self.number);
        w.usize(self.identity.len());
        for (k, v) in &self.identity {
            w.str(k);
            w.str(v);
        }
        let b = &self.base;
        for x in [
            self.workers as u64,
            self.level as u64,
            b.init_generated,
            b.init_distinct,
            b.generated_after_init,
            self.distinct,
            self.queued,
            b.depth as u64,
        ] {
            w.uvar(x);
        }
        for &c in &b.outdegree.counts {
            w.uvar(c);
        }
        w.u8(self.ordered as u8 | (self.archive as u8) << 1 | (self.edges as u8) << 2);
        w.usize(self.words);
        w.usize(self.shards);
        w.usize(self.fp_sections.len());
        for f in &self.fp_sections {
            w.str(&f.name);
            w.uvar(f.count);
            w.u8(f.joined as u8);
        }
        w.usize(self.queue_files.len());
        for n in &self.queue_files {
            w.str(n);
        }
        w.usize(self.streams.len());
        for (name, segs) in &self.streams {
            w.str(name);
            w.usize(segs.len());
            for (f, n) in segs {
                w.str(f);
                w.uvar(*n);
            }
        }
        w.usize(self.files.len());
        for (name, len) in &self.files {
            w.str(name);
            w.uvar(*len);
        }
        w.usize(self.model_files.len());
        for n in &self.model_files {
            w.str(n);
        }
        w.usize(self.snapshots.len());
        for s in &self.snapshots {
            w.bytes(s);
        }
        w.bytes(&self.main);
        w.usize(b.coverage.len());
        for &c in &b.coverage {
            w.uvar(c);
        }
        w.uvar(u64::from(self.pre_level));
        w.usize(self.continued.len());
        for c in &self.continued {
            w.u8(c.kind.to_tag());
            w.str(&c.name);
            w.uvar(c.at);
            w.uvar(u64::from(c.expand_level));
            w.u8(c.in_init as u8);
            w.uvar(u64::from(c.state_depth));
            w.usize(c.words.len());
            for &word in &c.words {
                w.uvar(word);
            }
            w.uvar(c.fp);
        }
        w.into_bytes()
    }

    pub(super) fn decode(b: &[u8]) -> Result<Manifest, String> {
        let mut r = Reader::new(b);
        let e = |e: tlx_value::ser::DecodeError| format!("corrupt manifest: {e}");
        let version = r.uvar().map_err(e)?;
        if version != VERSION {
            return Err(format!("unsupported checkpoint version {version} (this tlx reads version {VERSION})"));
        }
        let number = r.uvar().map_err(e)?;
        let n = r.count(2).map_err(e)?;
        let mut identity = Vec::with_capacity(n);
        for _ in 0..n {
            let k = r.str().map_err(e)?.to_string();
            identity.push((k, r.str().map_err(e)?.to_string()));
        }
        let mut x = [0u64; 8];
        for v in &mut x {
            *v = r.uvar().map_err(e)?;
        }
        let mut outdegree = [0u64; OUTDEGREE_BUCKETS];
        for c in &mut outdegree {
            *c = r.uvar().map_err(e)?;
        }
        let flags = r.u8().map_err(e)?;
        let words = r.usize().map_err(e)?;
        let shards = r.usize().map_err(e)?;
        let n = r.count(3).map_err(e)?;
        let mut fp_sections = Vec::with_capacity(n);
        for _ in 0..n {
            let name = r.str().map_err(e)?.to_string();
            let count = r.uvar().map_err(e)?;
            fp_sections.push(FpSection { name, count, joined: r.u8().map_err(e)? != 0 });
        }
        let n = r.count(1).map_err(e)?;
        let mut queue_files = Vec::with_capacity(n);
        for _ in 0..n {
            queue_files.push(r.str().map_err(e)?.to_string());
        }
        let n = r.count(2).map_err(e)?;
        let mut streams = Vec::with_capacity(n);
        for _ in 0..n {
            let name = r.str().map_err(e)?.to_string();
            let k = r.count(2).map_err(e)?;
            let mut segs = Vec::with_capacity(k);
            for _ in 0..k {
                let f = r.str().map_err(e)?.to_string();
                segs.push((f, r.uvar().map_err(e)?));
            }
            streams.push((name, segs));
        }
        let n = r.count(2).map_err(e)?;
        let mut files = Vec::with_capacity(n);
        for _ in 0..n {
            let name = r.str().map_err(e)?.to_string();
            files.push((name, r.uvar().map_err(e)?));
        }
        let n = r.count(1).map_err(e)?;
        let mut model_files = Vec::with_capacity(n);
        for _ in 0..n {
            model_files.push(r.str().map_err(e)?.to_string());
        }
        let n = r.count(1).map_err(e)?;
        let mut snapshots = Vec::with_capacity(n);
        for _ in 0..n {
            snapshots.push(r.bytes().map_err(e)?.to_vec());
        }
        let main = r.bytes().map_err(e)?.to_vec();
        let n = r.count(1).map_err(e)?;
        let mut coverage = Vec::with_capacity(n);
        for _ in 0..n {
            coverage.push(r.uvar().map_err(e)?);
        }
        let pre_level = r.uvar().map_err(e)?;
        let small = |v: u64| u32::try_from(v).map_err(|_| "corrupt manifest: a count out of range".to_string());
        let n = r.count(8).map_err(e)?;
        let mut continued = Vec::with_capacity(n);
        for _ in 0..n {
            let tag = r.u8().map_err(e)?;
            let kind = ContinuedKind::from_tag(tag).ok_or_else(|| format!("corrupt manifest: unknown continued violation kind {tag}"))?;
            let name = r.str().map_err(e)?.to_string();
            let at = r.uvar().map_err(e)?;
            let expand_level = small(r.uvar().map_err(e)?)?;
            let in_init = r.u8().map_err(e)? != 0;
            let state_depth = small(r.uvar().map_err(e)?)?;
            let nw = r.count(1).map_err(e)?;
            let mut cwords = Vec::with_capacity(nw);
            for _ in 0..nw {
                cwords.push(r.uvar().map_err(e)?);
            }
            let fp = r.uvar().map_err(e)?;
            continued.push(ManifestContinued { kind, name, at, expand_level, in_init, state_depth, words: cwords, fp });
        }
        r.finish().map_err(e)?;
        Ok(Manifest {
            number,
            identity,
            workers: x[0] as usize,
            shards,
            level: small(x[1])?,
            base: BaseCounters {
                init_generated: x[2],
                init_distinct: x[3],
                generated_after_init: x[4],
                depth: small(x[7])?,
                outdegree: OutdegreeHist { counts: outdegree },
                coverage,
            },
            distinct: x[5],
            queued: x[6],
            ordered: flags & 1 != 0,
            archive: flags & 2 != 0,
            edges: flags & 4 != 0,
            pre_level: small(pre_level)?,
            words,
            fp_sections,
            queue_files,
            streams,
            files,
            model_files,
            snapshots,
            main,
            continued,
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn manifest(continued: Vec<ManifestContinued>) -> Manifest {
        Manifest {
            number: 7,
            identity: vec![("Model.tla".into(), "hash".into())],
            workers: 2,
            shards: 3,
            level: 4,
            base: BaseCounters {
                init_generated: 1,
                init_distinct: 1,
                generated_after_init: 9,
                depth: 4,
                outdegree: OutdegreeHist::new(),
                coverage: vec![2, 3],
            },
            distinct: 10,
            queued: 5,
            ordered: true,
            archive: true,
            edges: false,
            pre_level: 2,
            words: 8,
            fp_sections: vec![FpSection { name: "fp-0".into(), count: 10, joined: false }],
            queue_files: vec!["queue-0".into()],
            streams: vec![("trace-0".into(), vec![("trace-0-0".into(), 3)])],
            files: vec![("MANIFEST".into(), 100)],
            model_files: vec!["model-state".into()],
            snapshots: vec![vec![1, 2, 3]],
            main: vec![4, 5],
            continued,
        }
    }

    fn continued(kind: ContinuedKind, name: &str) -> ManifestContinued {
        ManifestContinued {
            kind,
            name: name.into(),
            at: 12,
            expand_level: 3,
            in_init: false,
            state_depth: 4,
            words: vec![1, 2],
            fp: 0xFEED,
        }
    }

    /// Both continued-violation kinds keep their wire tags, and the manifest
    /// round-trips around them.
    #[test]
    fn continued_kinds_round_trip_their_wire_tags() {
        for (outcome, tag) in [
            (Outcome::InvariantViolated("Inv".into()), CONTINUED_INVARIANT),
            (Outcome::ActionPropertyViolated("Prop".into()), CONTINUED_ACTION_PROP),
        ] {
            let (kind, name) = ManifestContinued::from_outcome(&outcome).expect("a continued violation");
            assert_eq!(kind.to_tag(), tag);
            let c = continued(kind, name);
            assert_eq!(c.outcome(), outcome);
            let m = manifest(vec![c]);
            let encoded = m.encode();
            let decoded = Manifest::decode(&encoded).expect("decodes");
            assert_eq!(decoded.continued.len(), 1);
            let c = &decoded.continued[0];
            assert_eq!(c.kind, kind);
            assert_eq!(c.outcome(), outcome);
            assert_eq!((c.at, c.expand_level, c.in_init, c.state_depth, c.fp), (12, 3, false, 4, 0xFEED));
            assert_eq!(c.words, vec![1, 2]);
            assert_eq!((decoded.number, decoded.workers), (7, 2));
            assert_eq!((decoded.level, decoded.distinct, decoded.queued), (4, 10, 5));
            assert_eq!(decoded.words, 8);
            assert!(decoded.ordered && decoded.archive && !decoded.edges);
            assert_eq!(decoded.pre_level, 2);
            assert_eq!(decoded.base.generated_after_init, 9);
            assert_eq!(decoded.base.coverage, vec![2, 3]);
        }
    }

    /// Unknown kind tags are refused: the manifest format is a checked wire
    /// contract (`CODE-21`), not a permissive one.
    #[test]
    fn continued_kind_rejects_unknown_tags() {
        assert_eq!(ContinuedKind::from_tag(2), None);
        assert_eq!(ContinuedKind::from_tag(0xFF), None);

        let encoded = manifest(vec![continued(ContinuedKind::Invariant, "CONTINUED-MARK")]).encode();
        // `w.str` writes the one-byte length and then the bytes; the kind is
        // the single byte before it.
        let name = encoded.windows(14).position(|w| w == b"CONTINUED-MARK").expect("the name is in the encoded manifest");
        assert_eq!(encoded[name - 1], 14, "a one-byte string length");
        assert_eq!(encoded[name - 2], CONTINUED_INVARIANT);
        for (tag, text) in [(2u8, "kind 2"), (0xFF, "kind 255")] {
            let mut corrupt = encoded.clone();
            corrupt[name - 2] = tag;
            let err = match Manifest::decode(&corrupt) {
                Ok(_) => panic!("an unknown kind tag was accepted"),
                Err(e) => e,
            };
            assert!(err.contains(text), "{err}");
        }
    }
}
