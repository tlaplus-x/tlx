//! Prefix-shared state-predicate check trie and startup resource budget for
//! TLC-compatible tableau consistency checking (`TBGraphNode.isConsistent`).

use tlx_base::hash::FxMap;

/// Sentinel for absent trie node IDs.
pub(super) const NO_NODE: u32 = u32::MAX;

/// An atom index that is never set: the literal of `FALSE` in `Automaton`.
const NEVER: u32 = u32::MAX;

/// Maximum nodes permitted in a [`StateCheckTrie`] (~16 MiB at 16 B/node)
/// before rejecting the formula cleanly instead of stripping guards (`CODE-15`).
pub(super) const MAX_CHECK_TRIE_NODES: usize = 1_000_000;

/// Maximum recursive closure calls permitted during startup check-trie
/// extraction for one property (`CODE-15`).
const MAX_CHECK_STEPS: usize = 1_000_000;

/// Maximum particles materialized within a single `particle_closure_factored`
/// call before rejecting an irreducible formula cleanly (`CODE-15`).
const MAX_CHECK_CLOSURE_PARS: usize = 262_144;

/// Maximum distinct successor `imps` seeds explored during startup check-trie
/// extraction for one property (`CODE-15`).
const MAX_CHECK_IMPS: usize = 262_144;

/// Maximum cumulative bytes of particle/BFS working storage (`ParSet` clones,
/// arena tables, `imps` seeds, and deduplication sets) allocated within one
/// tableau row's check extraction before returning [`LiveLimitError`] (`CODE-15`).
pub(super) const MAX_CHECK_ROW_BYTES: usize = 64 * 1024 * 1024;

/// Maximum cumulative retained bytes of tableau-extracted `check_action`
/// expressions (including deduplication set storage) across the whole schedule
/// before returning [`LiveLimitError`] (`CODE-15`).
pub(super) const MAX_CHECK_ACTION_BYTES: usize = 16 * 1024 * 1024;

/// Startup resource budget for check-trie extraction (`CODE-15`).
///
/// Charges storage *before* allocating or cloning particles so wide irreducible
/// formulas return [`LiveLimitError`] cleanly without exhausting memory.
#[derive(Clone, Copy, Debug)]
pub(crate) struct CheckBudget {
    pub(super) steps_left: usize,
    pub(super) row_bytes_left: usize,
    pub(super) max_closure_pars: usize,
    pub(super) max_imps: usize,
}

impl Default for CheckBudget {
    fn default() -> Self {
        Self {
            steps_left: MAX_CHECK_STEPS,
            row_bytes_left: MAX_CHECK_ROW_BYTES,
            max_closure_pars: MAX_CHECK_CLOSURE_PARS,
            max_imps: MAX_CHECK_IMPS,
        }
    }
}

impl CheckBudget {
    pub(crate) fn with_step_limit(steps_left: usize) -> Self {
        Self { steps_left, ..Self::default() }
    }

    #[inline]
    pub(crate) fn steps_left(&self) -> usize {
        self.steps_left
    }

    #[inline]
    pub(crate) fn charge_steps(&mut self, steps: usize) -> Result<(), LiveLimitError> {
        if steps > self.steps_left {
            self.steps_left = 0;
            return Err(LiveLimitError);
        }
        self.steps_left -= steps;
        Ok(())
    }

    #[cfg(test)]
    pub(super) fn with_limits(steps_left: usize, row_bytes_left: usize) -> Self {
        Self { steps_left, row_bytes_left, ..Self::default() }
    }

    /// Reset the per-row working-memory allowance once a previous row's arena,
    /// BFS queue, and particles have been dropped; `steps_left` stays cumulative
    /// across all rows of the property.
    pub(super) fn reset_row_bytes(&mut self, limit: usize) {
        self.row_bytes_left = limit;
    }

    #[inline]
    pub(super) fn step(&mut self) -> Result<(), LiveLimitError> {
        if self.steps_left == 0 {
            return Err(LiveLimitError);
        }
        self.steps_left -= 1;
        Ok(())
    }

    #[inline]
    pub(super) fn charge_bytes(&mut self, bytes: usize) -> Result<(), LiveLimitError> {
        if bytes > self.row_bytes_left {
            self.row_bytes_left = 0;
            return Err(LiveLimitError);
        }
        self.row_bytes_left -= bytes;
        Ok(())
    }
}

/// Error returned when a temporal formula's tableau check schedule exceeds the
/// bounded startup memory or work limit.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LiveLimitError;

impl std::fmt::Display for LiveLimitError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str("TLC cannot handle the temporal formula because its tableau exceeds the maximum supported size.")
    }
}

impl std::error::Error for LiveLimitError {}

/// One literal edge in a prefix-shared [`StateCheckTrie`], stored in compact
/// left-child / right-sibling (LCRS) form (16 B/node, zero per-node heap `Vec`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct StateCheckNode {
    atom: u32,
    positive: bool,
    first_child: u32,
    next_sibling: u32,
}

/// Prefix-shared forest of ordered `(atom, positive)` state-predicate checks
/// equivalent under per-state memoization to evaluating every reachable
/// `TBGraphNode.isConsistent` left-to-right.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct StateCheckTrie {
    first_root: u32,
    nodes: Vec<StateCheckNode>,
}

impl Default for StateCheckTrie {
    fn default() -> Self {
        Self { first_root: NO_NODE, nodes: Vec::new() }
    }
}

impl StateCheckTrie {
    /// Whether the trie contains no state-predicate checks.
    pub fn is_empty(&self) -> bool {
        self.nodes.is_empty()
    }

    /// Number of literal nodes stored in the trie.
    pub fn len(&self) -> usize {
        self.nodes.len()
    }

    /// Build a prefix-shared check trie from ordered `(atom, positive)` paths,
    /// stopping each path before any `u32::MAX` (`FALSE`) sentinel.
    pub fn from_particles<I, P>(particles: I) -> Self
    where
        I: IntoIterator<Item = P>,
        P: IntoIterator<Item = (u32, bool)>,
    {
        let mut builder = TrieBuilder::with_limit(usize::MAX);
        for particle in particles {
            let mut parent = NO_NODE;
            for (atom, positive) in particle {
                if atom == NEVER {
                    break;
                }
                parent = builder.insert_edge(parent, atom, positive).expect("unbounded trie");
            }
        }
        builder.finish()
    }

    /// Evaluate the check trie depth-first in insertion order, short-circuiting
    /// each subtree on the first literal mismatch (`check_lit(atom, positive) == Ok(false)`).
    ///
    /// Uses an explicit sibling stack that only pushes when descending into a
    /// node that also has a `next_sibling`, so long chains and single-level fans
    /// allocate zero heap memory and never overflow the call stack.
    pub fn eval<E>(&self, mut check_lit: impl FnMut(u32, bool) -> Result<bool, E>) -> Result<(), E> {
        let mut cur = self.first_root;
        if cur == NO_NODE {
            return Ok(());
        }
        let mut stack: Vec<u32> = Vec::new();
        loop {
            let node = self.nodes[cur as usize];
            let next = if check_lit(node.atom, node.positive)? && node.first_child != NO_NODE {
                if node.next_sibling != NO_NODE {
                    stack.push(node.next_sibling);
                }
                node.first_child
            } else if node.next_sibling != NO_NODE {
                node.next_sibling
            } else if let Some(sib) = stack.pop() {
                sib
            } else {
                return Ok(());
            };
            cur = next;
        }
    }

    /// Remap every state-atom index in place via a bijective `map`.
    pub fn remap_atoms(&mut self, map: &[u32]) {
        for node in &mut self.nodes {
            node.atom = map[node.atom as usize];
        }
    }

    /// Append every state-atom index referenced by this trie to `out`.
    pub fn collect_atoms(&self, out: &mut Vec<u32>) {
        out.extend(self.nodes.iter().map(|n| n.atom));
    }

    /// Whether every stored state-atom index is strictly less than `limit`.
    pub fn all_atoms_lt(&self, limit: usize) -> bool {
        self.nodes.iter().all(|n| (n.atom as usize) < limit)
    }
}

/// Incremental builder for [`StateCheckTrie`] with `O(1)` prefix sharing via
/// canonical structural `(parent, atom, positive)` edge keys (`CODE-13`).
pub(super) struct TrieBuilder {
    trie: StateCheckTrie,
    last_root: u32,
    last_child: Vec<u32>,
    edges: FxMap<(u32, u32, bool), u32>,
    max_nodes: usize,
}

impl TrieBuilder {
    pub(super) fn new() -> Self {
        Self::with_limit(MAX_CHECK_TRIE_NODES)
    }

    pub(super) fn with_limit(max_nodes: usize) -> Self {
        Self { trie: StateCheckTrie::default(), last_root: NO_NODE, last_child: Vec::new(), edges: FxMap::default(), max_nodes }
    }

    pub(super) fn insert_edge(&mut self, parent: u32, atom: u32, positive: bool) -> Result<u32, LiveLimitError> {
        if let Some(&existing) = self.edges.get(&(parent, atom, positive)) {
            return Ok(existing);
        }
        if self.trie.nodes.len() >= self.max_nodes {
            return Err(LiveLimitError);
        }
        let id = self.trie.nodes.len() as u32;
        self.trie.nodes.push(StateCheckNode { atom, positive, first_child: NO_NODE, next_sibling: NO_NODE });
        self.last_child.push(NO_NODE);
        if parent == NO_NODE {
            if self.trie.first_root == NO_NODE {
                self.trie.first_root = id;
            } else {
                self.trie.nodes[self.last_root as usize].next_sibling = id;
            }
            self.last_root = id;
        } else {
            let p = parent as usize;
            if self.trie.nodes[p].first_child == NO_NODE {
                self.trie.nodes[p].first_child = id;
            } else {
                let prev = self.last_child[p] as usize;
                self.trie.nodes[prev].next_sibling = id;
            }
            self.last_child[p] = id;
        }
        self.edges.insert((parent, atom, positive), id);
        Ok(id)
    }

    pub(super) fn insert_path_under(&mut self, mut parent: u32, lits: &[(u32, bool)]) -> Result<u32, LiveLimitError> {
        for &(atom, pos) in lits {
            parent = self.insert_edge(parent, atom, pos)?;
        }
        Ok(parent)
    }

    pub(super) fn finish(self) -> StateCheckTrie {
        self.trie
    }

    pub(super) fn len(&self) -> usize {
        self.trie.nodes.len()
    }
}

/// Per-state or per-step memoization of evaluated atom booleans, stored inline
/// as two `u64` bitmasks for `<= 64` atoms (zero heap allocation) and spilling
/// to a `Vec<Option<bool>>` for larger atom tables.
#[derive(Clone, Debug)]
pub enum AtomMemo {
    Inline { known: u64, value: u64 },
    Heap(Vec<Option<bool>>),
}

impl Default for AtomMemo {
    fn default() -> Self {
        Self::Inline { known: 0, value: 0 }
    }
}

impl AtomMemo {
    /// Allocate a memo sized for `n` atoms without heap allocation when `n <= 64`.
    pub fn new(n: usize) -> Self {
        if n <= 64 {
            Self::Inline { known: 0, value: 0 }
        } else {
            Self::Heap(vec![None; n])
        }
    }

    /// Ensure this memo can store indices `0..n` while retaining already-cached
    /// entries.
    #[inline]
    pub fn ensure(&mut self, n: usize) {
        if n <= 64 {
            return;
        }
        match self {
            Self::Inline { known, value } => {
                let (k, v) = (*known, *value);
                let mut vec = vec![None; n];
                for (i, slot) in vec.iter_mut().enumerate().take(64) {
                    if (k >> i) & 1 != 0 {
                        *slot = Some((v >> i) & 1 != 0);
                    }
                }
                *self = Self::Heap(vec);
            }
            Self::Heap(v) => {
                if v.len() < n {
                    v.resize(n, None);
                }
            }
        }
    }

    /// Clear all cached entries while retaining any existing heap buffer.
    #[inline]
    pub fn clear(&mut self) {
        match self {
            Self::Inline { known, value } => {
                *known = 0;
                *value = 0;
            }
            Self::Heap(v) => v.fill(None),
        }
    }

    #[inline]
    pub fn get(&self, i: usize) -> Option<bool> {
        match self {
            Self::Inline { known, value } => (i < 64 && (known >> i) & 1 != 0).then(|| (value >> i) & 1 != 0),
            Self::Heap(v) => v.get(i).copied().flatten(),
        }
    }

    #[inline]
    pub fn set(&mut self, i: usize, b: bool) {
        if i >= 64 {
            self.ensure(i + 1);
        }
        match self {
            Self::Inline { known, value } => {
                let bit = 1u64 << i;
                *known |= bit;
                if b {
                    *value |= bit;
                } else {
                    *value &= !bit;
                }
            }
            Self::Heap(v) => {
                if i >= v.len() {
                    v.resize(i + 1, None);
                }
                v[i] = Some(b);
            }
        }
    }

    /// Pack the cached true bits for atoms `0..n` into `n.div_ceil(64)` `u64`
    /// words (unreached atoms remain 0).
    #[inline]
    pub fn to_bits(&self, n: usize) -> Vec<u64> {
        if n == 0 {
            return Vec::new();
        }
        match self {
            Self::Inline { value, .. } => {
                if n <= 64 {
                    vec![*value]
                } else {
                    let mut out = vec![0u64; n.div_ceil(64)];
                    out[0] = *value;
                    out
                }
            }
            Self::Heap(v) => {
                let mut out = vec![0u64; n.div_ceil(64)];
                for (i, &b) in v.iter().take(n).enumerate() {
                    if b == Some(true) {
                        out[i / 64] |= 1 << (i % 64);
                    }
                }
                out
            }
        }
    }
}
