//! Disjoint-set union-find over dense indices `0..n` with path halving.

/// Disjoint-set (union-find) forest over indices `0..n`.
///
/// Uses iterative path halving in [`Self::find`] for near-constant amortized
/// complexity with no recursion or auxiliary rank table.
#[derive(Clone, Debug)]
pub struct DisjointSets {
    parent: Vec<usize>,
}

impl DisjointSets {
    /// Create `n` singleton sets `{0}, {1}, ..., {n - 1}`.
    pub fn new(n: usize) -> Self {
        Self { parent: (0..n).collect() }
    }

    /// Number of elements tracked by this structure.
    #[inline]
    pub fn len(&self) -> usize {
        self.parent.len()
    }

    /// Whether this structure tracks zero elements.
    #[inline]
    pub fn is_empty(&self) -> bool {
        self.parent.is_empty()
    }

    /// Return the canonical representative of `x`'s set, compressing the path
    /// via path halving.
    #[inline]
    pub fn find(&mut self, mut x: usize) -> usize {
        while self.parent[x] != x {
            self.parent[x] = self.parent[self.parent[x]];
            x = self.parent[x];
        }
        x
    }

    /// Merge the sets containing `a` and `b`.
    ///
    /// Returns `true` if `a` and `b` were in different sets before merging.
    #[inline]
    pub fn union(&mut self, a: usize, b: usize) -> bool {
        let ra = self.find(a);
        let rb = self.find(b);
        if ra == rb {
            return false;
        }
        self.parent[rb] = ra;
        true
    }

    /// Whether `a` and `b` currently belong to the same set.
    #[inline]
    pub fn connected(&mut self, a: usize, b: usize) -> bool {
        self.find(a) == self.find(b)
    }
}

#[cfg(test)]
mod tests {
    use super::DisjointSets;

    #[test]
    fn empty_and_singletons() {
        let empty = DisjointSets::new(0);
        assert!(empty.is_empty());
        assert_eq!(empty.len(), 0);

        let mut ds = DisjointSets::new(4);
        assert!(!ds.is_empty());
        assert_eq!(ds.len(), 4);
        for i in 0..4 {
            assert_eq!(ds.find(i), i);
            for j in 0..4 {
                assert_eq!(ds.connected(i, j), i == j);
            }
        }
    }

    #[test]
    fn union_idempotence_and_components() {
        let mut ds = DisjointSets::new(6);
        assert!(ds.union(0, 1));
        assert!(!ds.union(0, 1));
        assert!(!ds.union(1, 0));
        assert!(ds.union(1, 2));
        assert!(ds.union(3, 4));

        assert!(ds.connected(0, 2));
        assert!(ds.connected(3, 4));
        assert!(!ds.connected(0, 3));
        assert!(!ds.connected(0, 5));
        assert!(!ds.connected(4, 5));

        assert!(ds.union(2, 4));
        for x in 0..5 {
            assert!(ds.connected(0, x));
            assert!(!ds.connected(x, 5));
        }
    }

    #[test]
    fn path_halving_collapses_deep_chain() {
        let n = 64;
        let mut ds = DisjointSets::new(n);
        for i in 0..(n - 1) {
            assert!(ds.union(i + 1, i));
        }
        let root = ds.find(0);
        assert_eq!(root, n - 1);
        for i in 0..n {
            assert_eq!(ds.find(i), root);
        }
    }
}
