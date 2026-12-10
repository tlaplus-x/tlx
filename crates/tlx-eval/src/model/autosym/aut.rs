//! Colored constant-hypergraph automorphism solver (`Aut(C)`).
//!
//! Over the disjoint union of breaker-free `ModelValue`/`Str` scalarset sorts
//! `U = S_1 \sqcup ... \sqcup S_m` (`|U| <= MAX_UNIVERSE`), computes the exact
//! sort-preserving stabilizer subgroup
//! `G = { pi in prod_i Sym(S_i) | forall A in Atoms, pi(A) = A }`
//! via paired color refinement over [`tlx_base::partition::Partition`] and
//! orbit-stabilizer backtracking, then decomposes `G` into independent
//! generator-support components.

use std::collections::{BTreeSet, HashMap, HashSet, VecDeque};

use tlx_base::partition::{FactorLayout, Partition, RefineOutcome};
use tlx_value::{order, LazySet, ScalarsetLayout, Sym, SymAtom, Value};

use super::analyze::Atom;
use super::Candidate;

/// Maximum number of vertices in a coupled constant-hypergraph component.
pub const MAX_UNIVERSE: usize = 24;

/// Maximum explicit subgroup order per component (`|G_c| <= 720`).
pub const MAX_SUBGROUP_ORDER: u128 = 720;

/// Maximum backtracking search nodes per connected sort-atom component.
const MAX_AUT_NODES: usize = 10_000;

/// Maximum nesting depth when computing structural color signatures.
const MAX_SIG_DEPTH: usize = 8;

/// Maximum container elements expanded into a structural color signature.
const MAX_SIG_ELEMS: usize = 128;

/// One independent non-trivial constant-stabilizing subgroup component deduced
/// by `Aut(C)` (either coupled across `>= 2` sorts or a non-full single-sort
/// subgroup such as a cyclic or dihedral ring automorphism group).
#[derive(Clone, Debug)]
pub struct SubgroupResult {
    /// Candidate names participating in this component, in cfg order.
    pub candidates: Vec<String>,
    /// Disjoint moved sorts (each homogeneous `ModelValue`, `Str`, or `Int`,
    /// sorted in TLC order, length `>= 2`).
    pub sorts: Vec<Vec<SymAtom>>,
    /// Backing 0-ary `DefId` for each sort when it came verbatim from a
    /// module-defined `Int` candidate (`None` otherwise), aligned with `sorts`.
    pub sort_def_ids: Vec<Option<tlx_sema::hir::DefId>>,
    /// Generating permutations of this component (each a non-identity bijection
    /// preserving every sort and fixing every read constant atom).
    pub gens: Vec<HashMap<SymAtom, Value>>,
    /// Exact order `|G_c|` of this subgroup component.
    pub order: u128,
}

impl SubgroupResult {
    /// Human-readable TLA+-style label for reports and optimization lines.
    pub fn group_text(&self) -> String {
        format!("Aut({}; order {})", self.candidates.join(", "), self.order)
    }

    /// Typed `SymGroup` list matching `self.sorts`.
    pub fn sym_groups(&self) -> Option<Vec<tlx_sema::optimize::SymGroup>> {
        self.sorts.iter().map(|keys| super::sym_group_from_atoms(keys)).collect()
    }

    /// Typed `SymGroup` list matching `self.sorts`, attaching `source_def` for
    /// module-defined `Int` sorts.
    pub(super) fn sym_groups_with_interp(&self, ip: &crate::interp::Interp) -> Option<Vec<tlx_sema::optimize::SymGroup>> {
        self.sorts
            .iter()
            .zip(&self.sort_def_ids)
            .map(|(keys, def_id)| {
                let mut g = super::sym_group_from_atoms(keys)?;
                if g.kind == tlx_sema::optimize::SymGroupKind::Int {
                    if let Some(d) = def_id {
                        g.source_def = Some(ip.prog.defs[d.idx()].name.to_string());
                    }
                }
                Some(g)
            })
            .collect()
    }

    /// Convert `self.gens` into per-sort index permutations `perm[g][k] = img`
    /// aligned with `self.sorts`.
    pub fn index_generators(&self) -> Option<Vec<Vec<Vec<usize>>>> {
        let mut out = Vec::with_capacity(self.gens.len());
        for p in &self.gens {
            let mut per_sort = Vec::with_capacity(self.sorts.len());
            for sort in &self.sorts {
                let mut map = Vec::with_capacity(sort.len());
                for &atom in sort {
                    let img = match p.get(&atom) {
                        Some(v) => SymAtom::from_any_value(v)?,
                        None => atom,
                    };
                    let idx = sort.binary_search(&img).ok()?;
                    map.push(idx);
                }
                per_sort.push(map);
            }
            out.push(per_sort);
        }
        Some(out)
    }
}

/// Factor layout over one connected sort-atom component.
struct AutLayout {
    sorts: Vec<Vec<SymAtom>>,
    ranges: Vec<(usize, usize)>,
    total: usize,
    lookup: HashMap<SymAtom, (usize, usize)>,
}

impl AutLayout {
    fn new(sorts: Vec<Vec<SymAtom>>) -> Self {
        let mut ranges = Vec::with_capacity(sorts.len());
        let mut lookup = HashMap::new();
        let mut off = 0usize;
        for (g, sort) in sorts.iter().enumerate() {
            ranges.push((off, sort.len()));
            for (k, &atom) in sort.iter().enumerate() {
                lookup.insert(atom, (g, k));
            }
            off += sort.len();
        }
        Self { sorts, ranges, total: off, lookup }
    }

    fn atom_at(&self, g: usize, k: usize) -> SymAtom {
        self.sorts[g][k]
    }

    fn flat_of(&self, atom: SymAtom) -> Option<usize> {
        let &(g, k) = self.lookup.get(&atom)?;
        Some(self.ranges[g].0 + k)
    }

    fn img_to_perm(&self, img: &[u16]) -> HashMap<SymAtom, Value> {
        let mut perm = HashMap::new();
        for (g, sort) in self.sorts.iter().enumerate() {
            let (off, _) = self.ranges[g];
            for (k, &atom) in sort.iter().enumerate() {
                let t = img[off + k] as usize;
                if t != k {
                    perm.insert(atom, sort[t].to_value());
                }
            }
        }
        perm
    }
}

impl FactorLayout for AutLayout {
    fn total_keys(&self) -> usize {
        self.total
    }

    fn num_factors(&self) -> usize {
        self.ranges.len()
    }

    fn factor_range(&self, g: usize) -> (usize, usize) {
        self.ranges[g]
    }
}

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
enum AtomSortKind {
    Str,
    Model(Option<char>),
    Int,
}

fn sort_kind(atom: SymAtom) -> AtomSortKind {
    match atom {
        SymAtom::Str(_) => AtomSortKind::Str,
        SymAtom::Model(sym) => AtomSortKind::Model(sym.model_value_type()),
        SymAtom::Int(_) => AtomSortKind::Int,
    }
}

/// Deduce independent coupled multi-sort and non-full single-sort (e.g. cyclic
/// and dihedral ring) constant-stabilizing subgroup components over the
/// breaker-free, state-used candidates not already proven full-symmetric.
///
/// `non_full_cands` lists `(cfg_index, candidate)` for candidates that passed
/// breaker screening, are used in states, and did NOT get `full()` from
/// single-set transposition screening. `excluded_atoms` contains every atom
/// belonging to a `Declared`, `Rejected`, or already-`full()` candidate so
/// deduced subgroups are strictly disjoint from them.
pub(super) fn deduce_subgroups(
    non_full_cands: &[(usize, &Candidate)],
    excluded_atoms: &HashSet<SymAtom>,
    atoms: &[Atom],
) -> Vec<SubgroupResult> {
    if non_full_cands.is_empty() {
        return Vec::new();
    }

    // Build minimal Venn sorts: group eligible atoms by `(sort_kind, containing_candidates)`.
    let mut atom_cands: HashMap<SymAtom, Vec<usize>> = HashMap::new();
    for &(cand_idx, cand) in non_full_cands {
        for v in &cand.elems {
            let Some(atom) = SymAtom::from_any_value(v) else { continue };
            if excluded_atoms.contains(&atom) {
                continue;
            }
            atom_cands.entry(atom).or_default().push(cand_idx);
        }
    }

    let mut cell_map: HashMap<(AtomSortKind, Vec<usize>), Vec<SymAtom>> = HashMap::new();
    for (atom, mut cands) in atom_cands {
        cands.sort_unstable();
        cands.dedup();
        cell_map.entry((sort_kind(atom), cands)).or_default().push(atom);
    }

    // Keep only cells with >= 2 elements (size-1 cells are fixed by every sort-preserving perm).
    let mut cells: Vec<(Vec<usize>, Vec<SymAtom>)> = cell_map
        .into_iter()
        .filter_map(|((_, cands), mut elems)| {
            if elems.len() < 2 {
                return None;
            }
            elems.sort_unstable();
            Some((cands, elems))
        })
        .collect();
    if cells.is_empty() {
        return Vec::new();
    }
    cells.sort_by(|a, b| a.0.cmp(&b.0).then_with(|| a.1.cmp(&b.1)));

    // Map each atom in `U` to its cell index.
    let mut atom_to_cell: HashMap<SymAtom, usize> = HashMap::new();
    for (ci, (_, elems)) in cells.iter().enumerate() {
        for &atom in elems {
            atom_to_cell.insert(atom, ci);
        }
    }

    // Connect cells that co-occur in the same read constant atom; also mark any
    // cell touched by an opaque (lazy/custom) atom as untractable.
    let num_cells = cells.len();
    let mut parent: Vec<usize> = (0..num_cells).collect();
    fn find(p: &mut [usize], mut x: usize) -> usize {
        while p[x] != x {
            p[x] = p[p[x]];
            x = p[x];
        }
        x
    }
    let mut blocked_cell = vec![false; num_cells];
    let mut cell_atoms: Vec<Vec<usize>> = vec![Vec::new(); num_cells];
    for (ai, at) in atoms.iter().enumerate() {
        if value_is_opaque(&at.value) {
            // An opaque lazy/custom atom could depend asymmetrically on any sort
            // (even sorts not syntactically visible alongside it); fail closed
            // unconditionally across all components.
            return Vec::new();
        }
        let mut touched = BTreeSet::new();
        let field_collision = collect_touched_cells(&at.value, &at.layout, &atom_to_cell, &mut touched);
        if field_collision {
            for &ci in &touched {
                blocked_cell[ci] = true;
            }
        }
        let touched_vec: Vec<usize> = touched.into_iter().collect();
        if let Some(&first) = touched_vec.first() {
            for &ci in &touched_vec {
                cell_atoms[ci].push(ai);
                let (ra, rb) = (find(&mut parent, first), find(&mut parent, ci));
                parent[ra] = rb;
            }
        }
    }

    // Group cells into connected sort-atom components.
    let mut comp_cells: HashMap<usize, Vec<usize>> = HashMap::new();
    for ci in 0..num_cells {
        comp_cells.entry(find(&mut parent, ci)).or_default().push(ci);
    }
    let mut components: Vec<Vec<usize>> = comp_cells.into_values().collect();
    components.sort_by_key(|cs| cs[0]);

    let cand_by_idx: HashMap<usize, &Candidate> = non_full_cands.iter().copied().collect();
    let mut results = Vec::new();

    for comp in components {
        if comp.iter().any(|&ci| blocked_cell[ci]) {
            continue;
        }
        let universe_size: usize = comp.iter().map(|&ci| cells[ci].1.len()).sum();
        if !(2..=MAX_UNIVERSE).contains(&universe_size) {
            continue;
        }
        let mut comp_atom_ids: BTreeSet<usize> = BTreeSet::new();
        for &ci in &comp {
            comp_atom_ids.extend(&cell_atoms[ci]);
        }
        let comp_atoms: Vec<(&Value, &ScalarsetLayout)> = comp_atom_ids.iter().map(|&ai| (&atoms[ai].value, &atoms[ai].layout)).collect();
        let sorts: Vec<Vec<SymAtom>> = comp.iter().map(|&ci| cells[ci].1.clone()).collect();
        let layout = AutLayout::new(sorts);
        let Some((gens, total_order)) = solve_component(&layout, &comp_atoms) else {
            continue;
        };
        if total_order < 2 || gens.is_empty() {
            continue;
        }

        // Decompose `gens` into independent support-connected factors.
        let factors = decompose_generator_factors(&layout, &gens, total_order);
        for (factor_gens, factor_order) in factors {
            if !(2..=MAX_SUBGROUP_ORDER).contains(&factor_order) || factor_gens.is_empty() {
                continue;
            }
            // Collect moved atoms grouped by original sort.
            let mut moved_by_sort: Vec<Vec<SymAtom>> = vec![Vec::new(); layout.sorts.len()];
            for p in &factor_gens {
                for &atom in p.keys() {
                    if let Some(&(g, _)) = layout.lookup.get(&atom) {
                        moved_by_sort[g].push(atom);
                    }
                }
            }
            let mut moved_sorts: Vec<Vec<SymAtom>> = Vec::new();
            let mut sort_def_ids: Vec<Option<tlx_sema::hir::DefId>> = Vec::new();
            let mut cand_indices: BTreeSet<usize> = BTreeSet::new();
            for (g, mut ms) in moved_by_sort.into_iter().enumerate() {
                if ms.is_empty() {
                    continue;
                }
                ms.sort_unstable();
                ms.dedup();
                if ms.len() < 2 {
                    continue;
                }
                let ci = comp[g];
                cand_indices.extend(&cells[ci].0);
                let def_id = if let [cidx] = cells[ci].0.as_slice() {
                    cand_by_idx.get(cidx).filter(|c| c.elems.len() == ms.len()).and_then(|c| c.def_id)
                } else {
                    None
                };
                moved_sorts.push(ms);
                sort_def_ids.push(def_id);
            }
            if moved_sorts.is_empty() {
                continue;
            }
            // Skip single-sort full symmetric factors (already handled by `classes()`).
            if moved_sorts.len() == 1 && factor_order == factorial(moved_sorts[0].len()) {
                continue;
            }
            let candidates: Vec<String> = cand_indices.iter().filter_map(|idx| cand_by_idx.get(idx).map(|c| c.name.clone())).collect();
            results.push(SubgroupResult { candidates, sorts: moved_sorts, sort_def_ids, gens: factor_gens, order: factor_order });
        }
    }

    results
}

fn factorial(n: usize) -> u128 {
    (1..=n as u128).fold(1u128, |a, k| a.saturating_mul(k))
}

fn value_is_opaque(v: &Value) -> bool {
    match v {
        Value::LazyFcn(_) => true,
        Value::LazySet(l) => match &**l {
            LazySet::Custom(_) => true,
            LazySet::Enum(es) | LazySet::Product(es) => es.iter().any(value_is_opaque),
            LazySet::Subset(x) | LazySet::KSubset(_, x) | LazySet::Seq(x) | LazySet::Union(x) => value_is_opaque(x),
            LazySet::FcnSet(x, y) | LazySet::Cup(x, y) | LazySet::Cap(x, y) | LazySet::Diff(x, y) => {
                value_is_opaque(x) || value_is_opaque(y)
            }
            LazySet::RecordSet(fs) => fs.iter().any(|(_, x)| value_is_opaque(x)),
            LazySet::Nat | LazySet::Int | LazySet::StringSet | LazySet::Any => false,
        },
        Value::Set(es) | Value::Tuple(es) => es.iter().any(value_is_opaque),
        Value::Record(fs) => fs.iter().any(|(_, x)| value_is_opaque(x)),
        Value::Fcn(ps, _) => ps.iter().any(|(k, x)| value_is_opaque(k) || value_is_opaque(x)),
        Value::Bool(_) | Value::Int(_) | Value::Str(_) | Value::ModelValue(_) | Value::Interval(..) => false,
    }
}

/// Collect all cell indices whose atoms appear in `v` (respecting `layout` for `Value::Int`).
/// Returns `true` if `v` contains an opaque lazy value or colliding record field name.
fn collect_touched_cells(v: &Value, layout: &ScalarsetLayout, atom_to_cell: &HashMap<SymAtom, usize>, out: &mut BTreeSet<usize>) -> bool {
    match v {
        Value::ModelValue(m) => {
            if let Some(&ci) = atom_to_cell.get(&SymAtom::Model(*m)) {
                out.insert(ci);
            }
            false
        }
        Value::Str(s) => {
            if let Some(&ci) = atom_to_cell.get(&SymAtom::Str(*s)) {
                out.insert(ci);
            }
            false
        }
        Value::Int(n) => {
            if matches!(layout, ScalarsetLayout::IntKey) {
                if let Ok(k) = i32::try_from(*n) {
                    if let Some(&ci) = atom_to_cell.get(&SymAtom::Int(k)) {
                        out.insert(ci);
                    }
                }
            }
            false
        }
        Value::Bool(_) | Value::Interval(..) => false,
        Value::Set(es) => {
            let elem = layout.set_elem();
            es.iter().fold(false, |acc, e| acc | collect_touched_cells(e, elem, atom_to_cell, out))
        }
        Value::Tuple(es) => {
            if let Some(rng_l) = layout.tuple_int_key_range() {
                es.iter().enumerate().fold(false, |acc, (i, e)| {
                    let key_hit = i32::try_from(i + 1).ok().and_then(|k| atom_to_cell.get(&SymAtom::Int(k)).copied());
                    if let Some(ci) = key_hit {
                        out.insert(ci);
                    }
                    acc | key_hit.is_some() | collect_touched_cells(e, rng_l, atom_to_cell, out)
                })
            } else {
                es.iter()
                    .enumerate()
                    .fold(false, |acc, (i, e)| acc | collect_touched_cells(e, layout.tuple_elem(i, es.len()), atom_to_cell, out))
            }
        }
        Value::Record(fs) => fs.iter().fold(false, |acc, (k, x)| {
            let field_hit = atom_to_cell.get(&SymAtom::Str(*k)).copied();
            if let Some(ci) = field_hit {
                out.insert(ci);
            }
            acc | field_hit.is_some() | collect_touched_cells(x, layout.record_field(*k, fs), atom_to_cell, out)
        }),
        Value::Fcn(ps, _) => {
            let (dl, rl) = layout.fcn_parts();
            ps.iter().fold(false, |acc, (k, x)| {
                acc | collect_touched_cells(k, dl, atom_to_cell, out) | collect_touched_cells(x, rl, atom_to_cell, out)
            })
        }
        Value::LazySet(l) => match &**l {
            LazySet::Enum(es) | LazySet::Product(es) => {
                es.iter().fold(false, |acc, e| acc | collect_touched_cells(e, &ScalarsetLayout::Plain, atom_to_cell, out))
            }
            LazySet::Subset(x) | LazySet::KSubset(_, x) | LazySet::Seq(x) | LazySet::Union(x) => {
                collect_touched_cells(x, &ScalarsetLayout::Plain, atom_to_cell, out)
            }
            LazySet::FcnSet(x, y) | LazySet::Cup(x, y) | LazySet::Cap(x, y) | LazySet::Diff(x, y) => {
                collect_touched_cells(x, &ScalarsetLayout::Plain, atom_to_cell, out)
                    | collect_touched_cells(y, &ScalarsetLayout::Plain, atom_to_cell, out)
            }
            LazySet::RecordSet(fs) => fs.iter().fold(false, |acc, (k, x)| {
                let field_hit = atom_to_cell.get(&SymAtom::Str(*k)).copied();
                if let Some(ci) = field_hit {
                    out.insert(ci);
                }
                acc | field_hit.is_some() | collect_touched_cells(x, &ScalarsetLayout::Plain, atom_to_cell, out)
            }),
            LazySet::Nat | LazySet::Int | LazySet::StringSet | LazySet::Any => false,
            LazySet::Custom(_) => true,
        },
        Value::LazyFcn(_) => true,
    }
}

/// Permutation-invariant structural color signature for one focus atom in an
/// atom value under a current vertex coloring.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
enum Sig {
    Opaque,
    SelfKey,
    Color(u32),
    Bool(bool),
    Int(i64),
    Str(Sym),
    Model(Sym),
    Interval(i64, i64),
    Tuple(Vec<Sig>),
    Record(Vec<(Sym, Sig)>),
    Set(Vec<Sig>),
    Fcn(Vec<(Sig, Sig)>),
    Lazy(u8, Vec<Sig>),
}

fn color_signature(v: &Value, v_layout: &ScalarsetLayout, focus: SymAtom, layout: &AutLayout, colors: &[u32], depth: usize) -> Sig {
    if depth == 0 {
        return Sig::Opaque;
    }
    match v {
        Value::ModelValue(m) => {
            let a = SymAtom::Model(*m);
            if a == focus {
                Sig::SelfKey
            } else if let Some(flat) = layout.flat_of(a) {
                Sig::Color(colors[flat])
            } else {
                Sig::Model(*m)
            }
        }
        Value::Str(s) => {
            let a = SymAtom::Str(*s);
            if a == focus {
                Sig::SelfKey
            } else if let Some(flat) = layout.flat_of(a) {
                Sig::Color(colors[flat])
            } else {
                Sig::Str(*s)
            }
        }
        Value::Bool(b) => Sig::Bool(*b),
        Value::Int(n) => {
            if matches!(v_layout, ScalarsetLayout::IntKey) {
                if let Ok(k) = i32::try_from(*n) {
                    let a = SymAtom::Int(k);
                    if a == focus {
                        return Sig::SelfKey;
                    } else if let Some(flat) = layout.flat_of(a) {
                        return Sig::Color(colors[flat]);
                    }
                }
            }
            Sig::Int(*n)
        }
        Value::Interval(lo, hi) => Sig::Interval(*lo, *hi),
        Value::Tuple(es) => {
            if es.len() > MAX_SIG_ELEMS {
                return Sig::Opaque;
            }
            if let Some(rng_l) = v_layout.tuple_int_key_range() {
                let mut pairs: Vec<(Sig, Sig)> = es
                    .iter()
                    .enumerate()
                    .map(|(i, e)| {
                        let kv = Value::Int((i as i64) + 1);
                        (
                            color_signature(&kv, &ScalarsetLayout::IntKey, focus, layout, colors, depth - 1),
                            color_signature(e, rng_l, focus, layout, colors, depth - 1),
                        )
                    })
                    .collect();
                pairs.sort();
                return Sig::Fcn(pairs);
            }
            Sig::Tuple(
                es.iter()
                    .enumerate()
                    .map(|(i, e)| color_signature(e, v_layout.tuple_elem(i, es.len()), focus, layout, colors, depth - 1))
                    .collect(),
            )
        }
        Value::Record(fs) => {
            if fs.len() > MAX_SIG_ELEMS {
                return Sig::Opaque;
            }
            Sig::Record(
                fs.iter().map(|(k, e)| (*k, color_signature(e, v_layout.record_field(*k, fs), focus, layout, colors, depth - 1))).collect(),
            )
        }
        Value::Set(es) => {
            if es.len() > MAX_SIG_ELEMS {
                return Sig::Opaque;
            }
            let elem = v_layout.set_elem();
            let mut items: Vec<Sig> = es.iter().map(|e| color_signature(e, elem, focus, layout, colors, depth - 1)).collect();
            items.sort();
            Sig::Set(items)
        }
        Value::Fcn(ps, _) => {
            if ps.len() > MAX_SIG_ELEMS {
                return Sig::Opaque;
            }
            let (dl, rl) = v_layout.fcn_parts();
            let mut pairs: Vec<(Sig, Sig)> = ps
                .iter()
                .map(|(k, e)| {
                    (color_signature(k, dl, focus, layout, colors, depth - 1), color_signature(e, rl, focus, layout, colors, depth - 1))
                })
                .collect();
            pairs.sort();
            Sig::Fcn(pairs)
        }
        Value::LazySet(l) => match &**l {
            LazySet::Enum(es) if es.len() <= 32 => {
                // Deduplicate under `eq_tlc` so raw duplicates cannot alter multiplicities.
                let mut uniq: Vec<&Value> = Vec::with_capacity(es.len());
                for e in es {
                    let dup = uniq.iter().any(|u| matches!(order::eq_tlc(e, u), Ok(true)));
                    if !dup {
                        uniq.push(e);
                    }
                }
                let mut items: Vec<Sig> =
                    uniq.iter().map(|e| color_signature(e, &ScalarsetLayout::Plain, focus, layout, colors, depth - 1)).collect();
                items.sort();
                Sig::Set(items)
            }
            LazySet::Subset(x) => Sig::Lazy(1, vec![color_signature(x, &ScalarsetLayout::Plain, focus, layout, colors, depth - 1)]),
            LazySet::KSubset(k, x) => {
                Sig::Lazy(2, vec![Sig::Int(*k), color_signature(x, &ScalarsetLayout::Plain, focus, layout, colors, depth - 1)])
            }
            LazySet::Seq(x) => Sig::Lazy(3, vec![color_signature(x, &ScalarsetLayout::Plain, focus, layout, colors, depth - 1)]),
            LazySet::Union(x) => Sig::Lazy(4, vec![color_signature(x, &ScalarsetLayout::Plain, focus, layout, colors, depth - 1)]),
            LazySet::FcnSet(x, y) => Sig::Lazy(
                5,
                vec![
                    color_signature(x, &ScalarsetLayout::Plain, focus, layout, colors, depth - 1),
                    color_signature(y, &ScalarsetLayout::Plain, focus, layout, colors, depth - 1),
                ],
            ),
            LazySet::Cup(x, y) => Sig::Lazy(
                6,
                vec![
                    color_signature(x, &ScalarsetLayout::Plain, focus, layout, colors, depth - 1),
                    color_signature(y, &ScalarsetLayout::Plain, focus, layout, colors, depth - 1),
                ],
            ),
            LazySet::Cap(x, y) => Sig::Lazy(
                7,
                vec![
                    color_signature(x, &ScalarsetLayout::Plain, focus, layout, colors, depth - 1),
                    color_signature(y, &ScalarsetLayout::Plain, focus, layout, colors, depth - 1),
                ],
            ),
            LazySet::Diff(x, y) => Sig::Lazy(
                8,
                vec![
                    color_signature(x, &ScalarsetLayout::Plain, focus, layout, colors, depth - 1),
                    color_signature(y, &ScalarsetLayout::Plain, focus, layout, colors, depth - 1),
                ],
            ),
            LazySet::Product(vs) if vs.len() <= MAX_SIG_ELEMS => {
                Sig::Lazy(9, vs.iter().map(|x| color_signature(x, &ScalarsetLayout::Plain, focus, layout, colors, depth - 1)).collect())
            }
            LazySet::RecordSet(fs) if fs.len() <= MAX_SIG_ELEMS => Sig::Lazy(
                10,
                fs.iter()
                    .map(|(k, x)| {
                        Sig::Tuple(vec![Sig::Str(*k), color_signature(x, &ScalarsetLayout::Plain, focus, layout, colors, depth - 1)])
                    })
                    .collect(),
            ),
            LazySet::Nat => Sig::Lazy(11, Vec::new()),
            LazySet::Int => Sig::Lazy(12, Vec::new()),
            LazySet::StringSet => Sig::Lazy(13, Vec::new()),
            LazySet::Any => Sig::Lazy(14, Vec::new()),
            _ => Sig::Opaque,
        },
        Value::LazyFcn(_) => Sig::Opaque,
    }
}

fn fill_colors(layout: &AutLayout, part: &Partition, dom_col: &mut [u32], tgt_col: &mut [u32]) {
    let dom = part.dom();
    let tgt = part.tgt();
    let blo = part.block_lo();
    for g in 0..layout.num_factors() {
        let (off, len) = layout.factor_range(g);
        let g_bits = (g as u32) << 16;
        for pos in 0..len {
            let color = g_bits | u32::from(blo[off + pos]);
            dom_col[off + dom[off + pos] as usize] = color;
            tgt_col[off + tgt[off + pos] as usize] = color;
        }
    }
}

fn refine_to_fixpoint(layout: &AutLayout, atoms: &[(&Value, &ScalarsetLayout)], part: &mut Partition) -> bool {
    let total = layout.total_keys();
    let mut dom_col = vec![0u32; total];
    let mut tgt_col = vec![0u32; total];
    loop {
        if part.is_complete() {
            return true;
        }
        fill_colors(layout, part, &mut dom_col, &mut tgt_col);
        let mut any_refined = false;
        for g in 0..layout.num_factors() {
            let outcome = part.refine_paired(
                layout,
                g,
                |k| {
                    let atom = layout.atom_at(g, k as usize);
                    atoms.iter().map(|(v, vl)| color_signature(v, vl, atom, layout, &dom_col, MAX_SIG_DEPTH)).collect::<Vec<_>>()
                },
                |t| {
                    let atom = layout.atom_at(g, t as usize);
                    atoms.iter().map(|(v, vl)| color_signature(v, vl, atom, layout, &tgt_col, MAX_SIG_DEPTH)).collect::<Vec<_>>()
                },
            );
            match outcome {
                RefineOutcome::Incompatible => return false,
                RefineOutcome::Refined => any_refined = true,
                RefineOutcome::Unchanged => {}
            }
        }
        if !any_refined {
            return true;
        }
    }
}

fn verify_aut(layout: &AutLayout, atoms: &[(&Value, &ScalarsetLayout)], img: &[u16]) -> bool {
    let image = |atom: SymAtom| {
        let &(g, k) = layout.lookup.get(&atom)?;
        let (off, _) = layout.factor_range(g);
        let t = img[off + k] as usize;
        (t != k).then(|| layout.atom_at(g, t).to_value())
    };
    atoms.iter().all(|(v, vl)| super::shape::fixed_by_perm_with_layout(v, vl, &image) == Some(true))
}

/// Pick the smallest non-singleton block `(g, lo, hi)` in `part`.
fn pick_branch_block(layout: &AutLayout, part: &Partition) -> Option<(usize, usize, usize)> {
    let bhi = part.block_hi();
    let mut best: Option<(usize, usize, usize)> = None;
    for g in 0..layout.num_factors() {
        let (off, len) = layout.factor_range(g);
        let mut lo = 0usize;
        while lo < len {
            let hi = bhi[off + lo] as usize;
            let sz = hi - lo;
            if sz > 1 && best.is_none_or(|(_, blo, bhi)| sz < bhi - blo) {
                best = Some((g, lo, hi));
                if sz == 2 {
                    return best;
                }
            }
            lo = hi;
        }
    }
    best
}

/// Search for one complete automorphism consistent with `part`.
/// Returns `Ok(Some(img))` if found, `Ok(None)` if none exists, `Err(())` on budget exhaustion.
fn find_one_aut(
    layout: &AutLayout,
    atoms: &[(&Value, &ScalarsetLayout)],
    mut part: Partition,
    budget: &mut usize,
) -> Result<Option<Vec<u16>>, ()> {
    if *budget == 0 {
        return Err(());
    }
    *budget -= 1;
    if !refine_to_fixpoint(layout, atoms, &mut part) {
        return Ok(None);
    }
    if part.is_complete() {
        let mut img = vec![0u16; layout.total_keys()];
        part.fill_img_slice(layout, &mut img);
        return Ok(verify_aut(layout, atoms, &img).then_some(img));
    }
    let (g, lo, hi) = pick_branch_block(layout, &part).expect("incomplete partition has a block of size >= 2");
    let (off, _) = layout.factor_range(g);
    let u0 = part.dom()[off + lo] as usize;
    for slot_pos in lo..hi {
        let mut next = part.clone();
        next.pin_to_slot(layout, g, u0, slot_pos);
        if let Some(found) = find_one_aut(layout, atoms, next, budget)? {
            return Ok(Some(found));
        }
    }
    Ok(None)
}

/// Compute the orbit of `(g, start)` under `gens` (each a flat image table).
fn compute_orbit(layout: &AutLayout, g: usize, start: u16, gens: &[Vec<u16>]) -> Vec<u16> {
    let (off, len) = layout.factor_range(g);
    let mut seen = vec![false; len];
    let mut orbit = vec![start];
    seen[start as usize] = true;
    let mut head = 0;
    while head < orbit.len() {
        let cur = orbit[head] as usize;
        head += 1;
        for gen in gens {
            let nxt = gen[off + cur];
            if !seen[nxt as usize] {
                seen[nxt as usize] = true;
                orbit.push(nxt);
            }
        }
    }
    orbit
}

/// Orbit-stabilizer backtracking search on the identity chain: computes exact
/// generators and exact group order `|G|` for one connected component.
fn stabilize(
    layout: &AutLayout,
    atoms: &[(&Value, &ScalarsetLayout)],
    mut part: Partition,
    budget: &mut usize,
) -> Option<(Vec<Vec<u16>>, u128)> {
    if *budget == 0 {
        return None;
    }
    *budget -= 1;
    if !refine_to_fixpoint(layout, atoms, &mut part) {
        return None;
    }
    if part.is_complete() {
        return Some((Vec::new(), 1));
    }
    let (g, lo, hi) = pick_branch_block(layout, &part)?;
    let (off, _) = layout.factor_range(g);
    let u0 = part.dom()[off + lo];
    let id_slot = (lo..hi).find(|&pos| part.tgt()[off + pos] == u0)?;

    // 1. Compute pointwise stabilizer G_{u0} and its exact order.
    let mut stab_part = part.clone();
    stab_part.pin_to_slot(layout, g, u0 as usize, id_slot);
    let (mut gens, stab_order) = stabilize(layout, atoms, stab_part, budget)?;

    // 2. Find coset representatives mapping u0 to each remaining target in the block.
    let mut orbit = compute_orbit(layout, g, u0, &gens);
    for slot_pos in lo..hi {
        let target = part.tgt()[off + slot_pos];
        if orbit.contains(&target) {
            continue;
        }
        let mut branch = part.clone();
        branch.pin_to_slot(layout, g, u0 as usize, slot_pos);
        match find_one_aut(layout, atoms, branch, budget) {
            Ok(Some(img)) => {
                gens.push(img);
                orbit = compute_orbit(layout, g, u0, &gens);
            }
            Ok(None) => {}
            Err(()) => return None,
        }
    }
    Some((gens, stab_order.saturating_mul(orbit.len() as u128)))
}

fn solve_component(layout: &AutLayout, atoms: &[(&Value, &ScalarsetLayout)]) -> Option<(Vec<Vec<u16>>, u128)> {
    let mut part = Partition::default();
    part.reset(layout);
    let mut budget = MAX_AUT_NODES;
    stabilize(layout, atoms, part, &mut budget)
}

/// Split `gens` into independent direct factors whose moved-atom supports are
/// pairwise disjoint.
fn decompose_generator_factors(layout: &AutLayout, gens: &[Vec<u16>], total_order: u128) -> Vec<(Vec<HashMap<SymAtom, Value>>, u128)> {
    let m = gens.len();
    if m == 0 {
        return Vec::new();
    }
    let supports: Vec<Vec<usize>> = gens
        .iter()
        .map(|img| {
            let mut sup = Vec::new();
            for g in 0..layout.num_factors() {
                let (off, len) = layout.factor_range(g);
                for k in 0..len {
                    if img[off + k] as usize != k {
                        sup.push(off + k);
                    }
                }
            }
            sup
        })
        .collect();

    let mut visited = vec![false; m];
    let mut buckets: Vec<Vec<usize>> = Vec::new();
    for i in 0..m {
        if visited[i] || supports[i].is_empty() {
            continue;
        }
        let mut comp = vec![i];
        visited[i] = true;
        let mut q = VecDeque::from([i]);
        while let Some(u) = q.pop_front() {
            for v in 0..m {
                if !visited[v] && !supports[v].is_empty() && supports[u].iter().any(|x| supports[v].contains(x)) {
                    visited[v] = true;
                    comp.push(v);
                    q.push_back(v);
                }
            }
        }
        comp.sort_unstable();
        buckets.push(comp);
    }

    if buckets.len() == 1 {
        if !(2..=MAX_SUBGROUP_ORDER).contains(&total_order) {
            return Vec::new();
        }
        let perms = buckets[0].iter().map(|&i| layout.img_to_perm(&gens[i])).collect();
        return vec![(perms, total_order)];
    }

    let mut out = Vec::with_capacity(buckets.len());
    for bucket in buckets {
        let img_gens: Vec<&Vec<u16>> = bucket.iter().map(|&i| &gens[i]).collect();
        let Some(order) = bounded_group_order(layout, &img_gens, MAX_SUBGROUP_ORDER as usize) else {
            continue;
        };
        let perms = bucket.iter().map(|&i| layout.img_to_perm(&gens[i])).collect();
        out.push((perms, order));
    }
    out
}

/// Exact order of the subgroup generated by `gens` when `|G| <= cap`, or `None`
/// if the subgroup exceeds `cap`.
fn bounded_group_order(layout: &AutLayout, gens: &[&Vec<u16>], cap: usize) -> Option<u128> {
    let total = layout.total_keys();
    let mut id = vec![0u16; total];
    for g in 0..layout.num_factors() {
        let (off, len) = layout.factor_range(g);
        for k in 0..len {
            id[off + k] = k as u16;
        }
    }
    let mut seen: HashSet<Vec<u16>> = HashSet::from([id.clone()]);
    let mut queue: VecDeque<Vec<u16>> = VecDeque::from([id]);
    while let Some(cur) = queue.pop_front() {
        for gen in gens {
            let mut nxt = vec![0u16; total];
            for g in 0..layout.num_factors() {
                let (off, len) = layout.factor_range(g);
                for k in 0..len {
                    nxt[off + k] = gen[off + cur[off + k] as usize];
                }
            }
            if seen.insert(nxt.clone()) {
                if seen.len() > cap {
                    return None;
                }
                queue.push_back(nxt);
            }
        }
    }
    Some(seen.len() as u128)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn mv(s: &str) -> Value {
        Value::ModelValue(Sym::new(s))
    }

    fn sv(s: &str) -> Value {
        Value::Str(Sym::new(s))
    }

    fn fcn(pairs: Vec<(Value, Value)>) -> Value {
        Value::fcn_rcd_from_pairs(pairs).unwrap()
    }

    fn set(xs: Vec<Value>) -> Value {
        Value::set_from(xs).unwrap()
    }

    fn atom(name: &str, value: Value) -> Atom {
        Atom { name: name.into(), value, layout: ScalarsetLayout::Plain, at: None }
    }

    #[test]
    fn deduces_coupled_two_sort_automorphism_model_and_str() {
        // ModelValue coupled ClientPrimary == c1 :> k1 @@ c2 :> k2
        let c = Candidate { name: "Client".into(), elems: vec![mv("aut_c1"), mv("aut_c2")], def_id: None };
        let k = Candidate { name: "Key".into(), elems: vec![mv("aut_k1"), mv("aut_k2")], def_id: None };
        let cp = fcn(vec![(mv("aut_c1"), mv("aut_k1")), (mv("aut_c2"), mv("aut_k2"))]);
        let atoms = vec![atom("Client", set(c.elems.clone())), atom("Key", set(k.elems.clone())), atom("ClientPrimary", cp)];
        let subs = deduce_subgroups(&[(0, &c), (1, &k)], &HashSet::new(), &atoms);
        assert_eq!(subs.len(), 1);
        assert_eq!(subs[0].order, 2);
        assert_eq!(subs[0].candidates, vec!["Client", "Key"]);
        assert_eq!(subs[0].sorts.len(), 2);
        assert_eq!(subs[0].gens.len(), 1);
        let g = &subs[0].gens[0];
        assert_eq!(g.get(&SymAtom::Model(Sym::new("aut_c1"))), Some(&mv("aut_c2")));
        assert_eq!(g.get(&SymAtom::Model(Sym::new("aut_k1"))), Some(&mv("aut_k2")));

        // Opaque Str coupled ClientPrimary == "c1" :> "k1" @@ "c2" :> "k2" @@ "c3" :> "k3" (diagonal S_3, order 6)
        let sc = Candidate { name: "Client".into(), elems: vec![sv("sc1"), sv("sc2"), sv("sc3")], def_id: None };
        let sk = Candidate { name: "Key".into(), elems: vec![sv("sk1"), sv("sk2"), sv("sk3")], def_id: None };
        let scp = fcn(vec![(sv("sc1"), sv("sk1")), (sv("sc2"), sv("sk2")), (sv("sc3"), sv("sk3"))]);
        let satoms = vec![atom("Client", set(sc.elems.clone())), atom("Key", set(sk.elems.clone())), atom("ClientPrimary", scp)];
        let ssubs = deduce_subgroups(&[(0, &sc), (1, &sk)], &HashSet::new(), &satoms);
        assert_eq!(ssubs.len(), 1);
        assert_eq!(ssubs[0].order, 6);
        assert_eq!(ssubs[0].sorts.len(), 2);
    }

    #[test]
    fn deduces_directed_cyclic_and_undirected_dihedral_rings() {
        let nodes = vec![mv("rn1"), mv("rn2"), mv("rn3"), mv("rn4"), mv("rn5")];
        let cand = Candidate { name: "Node".into(), elems: nodes.clone(), def_id: None };

        // Directed 5-cycle: Z_5 (order 5, 1 generator).
        let next_node = fcn((0..5).map(|i| (nodes[i].clone(), nodes[(i + 1) % 5].clone())).collect());
        let atoms_dir = vec![atom("Node", set(nodes.clone())), atom("NextNode", next_node)];
        let dir = deduce_subgroups(&[(0, &cand)], &HashSet::new(), &atoms_dir);
        assert_eq!(dir.len(), 1);
        assert_eq!(dir[0].order, 5);
        assert_eq!(dir[0].gens.len(), 1);

        // Undirected 5-cycle: D_5 (order 10, 2 generators).
        let neighbors =
            fcn((0..5).map(|i| (nodes[i].clone(), set(vec![nodes[(i + 4) % 5].clone(), nodes[(i + 1) % 5].clone()]))).collect());
        let atoms_undir = vec![atom("Node", set(nodes.clone())), atom("Neighbors", neighbors)];
        let undir = deduce_subgroups(&[(0, &cand)], &HashSet::new(), &atoms_undir);
        assert_eq!(undir.len(), 1);
        assert_eq!(undir[0].order, 10);
        assert_eq!(undir[0].gens.len(), 2);

        // Undirected 4-cycle: D_4 (order 8).
        let nodes4 = nodes[..4].to_vec();
        let cand4 = Candidate { name: "Node".into(), elems: nodes4.clone(), def_id: None };
        let nbr4 = fcn((0..4).map(|i| (nodes4[i].clone(), set(vec![nodes4[(i + 3) % 4].clone(), nodes4[(i + 1) % 4].clone()]))).collect());
        let undir4 = deduce_subgroups(&[(0, &cand4)], &HashSet::new(), &[atom("Node", set(nodes4)), atom("Neighbors", nbr4)]);
        assert_eq!(undir4.len(), 1);
        assert_eq!(undir4[0].order, 8);
    }

    #[test]
    fn rejects_asymmetric_constants_and_isolates_independent_components() {
        let nodes = vec![mv("an1"), mv("an2"), mv("an3"), mv("an4")];
        let cand = Candidate { name: "Node".into(), elems: nodes.clone(), def_id: None };
        // Asymmetric path n1 -> n2 -> n3 -> n4 -> n4 has trivial automorphism group.
        let path = fcn(vec![
            (nodes[0].clone(), nodes[1].clone()),
            (nodes[1].clone(), nodes[2].clone()),
            (nodes[2].clone(), nodes[3].clone()),
            (nodes[3].clone(), nodes[3].clone()),
        ]);
        let res = deduce_subgroups(&[(0, &cand)], &HashSet::new(), &[atom("Node", set(nodes.clone())), atom("Path", path)]);
        assert!(res.is_empty());

        // Single-sort pinned full symmetric subset (e.g. Big \ {Pin}) is NOT emitted as a subgroup.
        let big = Candidate { name: "Big".into(), elems: vec![mv("b1"), mv("b2"), mv("b3"), mv("b4")], def_id: None };
        let pinned = deduce_subgroups(&[(0, &big)], &HashSet::new(), &[atom("Big", set(big.elems.clone())), atom("Pin", mv("b4"))]);
        assert!(pinned.is_empty());
    }

    #[test]
    fn drops_overflow_bucket_without_leaking_sentinel_order_and_keeps_valid_sibling_bucket() {
        // Node = {n1..n9}, Key = {k1, k2}, Map = n8 :> k1 @@ n9 :> k2.
        // Component has S_7 on {n1..n7} (order 5040 > 720) and coupled Z_2 on {n8, n9} x {k1, k2} (order 2).
        // Only the exact order-2 coupled factor may be emitted; the >720 bucket must never leak a sentinel order.
        let nodes: Vec<Value> = (1..=9).map(|i| mv(&format!("ov_n{i}"))).collect();
        let keys = vec![mv("ov_k1"), mv("ov_k2")];
        let c_node = Candidate { name: "Node".into(), elems: nodes.clone(), def_id: None };
        let c_key = Candidate { name: "Key".into(), elems: keys.clone(), def_id: None };
        let map = fcn(vec![(nodes[7].clone(), keys[0].clone()), (nodes[8].clone(), keys[1].clone())]);
        let atoms = vec![atom("Node", set(nodes.clone())), atom("Key", set(keys.clone())), atom("Map", map)];
        let subs = deduce_subgroups(&[(0, &c_node), (1, &c_key)], &HashSet::new(), &atoms);
        assert_eq!(subs.len(), 1, "expected only the coupled Z_2 bucket, got {subs:?}");
        assert_eq!(subs[0].order, 2);
        assert_eq!(subs[0].candidates, vec!["Node", "Key"]);
        assert_eq!(subs[0].sorts.len(), 2);
        assert_eq!(subs[0].sorts[0].len(), 2);
        assert_eq!(subs[0].sorts[1].len(), 2);

        // Single-bucket coupled diagonal S_7 (order 5040 > MAX_SUBGROUP_ORDER) must also be dropped.
        let c7: Vec<Value> = (1..=7).map(|i| mv(&format!("big_c{i}"))).collect();
        let k7: Vec<Value> = (1..=7).map(|i| mv(&format!("big_k{i}"))).collect();
        let cand_c7 = Candidate { name: "Client7".into(), elems: c7.clone(), def_id: None };
        let cand_k7 = Candidate { name: "Key7".into(), elems: k7.clone(), def_id: None };
        let map7 = fcn(c7.iter().cloned().zip(k7.iter().cloned()).collect());
        let subs7 = deduce_subgroups(
            &[(0, &cand_c7), (1, &cand_k7)],
            &HashSet::new(),
            &[atom("Client7", set(c7)), atom("Key7", set(k7)), atom("Map7", map7)],
        );
        assert!(subs7.is_empty(), "single >720 bucket must not be emitted: {subs7:?}");
    }

    #[test]
    fn fails_closed_on_compound_opaque_lazy_atom_with_nonempty_touched_cells() {
        use std::sync::Arc;
        use tlx_value::{CustomSet, LazyFcn};

        #[derive(Debug)]
        struct DummyCustom;
        impl CustomSet for DummyCustom {
            fn contains(&self, _: &Value) -> tlx_value::Result<bool> {
                Ok(false)
            }
            fn enumerate(&self) -> tlx_value::Result<Option<Vec<Value>>> {
                Ok(None)
            }
        }

        #[derive(Debug)]
        struct DummyLazyFcn;
        impl LazyFcn for DummyLazyFcn {
            fn apply(&self, v: &Value) -> tlx_value::Result<Value> {
                Ok(v.clone())
            }
            fn domain(&self) -> tlx_value::Result<Value> {
                Ok(Value::LazySet(Arc::new(LazySet::Nat)))
            }
        }

        let client = Candidate { name: "Client".into(), elems: vec![mv("op_c1"), mv("op_c2")], def_id: None };
        let nodes = vec![mv("op_n1"), mv("op_n2"), mv("op_n3"), mv("op_n4")];
        let ring = Candidate { name: "Node".into(), elems: nodes.clone(), def_id: None };
        let next_node = fcn((0..4).map(|i| (nodes[i].clone(), nodes[(i + 1) % 4].clone())).collect());

        // Compound LazySet::Diff(Client, LazySet::Custom(...)) touches Client non-emptily
        // while being opaque; must fail closed for ALL components (including independent Node).
        let diff_opaque = Value::LazySet(Arc::new(LazySet::Diff(
            set(client.elems.clone()),
            Value::LazySet(Arc::new(LazySet::Custom(Box::new(DummyCustom)))),
        )));
        let res1 = deduce_subgroups(
            &[(0, &client), (1, &ring)],
            &HashSet::new(),
            &[
                atom("Client", set(client.elems.clone())),
                atom("Node", set(nodes.clone())),
                atom("NextNode", next_node.clone()),
                atom("OpaqueDiff", diff_opaque),
            ],
        );
        assert!(res1.is_empty(), "compound LazySet::Custom atom must fail closed across all sorts");

        // Compound Tuple(<<c1, LazyFcn>>) also touches Client non-emptily and must fail closed.
        let tup_opaque = Value::tuple(vec![mv("op_c1"), Value::LazyFcn(Arc::new(DummyLazyFcn))]);
        let res2 = deduce_subgroups(
            &[(0, &client), (1, &ring)],
            &HashSet::new(),
            &[
                atom("Client", set(client.elems.clone())),
                atom("Node", set(nodes)),
                atom("NextNode", next_node),
                atom("OpaqueTup", tup_opaque),
            ],
        );
        assert!(res2.is_empty(), "compound LazyFcn atom must fail closed across all sorts");
    }
}
