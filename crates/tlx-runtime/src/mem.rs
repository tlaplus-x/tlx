//! The memory budget of a search (docs/scale.md §2): one soft limit
//! (`-maxmem`) for everything the process holds — the fingerprint set, the
//! frontier, the trace logs, the archive of expanded states (for resuming
//! after a layout miss), the liveness edges, the representative candidates,
//! the evaluation/compiler caches, and interpreter/native allocations —
//! tracked globally via `tlx_base::heap::live_allocated_bytes()` (`CountingAlloc`
//! plus direct anonymous `mmap`s) paired with a 50 ms OS `rss_bytes()` sample
//! as the physical/cgroup ceiling backstop (and standalone-test fallback).
//!
//! A purge ([`purge`]) reaches only the calling thread's allocator heap, so
//! pressure relief requests one through the budget and every worker purges its
//! own heap at its next low-frequency boundary ([`WorkerPurge`]).
//!
//! Over budget, the search relieves memory in this order (docs/scale.md §2.3;
//! with `-spill off` stages 2 and 3 only record that they were reached):
//!
//! 1. the archive is spilled (or dropped when disk is disabled), and the
//!    evaluation/compiler caches are cleared and shrunk (`crate::cache_mem`);
//! 2. the trace logs are written to disk (`crate::io`);
//! 3. the liveness edge logs are written to disk;
//! 4. the frontier compresses its new blocks whatever its size, and spills
//!    representative candidates and queue segments to disk;
//! 5. the fingerprint set stops growing: it rotates to disk (its table
//!    becomes a sorted run, `crate::fpset`); with `-spill off` it grows
//!    only into the room left, then fills up to its hard limit: the run
//!    fails with a full fingerprint set, asking for a larger `-maxmem`.

use std::sync::atomic::{AtomicBool, AtomicU32, AtomicU64, AtomicUsize, Ordering};
use std::sync::OnceLock;

/// The stages of memory pressure (docs/scale.md §2.3).
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
#[repr(u32)]
pub enum Stage {
    /// Within the budget.
    None = 0,
    /// The archive (for resuming after a layout miss) was dropped, or the
    /// evaluation/compiler caches were shrunk.
    Archive = 1,
    /// The trace logs are spilled to disk (or would be, with `-spill off`).
    TraceLog = 2,
    /// The liveness edge logs are spilled to disk (or would be).
    LiveEdges = 3,
    /// The frontier compresses whatever its size.
    Frontier = 4,
    /// The fingerprint set stopped growing (and rotates to disk).
    FpSet = 5,
}

impl Stage {
    fn of(n: u32) -> Stage {
        match n {
            0 => Stage::None,
            1 => Stage::Archive,
            2 => Stage::TraceLog,
            3 => Stage::LiveEdges,
            4 => Stage::Frontier,
            _ => Stage::FpSet,
        }
    }

    /// A description (for `-stats`).
    pub fn describe(self) -> &'static str {
        match self {
            Stage::None => "0 (within the budget)",
            Stage::Archive => "1 (archive to disk, or dropped with -spill off; memo tables shrunk)",
            Stage::TraceLog => "2 (trace logs to disk; only recorded with -spill off)",
            Stage::LiveEdges => "3 (liveness edges to disk; only recorded with -spill off)",
            Stage::Frontier => "4 (frontier compressed, then to disk; only compressed with -spill off)",
            Stage::FpSet => "5 (fingerprint set to disk; stopped growing with -spill off)",
        }
    }
}

/// The budget of a search and its state.
pub struct MemBudget {
    /// The budget (bytes); `usize::MAX`: unlimited.
    total: usize,
    /// Highest `used()` value observed after `sample()`.
    used_peak: AtomicUsize,
    /// The resident memory last sampled (bytes; 0 before any sample).
    rss: AtomicUsize,
    /// Whether `sample()` has activated process-wide memory observation.
    sampled: AtomicBool,
    /// Whether Stage 1 cache relief already yielded one monitor period during
    /// the current over-budget episode.
    cache_yielded: AtomicBool,
    /// The highest pressure stage reached.
    stage: AtomicU32,
    /// The requested worker purge epoch: bumped by
    /// [`MemBudget::request_worker_purge`] so that every worker returns its own
    /// thread-local allocator heap to the OS at its next low-frequency
    /// boundary ([`WorkerPurge`]).
    purge_epoch: AtomicU64,
}

impl MemBudget {
    pub fn new(total: usize) -> MemBudget {
        MemBudget {
            total,
            used_peak: AtomicUsize::new(0),
            rss: AtomicUsize::new(0),
            sampled: AtomicBool::new(false),
            cache_yielded: AtomicBool::new(false),
            stage: AtomicU32::new(0),
            purge_epoch: AtomicU64::new(0),
        }
    }

    /// The budget in bytes (`usize::MAX`: unlimited).
    pub fn total(&self) -> usize {
        self.total
    }

    /// Whether there is a limit.
    pub fn limited(&self) -> bool {
        self.total != usize::MAX
    }

    /// Sample the resident memory of the process and activate live-allocation
    /// observation.
    pub fn sample(&self) {
        tlx_base::heap::flush_current_thread();
        self.sampled.store(true, Ordering::Relaxed);
        if let Some(r) = rss_bytes() {
            self.rss.store(r, Ordering::Relaxed);
        }
        let _ = self.used();
    }

    /// The resident memory last sampled by [`sample`](Self::sample) (bytes; 0
    /// before any sample or when OS RSS is unavailable).
    pub fn rss(&self) -> usize {
        self.rss.load(Ordering::Relaxed)
    }

    /// The memory in use: returns `0` before the first [`sample`](Self::sample);
    /// once sampled, combines live heap + anonymous-`mmap` allocations with the
    /// last sampled OS resident memory and updates [`used_peak`](Self::used_peak).
    pub fn used(&self) -> usize {
        if !self.sampled.load(Ordering::Relaxed) {
            return 0;
        }
        let bytes = tlx_base::heap::live_allocated_bytes().max(self.rss());
        self.used_peak.fetch_max(bytes, Ordering::Relaxed);
        bytes
    }

    /// Highest global usage observed since the first [`sample`](Self::sample).
    pub fn used_peak(&self) -> usize {
        let _ = self.used();
        self.used_peak.load(Ordering::Relaxed)
    }

    /// Claim the single-period Stage 1 cache-relief yield for the current
    /// over-budget episode so continuous worker cache repopulation cannot
    /// starve escalation to Stages 2-5.
    pub(crate) fn try_yield_for_caches(&self) -> bool {
        !self.cache_yielded.swap(true, Ordering::Relaxed)
    }

    /// Reset the Stage 1 cache-relief yield once memory returns within budget.
    pub(crate) fn reset_cache_yield(&self) {
        self.cache_yielded.store(false, Ordering::Relaxed);
    }

    /// Record that stage `s` was reached.
    pub fn reach(&self, s: Stage) {
        self.stage.fetch_max(s as u32, Ordering::Relaxed);
    }

    /// The highest stage reached.
    pub fn stage(&self) -> Stage {
        Stage::of(self.stage.load(Ordering::Relaxed))
    }

    /// Request that every worker purge its own thread-local allocator heap at
    /// its next low-frequency boundary (see [`WorkerPurge`]): purge this
    /// thread's heap now and bump the epoch the workers compare against.
    ///
    /// `mimalloc` collects only the calling thread's heap (`mi_heap_t`) plus
    /// globally abandoned segments, so a purge on the relief thread alone
    /// leaves the pages the workers freed resident in their arenas, invisible
    /// to `live_allocated_bytes()` while the resident set keeps growing.
    pub(crate) fn request_worker_purge(&self) {
        self.purge_epoch.fetch_add(1, Ordering::Relaxed);
        purge();
    }

    /// The last worker purge epoch requested
    /// ([`request_worker_purge`](Self::request_worker_purge)).
    pub(crate) fn purge_epoch(&self) -> u64 {
        self.purge_epoch.load(Ordering::Relaxed)
    }
}

/// A worker's record of the allocator purge epochs
/// ([`MemBudget::purge_epoch`]): pressure relief requests a purge so that every
/// worker purges its own thread's heap, since the freed pages of a worker's
/// arenas stay committed until that thread itself purges.
///
/// The observation happens at low-frequency boundaries (a tick, a safepoint
/// wakeup, a level barrier), so an unpressured search pays one relaxed load
/// there and never purges.
pub(crate) struct WorkerPurge {
    /// The last epoch this worker observed.
    last: u64,
}

impl WorkerPurge {
    /// Observe `budget`'s epochs from now on (the current epoch is not purged
    /// for: it was requested before this worker's heap grew).
    pub(crate) fn new(budget: &MemBudget) -> WorkerPurge {
        WorkerPurge { last: budget.purge_epoch() }
    }

    /// At a low-frequency boundary: when the budget is limited and pressure
    /// relief requested a purge since the last observation, flush this thread's
    /// remaining deallocations and purge its allocator heap now; whether it did.
    pub(crate) fn observe(&mut self, budget: &MemBudget) -> bool {
        if !budget.limited() {
            return false;
        }
        let epoch = budget.purge_epoch();
        if epoch == self.last {
            return false;
        }
        self.last = epoch;
        tlx_base::heap::flush_current_thread();
        purge();
        true
    }
}

/// Have the allocator return the memory freed to the OS (set by the
/// program that chose the allocator: the runtime does not know it).
static PURGE: OnceLock<fn()> = OnceLock::new();

/// Set the allocator's purge (`purge`); the first call wins.
pub fn set_purge(f: fn()) {
    let _ = PURGE.set(f);
}

/// Have the allocator return the memory freed to the OS now, rather than
/// after its delay (or never), so that the resident memory sampled next
/// shows what was freed: under memory pressure, once components wrote
/// their memory to disk, and before liveness checking measures where it
/// starts from. Nothing without a purge (`set_purge`).
pub fn purge() {
    if let Some(f) = PURGE.get() {
        f();
    }
}

/// Liveness checking after the search may use at least this fraction of
/// the budget (1/LIVE_SHARE) beyond the memory the process holds when it
/// starts (`live_limit`).
pub const LIVE_SHARE: usize = 4;

/// The limit of the process's resident memory while liveness checking
/// builds its graphs (`usize::MAX`: none), given the budget and the
/// resident memory `base` when it started (after the search freed its
/// structures): the budget, but at least `base` plus a quarter of the
/// budget. The memory the process holds anyway (native code, the
/// allocator's arenas and pages, worker stacks: on Linux with transparent
/// huge pages it can exceed a small budget by itself) does not fail a
/// small graph; only what liveness adds counts, against what the budget
/// leaves free, but never less than a quarter of it.
pub fn live_limit(budget: usize, base: usize) -> usize {
    if budget == usize::MAX {
        return usize::MAX;
    }
    budget.max(base.saturating_add(budget / LIVE_SHARE))
}

/// Headroom (bytes) allowed beyond the baseline for the standalone OS-RSS
/// fallback (first-touch pages when `CountingAlloc` tracking is inactive) and
/// for concrete-liveness model re-execution (`VIEW`/`SYMMETRY` under tiny
/// budgets below 32 MiB, where `budget / LIVE_SHARE < LIVE_RSS_SLACK` would
/// otherwise abort before value-store or interpreter scratch bounds apply).
pub const LIVE_RSS_SLACK: usize = 8 << 20;

/// The live memory baseline of the process when liveness checking starts
/// (bytes; 0 if unknown): flushes the calling thread's heap delta and returns
/// `tlx_base::heap::live_allocated_bytes()` when `CountingAlloc` tracking is
/// active (without forcing an allocator purge or `/proc/self/statm` read),
/// falling back to `purge()` + `rss_bytes()` in binaries without `CountingAlloc`.
pub fn live_base() -> usize {
    live_base_with(tlx_base::heap::is_tracking_active())
}

fn live_base_with(tracking_active: bool) -> usize {
    if tracking_active {
        tlx_base::heap::flush_current_thread();
        return tlx_base::heap::live_allocated_bytes();
    }
    purge();
    rss_bytes().unwrap_or(0)
}

/// The memory budget of liveness checking (`-maxmem`, bytes; `usize::MAX`:
/// none): as its graphs grow, live allocated memory (or OS resident memory
/// when `CountingAlloc` tracking is inactive) plus any upcoming pre-allocation
/// reservation is checked against a limit set when it starts (`live_limit`).
#[derive(Clone, Copy)]
pub struct RssGuard {
    pub budget: usize,
    /// The limit of live/resident memory (bytes).
    limit: usize,
}

/// Compute `(base, limit)` for [`RssGuard::new`]: when `CountingAlloc`
/// tracking is active, `limit` is exact (`live_limit(budget, base)`); when
/// inactive (standalone test binaries falling back to OS RSS), allow
/// `LIVE_RSS_SLACK` above `now - recorded` for first-touch OS pages without
/// inflating the limit when `recorded` already exceeds `now`.
fn guard_limit(budget: usize, now: usize, recorded: usize, tracking: bool) -> (usize, usize) {
    let base = now.saturating_sub(recorded);
    let limit = if tracking {
        live_limit(budget, base)
    } else {
        live_limit(budget, base).max(now.saturating_add(LIVE_RSS_SLACK).saturating_sub(recorded))
    };
    (base, limit)
}

impl RssGuard {
    /// The guard of liveness checking starting now, with the budget
    /// `budget`: `recorded` bytes of live/resident memory are the behavior
    /// graph recorded by the search, which liveness adds (its size was
    /// checked against the same limit when it was built).
    pub fn new(budget: usize, recorded: usize) -> RssGuard {
        if budget == usize::MAX {
            return RssGuard { budget, limit: usize::MAX };
        }
        let tracking = tlx_base::heap::is_tracking_active();
        let (base, limit) = guard_limit(budget, live_base_with(tracking), recorded, tracking);
        if crate::stats::on() {
            let m = crate::stats::MEMORY;
            crate::stats::set(&format!("{m}RSS when liveness starts (without its graph)"), crate::stats::Metric::Bytes(base as u64));
            crate::stats::set(&format!("{m}RSS limit of liveness"), crate::stats::Metric::Bytes(limit as u64));
        }
        RssGuard { budget, limit }
    }

    /// Concrete liveness (`VIEW`/`SYMMETRY`) re-executes the model (populating
    /// value-store working memory and interpreter/compiled scratch), so under
    /// tiny budgets below 32 MiB allow at least `LIVE_RSS_SLACK` above the
    /// current baseline without widening recorded-graph product limits.
    pub(crate) fn with_concrete_slack(self) -> Self {
        let out = self.with_concrete_slack_at(live_base());
        if out.limit != self.limit && crate::stats::on() {
            let m = crate::stats::MEMORY;
            crate::stats::set(&format!("{m}RSS limit of liveness"), crate::stats::Metric::Bytes(out.limit as u64));
        }
        out
    }

    fn with_concrete_slack_at(self, now: usize) -> Self {
        if self.limit == usize::MAX {
            return self;
        }
        Self { budget: self.budget, limit: self.limit.max(now.saturating_add(LIVE_RSS_SLACK)) }
    }

    /// Search structures and the snapshot graph are already resident during an
    /// optional periodic scan; enforce the overall `-maxmem` budget directly.
    pub(crate) fn periodic(budget: usize) -> Self {
        Self { budget, limit: budget }
    }

    /// Ok while the process is within the limit, else the message of the
    /// failure, `what` (described lazily) being what grows.
    pub(crate) fn check(&self, what: &dyn Fn() -> String) -> Result<(), String> {
        self.check_reserve_with(tlx_base::heap::is_tracking_active(), 0, what)
    }

    fn check_reserve_with(&self, tracking_active: bool, reserve_bytes: usize, what: &dyn Fn() -> String) -> Result<(), String> {
        if self.limit == usize::MAX {
            return Ok(());
        }
        if tracking_active {
            let mut live = tlx_base::heap::live_allocated_bytes();
            if live.saturating_add(reserve_bytes) >= self.limit.saturating_sub(tlx_base::heap::TLS_SLACK) {
                tlx_base::heap::flush_current_thread();
                live = tlx_base::heap::live_allocated_bytes();
                let projected = live.saturating_add(reserve_bytes);
                if projected > self.limit {
                    return Err(crate::explore::liveness_memory_error(&what(), projected, self.budget));
                }
            }
            return Ok(());
        }
        match rss_bytes() {
            Some(rss) if rss.saturating_add(reserve_bytes) > self.limit => {
                // (Over the limit: maybe with memory freed but not yet
                // returned to the OS, e.g. the buffers of grown arrays.)
                purge();
                match rss_bytes() {
                    Some(rss) if rss.saturating_add(reserve_bytes) > self.limit => {
                        Err(crate::explore::liveness_memory_error(&what(), rss.saturating_add(reserve_bytes), self.budget))
                    }
                    _ => Ok(()),
                }
            }
            _ => Ok(()),
        }
    }

    /// The memory check of a product graph (`tlx_live::check_lasso_csr_stats`):
    /// records its largest `(nodes, edges)` for `-stats`, and stops it over the
    /// budget (the message in `err`). `reclaim` runs at most once, the first
    /// time the product would exceed the budget: it frees memory of the
    /// recorded graph (the bytes released, 0 if nothing could be freed) and the
    /// check runs again before the product is stopped. The caller must turn a
    /// failed reclamation into its own error.
    pub(crate) fn product<'a>(
        &'a self,
        peak: &'a mut (usize, usize),
        err: &'a mut Option<String>,
        reclaim: &'a mut (dyn FnMut() -> usize + Send),
    ) -> impl FnMut(usize, usize, usize) -> bool + Send + 'a {
        self.product_with(tlx_base::heap::is_tracking_active(), peak, err, reclaim)
    }

    fn product_with<'a>(
        &'a self,
        tracking_active: bool,
        peak: &'a mut (usize, usize),
        err: &'a mut Option<String>,
        reclaim: &'a mut (dyn FnMut() -> usize + Send),
    ) -> impl FnMut(usize, usize, usize) -> bool + Send + 'a {
        let mut reclaimed = false;
        move |nodes, edges, reserve_bytes| {
            peak.0 = peak.0.max(nodes);
            peak.1 = peak.1.max(edges);
            let what = || format!("the liveness automaton and product ({nodes} nodes, {edges} edges so far)");
            if let Err(e) = self.check_reserve_with(tracking_active, reserve_bytes, &what) {
                if !reclaimed {
                    reclaimed = true;
                    let freed = reclaim();
                    if freed > 0 {
                        if tracking_active {
                            tlx_base::heap::flush_current_thread();
                        } else {
                            purge();
                        }
                    }
                    if let Err(e) = self.check_reserve_with(tracking_active, reserve_bytes, &what) {
                        *err = Some(e);
                        return false;
                    }
                    return true;
                }
                *err = Some(e);
                return false;
            }
            true
        }
    }
}

/// The resident memory of this process (bytes), if known: on macOS its
/// physical footprint (resident and compressed memory, as Activity Monitor
/// shows), on Linux its anonymous resident memory (the resident set less
/// its file-backed pages). Neither counts the pages of the executable and
/// the shared libraries (9-12 MiB of tlx's own code on Linux): the kernel
/// can drop them at any time and read them again, and they do not grow
/// with the run.
pub fn rss_bytes() -> Option<usize> {
    #[cfg(target_os = "macos")]
    {
        // SAFETY: an all-zero `rusage_info_v2` is a valid value (all its
        // fields are integers), and `proc_pid_rusage` initializes it.
        let mut info: libc::rusage_info_v2 = unsafe { std::mem::zeroed() };
        // SAFETY: `info` is a valid `rusage_info_v2`, the flavor asked for
        // (`RUSAGE_INFO_V2` fills exactly that struct), and the call writes
        // only it.
        let r = unsafe { libc::proc_pid_rusage(libc::getpid(), libc::RUSAGE_INFO_V2, (&mut info as *mut libc::rusage_info_v2).cast()) };
        (r == 0).then_some(info.ri_phys_footprint as usize)
    }
    #[cfg(target_os = "linux")]
    {
        // (statm: size, resident, shared (file-backed and shared memory
        // pages), ... in pages.)
        let statm = std::fs::read_to_string("/proc/self/statm").ok()?;
        let mut f = statm.split_whitespace().skip(1);
        let resident: usize = f.next()?.parse().ok()?;
        let shared: usize = f.next()?.parse().ok()?;
        let pages = resident.saturating_sub(shared);
        // SAFETY: sysconf has no preconditions.
        let page = unsafe { libc::sysconf(libc::_SC_PAGESIZE) };
        (page > 0).then(|| pages * page as usize)
    }
    #[cfg(not(any(target_os = "macos", target_os = "linux")))]
    {
        None
    }
}

/// The physical memory of the process (bytes; 4 GiB if unknown): the
/// machine's, or on Linux the memory limit of the process's control group
/// if that is lower (a container, a systemd unit with `MemoryMax`), as the
/// JVM does for TLC's heap. Without it a run in a container whose limit is
/// below half of the host's memory would take a budget it cannot have and
/// be killed by the kernel instead of spilling.
pub fn physical_bytes() -> usize {
    static PHYS: OnceLock<usize> = OnceLock::new();
    *PHYS.get_or_init(|| {
        let machine = machine_bytes();
        #[cfg(target_os = "linux")]
        if let Some(limit) = cgroup_limit() {
            return machine.min(limit);
        }
        machine
    })
}

/// The physical memory of the machine (bytes; 4 GiB if unknown).
fn machine_bytes() -> usize {
    #[cfg(unix)]
    {
        // SAFETY: sysconf has no preconditions.
        let (pages, page) = unsafe { (libc::sysconf(libc::_SC_PHYS_PAGES), libc::sysconf(libc::_SC_PAGESIZE)) };
        if pages > 0 && page > 0 {
            return (pages as usize).saturating_mul(page as usize);
        }
    }
    #[cfg(windows)]
    {
        #[repr(C)]
        struct MemoryStatusEx {
            dw_length: u32,
            dw_memory_load: u32,
            ull_total_phys: u64,
            ull_avail_phys: u64,
            ull_total_page_file: u64,
            ull_avail_page_file: u64,
            ull_total_virtual: u64,
            ull_avail_virtual: u64,
            ull_avail_extended_virtual: u64,
        }
        #[link(name = "kernel32")]
        extern "system" {
            fn GlobalMemoryStatusEx(lp_buffer: *mut MemoryStatusEx) -> i32;
        }
        // SAFETY: `MemoryStatusEx` is plain-old-data with `dw_length` set to
        // its byte size as required by `GlobalMemoryStatusEx`.
        let mut status: MemoryStatusEx = unsafe { std::mem::zeroed() };
        status.dw_length = std::mem::size_of::<MemoryStatusEx>() as u32;
        if unsafe { GlobalMemoryStatusEx(&mut status) } != 0 && status.ull_total_phys > 0 {
            return usize::try_from(status.ull_total_phys).unwrap_or(usize::MAX);
        }
    }
    4 << 30
}

/// The memory limit of the process's control group (the lowest of its own
/// and its ancestors' within the mounted hierarchy), if any.
#[cfg(target_os = "linux")]
fn cgroup_limit() -> Option<usize> {
    let groups = std::fs::read_to_string("/proc/self/cgroup").ok()?;
    let read = |p: &std::path::Path| std::fs::read_to_string(p).ok();
    cgroup_limit_in(&groups, &read)
}

/// `cgroup_limit` with `/proc/self/cgroup` given as `groups` and files
/// read by `read`: cgroup v2 (`0::/path`, `memory.max` and `memory.high` of the group and its
/// ancestors under /sys/fs/cgroup), else v1 (the `memory` controller's
/// `memory.limit_in_bytes` under /sys/fs/cgroup/memory). "max", and v1's
/// "unlimited" (a page-rounded `i64::MAX`), mean no limit.
#[cfg(any(target_os = "linux", test))]
fn cgroup_limit_in(groups: &str, read: &dyn Fn(&std::path::Path) -> Option<String>) -> Option<usize> {
    use std::path::Path;
    let limit_of = |text: Option<String>| -> Option<usize> {
        let v = text?.trim().parse::<u64>().ok()?;
        (v < 1 << 60).then_some(v as usize)
    };
    // (The group's path, then each ancestor's, up to the mount point.)
    let lowest = |root: &Path, path: &str, file: &str| -> Option<usize> {
        let mut dir = root.join(path.trim_start_matches('/'));
        let mut best: Option<usize> = None;
        loop {
            if let Some(l) = limit_of(read(&dir.join(file))) {
                best = Some(best.map_or(l, |b| b.min(l)));
            }
            if dir == root || !dir.pop() {
                return best;
            }
        }
    };
    let mut v1 = None;
    for line in groups.lines() {
        let mut parts = line.splitn(3, ':');
        let (Some(id), Some(controllers), Some(path)) = (parts.next(), parts.next(), parts.next()) else { continue };
        if id == "0" && controllers.is_empty() {
            // (`memory.high` throttles the group above it: a limit too.)
            let root = Path::new("/sys/fs/cgroup");
            let (max, high) = (lowest(root, path, "memory.max"), lowest(root, path, "memory.high"));
            if let Some(l) = max.into_iter().chain(high).min() {
                return Some(l);
            }
        } else if controllers.split(',').any(|c| c == "memory") {
            v1 = lowest(Path::new("/sys/fs/cgroup/memory"), path, "memory.limit_in_bytes");
        }
    }
    v1
}

/// The default budget: half of the physical memory (docs/scale.md §2.1).
///
/// Not the memory available when the run starts: a run's limits (e.g. when
/// its fingerprint set is full) would then depend on what else happens to
/// run on the machine. Like TLC (whose defaults are fractions of the
/// physical memory), the same run on the same machine gets the same budget.
pub fn default_budget() -> usize {
    physical_bytes() / 2
}

/// Parse a budget (`-maxmem`, `TLX_MAXMEM`): a fraction in (0,1) of the
/// physical memory, or a size: MiB, or with a suffix `K`, `M`, `G` or `T`
/// (powers of 1024; also `KB`, `MiB`, ...; the grammar is shared in
/// `size`). At least 1 MiB.
pub fn parse_budget(v: &str) -> Option<usize> {
    let v = v.trim();
    if let Ok(f) = v.parse::<f64>() {
        if f > 0.0 && f < 1.0 {
            return Some(((physical_bytes() as f64 * f) as usize).max(1 << 20));
        }
    }
    let (digits, suffix) = crate::size::digits_and_suffix(v);
    let n: usize = digits.parse().ok()?;
    let bytes = n.checked_mul(1usize << crate::size::shift_of(suffix)?)?;
    (bytes >= 1 << 20).then_some(bytes)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn budgets() {
        assert_eq!(parse_budget("512"), Some(512 << 20));
        assert_eq!(parse_budget("512M"), Some(512 << 20));
        assert_eq!(parse_budget("8G"), Some(8 << 30));
        assert_eq!(parse_budget("8gib"), Some(8 << 30));
        assert_eq!(parse_budget("2048K"), Some(2 << 20));
        assert_eq!(parse_budget("1"), Some(1 << 20));
        assert_eq!(parse_budget("0.5"), Some(physical_bytes() / 2));
        for bad in ["0", "1.5", "-1", "x", "12Q", "", "100K"] {
            assert_eq!(parse_budget(bad), None, "{bad}");
        }
    }

    #[test]
    fn cgroup_limits() {
        use std::path::Path;
        let files = |fs: &'static [(&'static str, &'static str)]| {
            move |p: &Path| fs.iter().find(|(k, _)| Path::new(k) == p).map(|(_, v)| v.to_string())
        };
        // v2: the lowest limit of the group and its ancestors; "max" is none.
        let fs = files(&[
            ("/sys/fs/cgroup/a/b/memory.max", "max\n"),
            ("/sys/fs/cgroup/a/memory.max", "1073741824\n"),
            ("/sys/fs/cgroup/memory.max", "4294967296\n"),
        ]);
        assert_eq!(cgroup_limit_in("0::/a/b\n", &fs), Some(1 << 30));
        let fs = files(&[("/sys/fs/cgroup/a/memory.max", "1073741824"), ("/sys/fs/cgroup/a/memory.high", "805306368")]);
        assert_eq!(cgroup_limit_in("0::/a\n", &fs), Some(768 << 20));
        assert_eq!(cgroup_limit_in("0::/\n", &files(&[("/sys/fs/cgroup/memory.max", "max")])), None);
        // A container: its group is the namespace root.
        assert_eq!(cgroup_limit_in("0::/\n", &files(&[("/sys/fs/cgroup/memory.max", "536870912")])), Some(512 << 20));
        // v1: the memory controller's line; "unlimited" is a huge number.
        let v1 = "12:pids:/x\n4:cpu,cpuacct:/x\n3:memory:/docker/abc\n";
        let fs = files(&[("/sys/fs/cgroup/memory/docker/abc/memory.limit_in_bytes", "2147483648")]);
        assert_eq!(cgroup_limit_in(v1, &fs), Some(2 << 30));
        let fs = files(&[("/sys/fs/cgroup/memory/docker/abc/memory.limit_in_bytes", "9223372036854771712")]);
        assert_eq!(cgroup_limit_in(v1, &fs), None);
        // Nothing readable: no limit.
        assert_eq!(cgroup_limit_in("0::/a\n", &files(&[])), None);
        assert_eq!(cgroup_limit_in("", &files(&[])), None);
    }

    #[test]
    fn resident_memory() {
        let r = rss_bytes().expect("resident memory");
        assert!(r > 1 << 20, "{r}");
    }

    /// Pressure relief requests allocator purges through the budget's epoch:
    /// the requesting thread purges at once, and a worker purges its own heap
    /// once for each epoch it observes. Nothing is requested or purged while
    /// the budget is unlimited (the zero hot-path cost when unpressured).
    #[cfg_attr(miri, ignore)]
    #[test]
    fn worker_purge_epochs_purge_each_worker_heap_once() {
        if run_isolated("mem::tests::worker_purge_epochs_purge_each_worker_heap_once") {
            return;
        }
        static PURGES: AtomicUsize = AtomicUsize::new(0);
        fn count_purge() {
            PURGES.fetch_add(1, Ordering::Relaxed);
        }
        set_purge(count_purge);
        let purges = || PURGES.load(Ordering::Relaxed);

        // Unlimited: relief never requests a purge, and observing purges none.
        let open = MemBudget::new(usize::MAX);
        assert_eq!(open.purge_epoch(), 0);
        assert!(!WorkerPurge::new(&open).observe(&open));
        assert_eq!(purges(), 0, "nothing to purge within an unlimited budget");

        // Limited, before any request: nothing to do.
        let b = MemBudget::new(1 << 20);
        let mut worker = WorkerPurge::new(&b);
        assert_eq!(b.purge_epoch(), 0);
        assert!(!worker.observe(&b));
        assert_eq!(purges(), 0);

        // A request purges the requesting thread at once.
        b.request_worker_purge();
        assert_eq!(b.purge_epoch(), 1);
        assert_eq!(purges(), 1, "the requesting thread purges at once");
        // The worker purges its own heap once for the epoch it observes.
        assert!(worker.observe(&b), "the worker observes the new epoch");
        assert_eq!(purges(), 2, "the worker purges its own heap");
        assert!(!worker.observe(&b), "each epoch purges once per worker");
        assert_eq!(purges(), 2);
        // A worker that starts at the current epoch has nothing to purge of it.
        let mut later = WorkerPurge::new(&b);
        assert!(!later.observe(&b));
        // Epochs are monotonic, and every worker purges for each one.
        b.request_worker_purge();
        b.request_worker_purge();
        assert_eq!(b.purge_epoch(), 3, "two more requests");
        assert!(worker.observe(&b));
        assert!(later.observe(&b));
        assert_eq!(purges(), 6, "two requests and two workers");
    }

    #[test]
    fn stages() {
        let b = MemBudget::new(1 << 30);
        assert_eq!(b.stage(), Stage::None);
        b.reach(Stage::Frontier);
        b.reach(Stage::Archive);
        assert_eq!(b.stage(), Stage::Frontier);
        assert_eq!(b.used(), 0);
        assert_eq!(b.used_peak(), 0);
        b.sample();
        assert!(b.used() > 1 << 20);
        assert!(b.used_peak() >= b.used());
        assert!(b.try_yield_for_caches());
        assert!(!b.try_yield_for_caches());
        b.reset_cache_yield();
        assert!(b.try_yield_for_caches());
    }

    #[test]
    fn budget_used_and_peak_track_live_allocated_only_after_sample() {
        let b = MemBudget::new(1 << 30);
        let extra = 256 << 20;
        let guard = AnonMmapGuard::add(extra);
        assert_eq!(b.used(), 0, "pre-sample used() must return 0");
        assert_eq!(b.used_peak(), 0, "pre-sample used_peak() must return 0");
        b.sample();
        let after_sample = b.used();
        assert!(after_sample >= extra, "post-sample used() must include live_allocated_bytes()");
        assert!(b.used_peak() >= after_sample);
        drop(guard);
        assert!(b.used_peak() >= extra, "used_peak() must retain earlier peak after release");
    }

    /// Re-run `test_name` in an isolated `--exact` child process so parallel
    /// tests updating global `ANON_MMAP_BYTES` cannot skew exact heap checks.
    fn run_isolated(test_name: &str) -> bool {
        if std::env::args().any(|a| a == "--exact") {
            return false;
        }
        let exe = std::env::current_exe().expect("test binary path");
        let st =
            std::process::Command::new(exe).args(["--exact", test_name, "--nocapture"]).status().expect("spawn isolated mem test child");
        assert!(st.success(), "isolated mem test child failed: {st}");
        true
    }

    struct AnonMmapGuard(usize);
    impl AnonMmapGuard {
        fn add(bytes: usize) -> Self {
            tlx_base::heap::add_anon_mmap(bytes);
            Self(bytes)
        }
        fn release(&mut self) -> usize {
            let bytes = std::mem::take(&mut self.0);
            if bytes > 0 {
                tlx_base::heap::sub_anon_mmap(bytes);
            }
            bytes
        }
    }
    impl Drop for AnonMmapGuard {
        fn drop(&mut self) {
            self.release();
        }
    }

    /// A product over the budget reclaims the recorded graph's memory once
    /// and checks again: once live allocations drop below `limit`, the
    /// product continues; a later reservation over `limit` fails without
    /// reclaiming a second time.
    #[cfg_attr(miri, ignore)]
    #[test]
    fn product_reclaims_once_and_checks_again() {
        if run_isolated("mem::tests::product_reclaims_once_and_checks_again") {
            return;
        }
        let mut recorded = AnonMmapGuard::add(4 << 20);
        let g = RssGuard { budget: 2 << 20, limit: 2 << 20 };
        let (mut peak, mut err) = ((0, 0), None);
        let mut calls = 0;
        {
            let mut reclaim = || {
                calls += 1;
                recorded.release()
            };
            let mut within = g.product_with(true, &mut peak, &mut err, &mut reclaim);
            assert!(within(2, 3, 100), "reclaiming live bytes brings the product under limit");
            // A larger reservation no longer fits: reclamation runs only once,
            // and the check fails with the budget error message.
            assert!(!within(2, 3, 3 << 20));
        }
        assert_eq!(calls, 1, "the recorded graph is reclaimed only once");
        assert_eq!(peak, (2, 3), "the largest product is recorded");
        assert!(err.as_deref().is_some_and(|e| e.starts_with(crate::explore::LIVENESS_MEMORY)));
        assert!(err.as_deref().is_some_and(|e| e.contains("the liveness automaton and product (2 nodes, 3 edges so far)")));
    }

    /// Nothing to reclaim (`-spill off`, or nothing spilled yet): the
    /// product fails with the message of the budget.
    #[test]
    fn product_fails_when_nothing_can_be_reclaimed() {
        let g = RssGuard { budget: 1 << 20, limit: 1 << 20 };
        let (mut peak, mut err) = ((0, 0), None);
        let mut calls = 0;
        {
            let mut reclaim = || {
                calls += 1;
                0
            };
            let mut within = g.product_with(true, &mut peak, &mut err, &mut reclaim);
            assert!(!within(0, 0, 2 << 20));
        }
        assert_eq!(calls, 1);
        assert_eq!(peak, (0, 0));
        assert!(err.as_deref().is_some_and(|e| e.starts_with(crate::explore::LIVENESS_MEMORY)));
        assert!(err.as_deref().is_some_and(|e| e.contains("the liveness automaton and product (0 nodes, 0 edges so far)")));
    }

    #[test]
    fn liveness_limits() {
        assert_eq!(live_limit(usize::MAX, 1 << 30), usize::MAX);
        // Within the budget: the budget.
        assert_eq!(live_limit(128 << 20, 40 << 20), 128 << 20);
        // The process holds most of it already: at least a quarter more.
        assert_eq!(live_limit(128 << 20, 120 << 20), 152 << 20);
        assert_eq!(live_limit(128 << 20, 160 << 20), 192 << 20);
        assert!(live_base() > 1 << 20);
        // Active live-heap tracking omits `LIVE_RSS_SLACK` for recorded
        // liveness; only the OS-RSS fallback and `with_concrete_slack` add it
        // (without inflating past an oversized `recorded`).
        assert_eq!(guard_limit(1 << 20, 512 << 10, 0, true), (512 << 10, 1 << 20));
        assert_eq!(guard_limit(1 << 20, 4 << 20, 0, true), (4 << 20, (4 << 20) + (256 << 10)));
        assert_eq!(guard_limit(1 << 20, 4 << 20, 0, false), (4 << 20, (4 << 20) + LIVE_RSS_SLACK));
        assert_eq!(guard_limit(1 << 20, 4 << 20, 68 << 20, false), (0, 1 << 20));
        let recorded_1m = RssGuard { budget: 1 << 20, limit: guard_limit(1 << 20, 4 << 20, 0, true).1 };
        assert_eq!(recorded_1m.with_concrete_slack_at(4 << 20).limit, (4 << 20) + LIVE_RSS_SLACK);
        assert_eq!(RssGuard { budget: usize::MAX, limit: usize::MAX }.with_concrete_slack_at(4 << 20).limit, usize::MAX);
    }

    #[cfg_attr(miri, ignore)]
    #[test]
    fn live_base_and_check_use_live_heap_when_tracking_active_and_fallback_when_inactive() {
        if run_isolated("mem::tests::live_base_and_check_use_live_heap_when_tracking_active_and_fallback_when_inactive") {
            return;
        }
        static PURGE_CALLS: AtomicUsize = AtomicUsize::new(0);
        fn count_purge() {
            PURGE_CALLS.fetch_add(1, Ordering::Relaxed);
        }
        set_purge(count_purge);

        struct HeapDeltaGuard(usize);
        impl Drop for HeapDeltaGuard {
            fn drop(&mut self) {
                tlx_base::heap::record_dealloc(self.0);
                tlx_base::heap::flush_current_thread();
            }
        }

        // `live_base_with(true)` flushes small thread-local deltas and reads
        // `live_allocated_bytes()` without triggering `purge()`.
        let mmap_bytes = 4 << 20;
        let _mmap_guard = AnonMmapGuard::add(mmap_bytes);
        tlx_base::heap::record_alloc(128 << 10);
        let _small_guard = HeapDeltaGuard(128 << 10);
        let base = live_base_with(true);
        assert_eq!(base, mmap_bytes + (128 << 10));
        assert_eq!(PURGE_CALLS.load(Ordering::Relaxed), 0, "live_base_with(true) must not call purge()");

        // Recorded liveness at `-maxmem 1M` with active tracking allows only
        // `budget / 4` (256 KiB) above `base` and refuses a 2 MiB product
        // reservation, while concrete replay (`with_concrete_slack_at`) allows
        // `LIVE_RSS_SLACK` working headroom.
        let recorded_1m = RssGuard { budget: 1 << 20, limit: guard_limit(1 << 20, base, 0, true).1 };
        assert!(recorded_1m.check_reserve_with(true, 2 << 20, &|| "recorded 2M reserve".into()).is_err());
        assert!(recorded_1m.with_concrete_slack_at(base).check_reserve_with(true, 2 << 20, &|| "concrete 2M working".into()).is_ok());
        assert_eq!(PURGE_CALLS.load(Ordering::Relaxed), 0);

        // Well below `limit - TLS_SLACK`, `check_reserve_with(true, 0, ...)`
        // skips TLS flush and does not call `purge()`.
        let loose = RssGuard { budget: base + (2 << 20), limit: base + (2 << 20) };
        tlx_base::heap::record_alloc(64 << 10);
        let mut extra_alloc = 64 << 10;
        assert!(loose.check_reserve_with(true, 0, &|| "loose".into()).is_ok());
        assert_eq!(tlx_base::heap::live_allocated_bytes(), base, "fast path well below limit - TLS_SLACK must not flush local delta");
        assert_eq!(PURGE_CALLS.load(Ordering::Relaxed), 0);

        // Within `TLS_SLACK` of `limit`, `check_reserve_with(true, 0, ...)`
        // flushes the calling thread's delta and rejects once flushed usage
        // exceeds `limit`.
        let tight = RssGuard { budget: base + (32 << 10), limit: base + (32 << 10) };
        let err = tight.check_reserve_with(true, 0, &|| "tight product".into()).expect_err("flushed live usage exceeds limit");
        assert!(err.starts_with(crate::explore::LIVENESS_MEMORY), "{err}");
        assert!(err.contains("tight product"), "{err}");
        assert_eq!(PURGE_CALLS.load(Ordering::Relaxed), 0);

        // A small deallocation below `TLS_SLACK` is also flushed near `limit`
        // so `check_reserve_with(true, 0, ...)` recovers without calling `purge()`.
        tlx_base::heap::record_dealloc(48 << 10);
        extra_alloc -= 48 << 10;
        assert!(tight.check_reserve_with(true, 0, &|| "tight product".into()).is_ok());
        assert_eq!(tlx_base::heap::live_allocated_bytes(), base + extra_alloc);
        assert_eq!(PURGE_CALLS.load(Ordering::Relaxed), 0);

        // An upcoming reservation that crosses `limit` flushes and rejects
        // even while current live allocations fit comfortably.
        assert!(loose.check_reserve_with(true, 2 << 20, &|| "reserve".into()).is_err());
        assert_eq!(PURGE_CALLS.load(Ordering::Relaxed), 0);
        tlx_base::heap::record_dealloc(extra_alloc);
        tlx_base::heap::flush_current_thread();

        // When `limit < TLS_SLACK`, `limit.saturating_sub(TLS_SLACK) == 0`
        // must still flush small positive deltas cleanly.
        drop(_small_guard);
        drop(_mmap_guard);
        assert_eq!(tlx_base::heap::live_allocated_bytes(), 0);
        tlx_base::heap::record_alloc(16 << 10);
        let _tiny_guard = HeapDeltaGuard(16 << 10);
        let tiny_limit = RssGuard { budget: 8 << 10, limit: 8 << 10 };
        assert!(tiny_limit.check_reserve_with(true, 0, &|| "tiny".into()).is_err());
        assert_eq!(PURGE_CALLS.load(Ordering::Relaxed), 0);

        // Inactive tracking falls back to `purge()` + OS `rss_bytes()`.
        let touched = std::hint::black_box(vec![1u8; 2 << 20]);
        assert!(live_base_with(false) >= (2 << 20), "live_base_with(false) must read OS RSS");
        assert_eq!(PURGE_CALLS.load(Ordering::Relaxed), 1, "live_base_with(false) must invoke purge()");
        drop(std::hint::black_box(touched));
    }
}
