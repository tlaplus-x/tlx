#!/usr/bin/env python3
"""Run TLC on a model and print its statistics as JSON; also the helpers
shared by the other scripts (running TLC, parsing TLC/tlx output).

usage: scripts/tlc.py SPEC.tla [-config X.cfg] [-workers N] [extra TLC args...]

Environment:
  TLX_JAVA   the java executable (default /opt/homebrew/opt/openjdk@21/bin/java)

Conventions shared by the scripts (see docs/configuration.md):
  -j N        parallel jobs (default DEFAULT_JOBS)
  --filter S  only corpus models whose id contains S
  --timeout S per-run timeout in seconds
  --extra=A   extra tlx arguments (write `--extra=-compile`: the value starts with '-')
"""
import argparse
import tempdirs

import contextlib, json, os, re, shutil, sys, threading

from tlxlib import ROOT, TP, CLASSPATH_DIRS, run_proc, check_tlc_model, model_cwd

JAVA = os.environ.get("TLX_JAVA", "/opt/homebrew/opt/openjdk@21/bin/java")
CLASSPATH = os.pathsep.join([os.path.join(TP, "tla2tools.jar"),
                             os.path.join(CLASSPATH_DIRS[0], "modules.jar"),
                             *CLASSPATH_DIRS[1:]])

# Sanitizer runtimes preloaded into the driver that runs the generated C
# (docs/testing.md section 11) must not reach a JVM: the JVM's own signal
# handling and alternate signal stack conflict with the Clang ASan runtime.
PRELOAD_VARS = ("LD_PRELOAD", "DYLD_INSERT_LIBRARIES")


def jvm_env(environ=None):
    """The environment of a TLC JVM launch: `environ` (default: this
    process's) without the sanitizer runtimes preloaded into the driver."""
    env = dict(os.environ if environ is None else environ)
    for name in PRELOAD_VARS:
        env.pop(name, None)
    return env


# "Temporal property P was violated." / "Temporal properties P and Q were
# violated." / "Temporal properties P, Q, and R were violated." / "Temporal
# properties were violated." (naming none). Groups: 2 = a single name,
# 3 = the "and"-joined list (possibly empty).
TEMPORAL_VIOLATED = re.compile(r"Error: Temporal propert(y (\S+) was|ies (.+ )?were) violated")


def run_tlc(spec, args, timeout=None, features=(), scratch=False, *, cwd=None, allow_local_heavy=False):
    """Run TLC on `spec` from `cwd` (default: the spec's directory); with
    `scratch`, from a copy of that directory (for specs that write files, e.g.
    CSVWrite)."""
    out, rc, wall = run_tlc_raw(spec, args, timeout, features, scratch, cwd=cwd,
                                allow_local_heavy=allow_local_heavy)
    return parse(out, wall, rc)


def run_tlc_raw(spec, args, timeout=None, features=(), scratch=False, *, cwd=None, allow_local_heavy=False):
    """Run TLC as run_tlc: its output (stdout and stderr), exit code and
    wall time. `cwd` also names the main module for TLC (relative to it)."""
    spec = os.path.abspath(spec)
    args = list(args)
    if "--allow-local-heavy" in args:
        args.remove("--allow-local-heavy")
        allow_local_heavy = True
    run_dir = cwd or os.path.dirname(spec)
    # (TLC looks the main module up relative to its working directory and the
    # `-I` directories, so a run outside the spec's own directory names it by
    # its path there - what upstream's Examples CI does from the Examples root.)
    cmd = tlc_cmd(spec, args, features, module=os.path.relpath(spec, run_dir))
    check_tlc_model(cmd, run_dir, allow_local_heavy=allow_local_heavy)
    with scratch_dir(run_dir if scratch else None) as staged:
        p = run_proc(cmd, cwd=staged or run_dir, timeout=timeout,
                     allow_local_heavy=allow_local_heavy, env=jvm_env())
    return p.stdout + p.stderr, p.returncode, p.wall


# The JVM options of every TLC run (besides the class path and -D flags).
JVM_OPTS = ["-XX:+UseParallelGC", "-Xss16m"]


def metadir():
    """TLC's -metadir (states directory) for this thread's runs (corpus.py
    runs several TLC processes at a time from its threads: each needs its
    own, or their disk queues and checkpoints collide)."""
    return os.path.join(ROOT, "target", "tlc-states", f"{os.getpid()}-{threading.get_ident()}")


def tlc_cmd(spec, args, features=(), jvm_extra=(), state_dir=None, module=None):
    """The command line of a TLC run on `spec` (run from its directory);
    `jvm_extra`: further JVM options (e.g. -D properties). `module`: the main
    module argument TLC is given, relative to the directory the run starts in
    (default: the spec's file name, for a run from the spec's own directory)."""
    flags = ["-Dtlc2.tool.impl.Tool.cdot=true"] if "action composition" in features else []
    return [JAVA, *JVM_OPTS, *flags, *jvm_extra, "-cp", CLASSPATH, "tlc2.TLC",
            "-cleanup", "-noGenerateSpecTE", "-metadir", state_dir or metadir(), *args,
            module or os.path.basename(spec)]


@contextlib.contextmanager
def scratch_dir(src):
    """A temporary copy of directory `src` (None: no directory)."""
    if src is None:
        yield None
        return
    with tempdirs.TemporaryDirectory(prefix="tlx-scratch-") as tmp:
        dst = os.path.join(tmp, os.path.basename(src))
        shutil.copytree(src, dst)
        yield dst


@contextlib.contextmanager
def model_scratch_dir(m):
    """The working directory of one run of model `m`.

    A model that writes files gets a temporary copy of its spec directory, so
    concurrent runs of one model do not collide and the shared checkout (and the
    corpus root) stays untouched; every other model runs in the directory its
    inputs are relative to (`tlxlib.model_cwd`): its own directory, or the
    corpus root for a model that names its inputs relative to that.
    """
    run_dir = model_cwd(m)  # refuses `"cwd": "root"` together with a staged copy
    if not m.get("scratch"):
        yield run_dir
        return
    with scratch_dir(run_dir) as cwd:
        yield cwd


def untool(out):
    """The plain output of a run with -tool: messages unwrapped, errors and
    warnings prefixed as without -tool."""
    prefix = {"1": "Error: ", "3": "Warning: "}
    out = re.sub(r"@!@!@STARTMSG \d+:(\d) @!@!@\n", lambda m: prefix.get(m.group(1), ""), out)
    return re.sub(r"@!@!@ENDMSG \d+ @!@!@\n", "", out)


def compile_fallback(out):
    """Whole-model fallback is a broken compiled run, even when its verdict is correct."""
    match = re.search(r"(?im)^.*compile:.*(?:IR verification failed|interpreting (?:the )?model|checking with the interpreter).*$", out)
    return match.group(0).strip() if match else None


# A failure of the machine TLC ran on, not of the model: the disk-backed state
# queue filled the filesystem (TLC's default fingerprint set spills to disk, so
# a huge model can outgrow the disk). TLC prints it as an `Error:` line, so it
# used to be parsed as a model error and stored as one in the TLC baseline store
# (2026-10-10). A killed JVM says nothing about the model either and already
# lands in the "unknown" branch below. The reason is kept as `infra`; the result
# becomes the vocabulary's existing "no usable engine output" value, which
# `contract.classify` counts as an infrastructure failure.
MACHINE_FAILURES = (
    (re.compile(r"when writing the disk \(StatePoolWriter\.run\)"), "disk full"),
    (re.compile(r"No space left on device"), "disk full"),
)


def machine_failure(out):
    """The machine failure that ended a TLC run, or None for a model outcome."""
    return next((reason for pattern, reason in MACHINE_FAILURES if pattern.search(out)), None)


# Error classes of a failed run (`parse` field `error_class`): the startup
# rejections (`tautology`, `config`, `assume`, `sany`) and the runtime
# evaluation errors (`assert`, `runtime`). TLC and tlx -tool outputs carry
# TLC's message codes; plain outputs are classified by their standard lines and
# exit status. A startup rejection must never be accepted as a runtime error.
STARTUP_ERROR_CLASSES = ("tautology", "config", "assume", "sany")
_TOOL_MESSAGE = re.compile(r"@!@!@STARTMSG (\d+):(\d) @!@!@")
_EXPLORED_LINE = re.compile(r"\d[\d,]* states generated, \d[\d,]* distinct states found|While working on the initial state|Finished computing initial states")
_SANY_CODES = frozenset((3002,))
_CONFIG_CODES = frozenset((2222, 2223, 2224, 2225, 2226, 2227, 2228, 2229, 2230, 2231, 2232, 2233, 2237,
                           2244, 2245, 2272, 2281))
_INIT_STARTED = re.compile(
    r"Computing initial states|Finished computing initial states|Computed [\d,]+ initial states"
    r"|While working on the initial state|\d[\d,]* states generated, \d[\d,]* distinct states found|Progress\("
    r"|The number of states generated:|Simulation using seed")


def pre_init(out):
    """Whether the failure happened before initial-state computation started.

    Kept separately from `error_class`: a constant-level startup evaluation
    error and an error after Init or during the search can share the `runtime`
    class, but only the former is a pre-Init rejection."""
    text = untool(out or "")
    return not bool(_INIT_STARTED.search(text))


def error_class(out, rc=None):
    """The error class of a failed run's output (None for a successful run).

    TLC's diagnostic replay leaks code 2280 (an undefined identifier) with
    exit 151/150 after initial states were generated (docs/compat.md D-27);
    that is a mid-search evaluation error, not a startup config/SANY rejection.
    A config `<-` substitution error wraps 2280 inside 2281, so it stays config.
    """
    raw = out or ""
    codes = {int(m.group(1)) for m in _TOOL_MESSAGE.finditer(raw)}
    text = untool(raw)
    if rc == 0 and "Error:" not in text and ("Model checking completed. No error has been found." in text
                                              or "Simulation using seed" in text):
        return None
    explored = bool(_EXPLORED_LINE.search(text))
    d27_leak = ((2280 in codes or "In evaluation, the identifier" in text)
                and 2281 not in codes and "configuration file substitutes" not in text.lower())
    if d27_leak and (rc in (150, 151) or explored):
        return "runtime"
    if rc == 77 or 2253 in codes or re.search(r"Temporal formula is (?:a tautology|trivially true)", text):
        return "tautology"
    if (rc == 153 or 2104 in codes or 2105 in codes
            or re.search(r"\bAssumption\b.*\bis false\.", text) or "Evaluating assumption" in text):
        return "assume"
    if rc == 14 or 2132 in codes or re.search(r"Assert evaluated to FALSE|The first argument of Assert", text):
        return "assert"
    if (bool(codes & _SANY_CODES)
            or re.search(r"Parsing or semantic analysis failed|Semantic errors:|\*\*\*Parse Error\*\*\*"
                         r"|Fatal errors while parsing|Parsing the configuration failed", text)):
        return "sany"
    if (rc == 151 or bool(codes & _CONFIG_CODES)
            or re.search(r"is trivially false|is equal to FALSE|did not specify the initial state predicate"
                         r"|did not specify the next state predicate|is a constant-level formula"
                         r"|cannot be a constant|Cannot find the next-state relation"
                         r"|The constant parameter .* is not assigned a value by the configuration file"
                         r"|specified in the configuration file\s+is not defined in the specification"
                         r"|The configuration file substitutes", text)):
        return "runtime" if explored else "config"
    if rc == 150:
        return "sany"
    return "runtime"


def parse(out, wall, rc):
    raw = out
    out = untool(out)
    r = {"wall_s": round(wall, 3), "exit": rc}
    if version := re.search(r"(?m)^TLC2? Version (.+)$", out):
        r["tlc_version"] = version.group(1)
    # (The last statistics: progress reports come before.)
    if m := ([None] + list(re.finditer(r"([\d,]+) states generated, ([\d,]+) distinct states found, ([\d,]+) states left on queue", out)))[-1]:
        r["generated"], r["distinct"], r["left"] = (int(x.replace(",", "")) for x in m.groups())
    elif m := re.search(r"The number of states generated: ([\d,]+)\nSimulation using seed", out):
        r["generated"] = int(m.group(1).replace(",", ""))
    if m := re.search(r"The depth of the complete state graph search is (\d+)", out):
        r["depth"] = int(m.group(1))
    # tlx's default mode names the optimizations it applied (docs/usage.md
    # section 6.3); the counts of such a run are not TLC's, and
    # contract.compare refuses to compare them with a TLC oracle.
    if m := re.search(r"(?m)^Optimizations: (.*?)\.?$", out):
        text = m.group(1)
        r["optimizations"] = [] if text.startswith("none applicable") else [x.strip() for x in re.split(r",\s+(?![^()]*\))", text)]
    if m := re.search(r"(?m)^Lean output: .*?\(not verified; (.*?)\)\.?$", out):
        coverage = m.group(1)
        r["lean_coverage"] = coverage
        r["fresh_alloc_symmetry"] = "fresh-slot allocator orbit-symmetry" in coverage
    if m := re.search(r"Finished computing initial states: ([\d,]+) distinct state", out):
        r["init"] = int(m.group(1).replace(",", ""))
    if m := re.search(r"Error: Invariant (\S+|line .+? of module \S+) is violated", out):
        r["result"], r["violated"] = "safety failure", m.group(1)
    elif re.search(r"Error: Deadlock reached", out):
        r["result"] = "deadlock"
    elif m := re.search(r"Error: Action property (\S+|line .+? of module \S+) is violated", out):
        r["result"], r["violated"] = "property failure", m.group(1)
    elif m := TEMPORAL_VIOLATED.search(out):
        r["result"], r["violated"] = "liveness failure", m.group(2) or (m.group(3) or "").strip() or None
    elif m := re.search(r"Error: Property (.+) is violated by the initial state", out):
        r["result"], r["violated"] = "init property failure", m.group(1)
    elif m := re.search(r"Error: Postcondition (\S+) at .* is false", out):
        r["result"], r["violated"] = "postcondition failure", m.group(1)
    elif m := re.search(r"Error: The _POSSIBLE predicate (\S+) at .* was never witnessed", out):
        r["result"], r["violated"] = "postcondition failure", m.group(1)
    elif "Model checking completed. No error has been found." in out or ("Simulation using seed" in out and "Error:" not in out):
        r["result"] = "success"
    elif (infra := machine_failure(out)) is not None:
        # (Before the generic `Error:` branch: this `Error:` line is TLC saying
        # the machine failed, not the model. A violation found first still wins,
        # because every verdict branch above is tested first.)
        r["result"], r["infra"] = "unknown", infra
        r["error"] = out[out.index("Error:"):][:500] if "Error:" in out else out[-500:]
    elif "Error:" in out:
        r["result"] = "error"
        r["error"] = out[out.index("Error:"):][:500]
    else:
        r["result"] = "unknown"
        # (E.g. a JVM out of memory or killed: the end of the output says why.)
        r["error"] = out[-500:]
    if r.get("result") == "error":
        r["error_class"] = error_class(raw, rc)
        r["pre_init"] = pre_init(raw)
    if fallback := compile_fallback(out):
        r.update(result="compile failure", error=fallback)
        r.pop("error_class", None)
        r.pop("pre_init", None)
    if r.get("result") in ("safety failure", "deadlock", "property failure", "init property failure"):
        states = re.findall(r"(?m)^State \d+:", out)
        if states:
            r["trace_length"] = len(states)
    return r


def build_parser():
    """The execution parser: positional SPEC.tla, then verbatim TLC arguments."""
    parser = argparse.ArgumentParser(
        prog="tlc.py",
        description=__doc__,
        formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("spec", metavar="SPEC.tla", help="TLA+ specification to run TLC on")
    parser.add_argument("--allow-local-heavy", action="store_true",
                        help="permit a heavy TLC run on a local machine (cloud hosts set TLX_CLOUD_HOST)")
    parser.add_argument("tlc_args", nargs=argparse.REMAINDER, metavar="TLC_ARG",
                        help="TLC arguments forwarded verbatim")
    return parser


def main(argv=None):
    parser = build_parser()
    args, extra = parser.parse_known_args(argv)
    if extra:
        parser.error("unrecognized arguments: " + " ".join(extra))
    print(json.dumps(run_tlc(args.spec, args.tlc_args, allow_local_heavy=args.allow_local_heavy)))
    return 0


if __name__ == "__main__":
    sys.exit(main())
