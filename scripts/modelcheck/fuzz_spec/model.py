"""State-fuzzer generation and execution bounds."""

MODES = ("interp", "compile", "paranoid", "w4", "recover", "default", "simulate")
# The exit status of a run ended right after a checkpoint (TLX_CHECKPOINT_ABORT).
ABORT_EXIT = 134
SAFETY = ("safety failure", "deadlock", "property failure", "init property failure")
UNIVERSE_CAP = 20000      # product of the variables' shape sizes
FILTER_TIMEOUT = 8        # seconds of the first (interpreter) run: longer specs are "too big"
TLC_TIMEOUT = 60
CONSTANTS_LINE = "CONSTANTS m1 = m1 m2 = m2 m3 = m3"

import copy
from dataclasses import dataclass, field
from modelcheck.fuzz_expr.node import Node


@dataclass
class Action:
    name: str
    param: tuple = None         # (name, type, set Node)
    inner: tuple = None         # (name, type, set Node): \E name \in set around the updates
    guards: list = field(default_factory=list)
    updates: dict = field(default_factory=dict)    # var -> ("eq" | "in", Node)
    ite: tuple = None           # (condition Node, {var: ("eq" | "in", Node)}): IF c THEN updates ELSE these
    order: list = field(default_factory=list)      # the updated variables, in conjunct order
    unchanged_style: str = "UNCHANGED"
    inst_same: bool = False     # the instance's variable unchanged as I!Same
    # Apply the updates through an action-level function (#471). The tuple is
    # either ("inline", binders, domain Node, arg Nodes) for `[b \in D |-> ...][a]`
    # or ("named", name, binders, domain Node, arg Nodes) for a module-level
    # `Name[b \in D] == ...` (`DefKind::Fn`). The binders are fresh names and the
    # domain and arguments are closed literals, so shrinking the state variables
    # never leaves a dangling reference in the wrapper.
    fn_app: tuple = None
    fn_app_guard: bool = False  # a counted disjunctive guard is an inline FnApp
    # Emit the update conjuncts before the guards: a probe whose guard reads a
    # primed variable must assign it first (TLA+ conjunction order).
    updates_first: bool = False



@dataclass
class Spec:
    name: str
    vars: list                  # [(name, type)]
    init: dict                  # var -> ("eq" | "in", Node)
    actions: list
    invariants: list = field(default_factory=list)      # [(name, Node)]
    typeok: bool = False
    aprops: list = field(default_factory=list)          # [(name, kind "box" | "action", Node)]
    constraint: Node = None
    aconstraint: Node = None
    view: Node = None
    symmetry: list = None                               # model values
    live: tuple = None                                  # (kind, P, Q)
    fairness: list = field(default_factory=list)        # [(WF | SF, action index | None (Next))]
    raw_fairness: list = field(default_factory=list)    # literal fairness conjuncts (adversarial subscripts)
    raw_properties: list = field(default_factory=list)  # [(name, body)] compound/labelled PROPERTY definitions
    deadlock: bool = True
    ok_guards: bool = True
    pool: list = field(default_factory=list)            # the strings, in intern order
    features: dict = field(default_factory=dict)
    consts: list = field(default_factory=list)          # [(name, type, cfg value)]: CONSTANT name, cfg name = value
    overrides: list = field(default_factory=list)       # [(name, type, value, alternative)]: cfg name <- nameAlt
    instance: tuple = None                              # (variable, type): I == INSTANCE <name>_lib WITH w <- variable
    variant: str = None                                 # the key of the mode variants (the generated name)
    defs: list = field(default_factory=list)            # extra module-level definitions (dedicated probe families)
    init_extra: list = field(default_factory=list)      # extra Init conjuncts (dedicated probe families)

    def clone(self):
        s = copy.copy(self)
        s.vars = list(self.vars)
        s.init = dict(self.init)
        s.actions = [copy.copy(a) for a in self.actions]
        for a in s.actions:
            a.guards, a.updates, a.order = list(a.guards), dict(a.updates), list(a.order)
            a.ite = (a.ite[0], dict(a.ite[1])) if a.ite else None
        s.invariants, s.aprops, s.fairness = list(self.invariants), list(self.aprops), list(self.fairness)
        s.raw_fairness, s.raw_properties = list(self.raw_fairness), list(self.raw_properties)
        s.consts, s.overrides = list(self.consts), list(self.overrides)
        s.defs = list(self.defs)
        s.init_extra = list(self.init_extra)
        s.symmetry = list(self.symmetry) if self.symmetry else None
        s.features = dict(self.features)
        return s

    def var_type(self, v):
        return dict(self.vars)[v]



def fair_set_constant(a):
    return a.param is None or not any(n.startswith("v") for n in a.param[2].free)
