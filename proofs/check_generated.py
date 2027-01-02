#!/usr/bin/env python3
"""Explicitly verify generated rule certificates; never called by tlx check."""

import argparse
from concurrent.futures import ThreadPoolExecutor
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile
import threading


ROOT = Path(__file__).resolve().parent.parent
SUPPORTED_NAMESPACES = (
    "GeneratedHistory",
    "GeneratedOrdered",
    "GeneratedErasure",
    "GeneratedAge",
    "GeneratedAgeHistory",
    "GeneratedLength",
    "GeneratedField",
    "GeneratedPipeline",
    "GeneratedEquivSymmetry",
    "GeneratedSubgroupSymmetry",
    "GeneratedChooseSymmetry",
    "GeneratedKeyedChooseSymmetry",
    "GeneratedFreshAllocSymmetry",
    "GeneratedNested",
    "GeneratedLive",
    "GeneratedErasedEquivSymmetry",
    "GeneratedThresholdCounter",
    "GeneratedFieldSymmetry",
    "GeneratedThresholdSymmetry",
    "GeneratedTemporalSymmetry",
    "GeneratedTemporalSubgroupSymmetry",
    "GeneratedPartialTemporalSymmetry",
    "GeneratedPartialTemporalSubgroupSymmetry",
    "GeneratedErasedTemporal",
    "GeneratedConfluence",
    "GeneratedConfluenceSymmetry",
    "GeneratedSweepLine",
    "GeneratedDerivedState",
    "GeneratedSequentialProjection",
    "GeneratedSequentialSymmetry",
    "GeneratedMessageCount",
    "GeneratedMessageCountSymmetry",
    "GeneratedMessageCountTemporalSymmetry",
    "GeneratedStubbornPor",
)
# Representative tracked specifications covering every supported generated
# certificate namespace when check_generated.py is invoked without explicit files.
DEFAULT_CASES = (
    ("GeneratedErasure", "check", "proofs/symmetry/Erased.tla", None, ("-interp", "-optimize", "-noautosymmetry"), (0,)),
    ("GeneratedErasure", "check", "proofs/symmetry/ErasedRecordFields.tla", None, ("-interp", "-optimize", "-noautosymmetry"), (0,)),
    ("GeneratedErasure", "check", "proofs/symmetry/ErasedNestedRecordFields.tla", None, ("-interp", "-optimize", "-noautosymmetry"), (0,)),
    ("GeneratedHistory", "check", "proofs/history/Feedback.tla", None, ("-interp", "-optimize", "-noautosymmetry"), (0,)),
    (
        "GeneratedOrdered",
        "check",
        "crates/tlx-cli/tests/fixtures/optimization_ordered/HiddenAnchor.tla",
        "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n",
        ("-interp", "-optimize", "-noautosymmetry"),
        (12,),
    ),
    ("GeneratedAge", "check", "proofs/age/FilteredAge.tla", None, ("-interp", "-optimize", "-noautosymmetry"), (0,)),
    ("GeneratedAgeHistory", "check", "proofs/age/DependentHistory.tla", None, ("-interp", "-optimize", "-noautosymmetry"), (0,)),
    ("GeneratedLength", "check", "proofs/length/Length.tla", None, ("-interp", "-optimize", "-noautosymmetry"), (0,)),
    ("GeneratedField", "check", "proofs/field/Phase.tla", None, ("-interp", "-optimize", "-noautosymmetry"), (0,)),
    ("GeneratedPipeline", "optimize", "proofs/counter/Counter.tla", None, (), (0,)),
    ("GeneratedEquivSymmetry", "check", "proofs/symmetry/Keyed.tla", None, ("-interp",), (0,)),
    ("GeneratedEquivSymmetry", "check", "proofs/symmetry/KeyedSeven.tla", None, ("-interp",), (0,)),
    ("GeneratedEquivSymmetry", "check", "proofs/symmetry/ProductLarge.tla", None, ("-interp",), (0,)),
    ("GeneratedEquivSymmetry", "check", "proofs/symmetry/DeclaredProduct.tla", None, ("-interp",), (0,)),
    ("GeneratedEquivSymmetry", "check", "proofs/symmetry/TupleView.tla", None, ("-interp", "-noproject"), (0,)),
    ("GeneratedEquivSymmetry", "check", "proofs/symmetry/KeyValMaps.tla", None, ("-interp",), (0,)),
    ("GeneratedEquivSymmetry", "check", "proofs/symmetry/CfgValueOverride.tla", None, ("-interp",), (0,)),
    ("GeneratedEquivSymmetry", "check", "proofs/symmetry/FixedAtomSubsets.tla", None, ("-interp",), (0,)),
    ("GeneratedEquivSymmetry", "check", "proofs/symmetry/ExtremumFolds.tla", None, ("-interp",), (0,)),
    ("GeneratedEquivSymmetry", "check", "proofs/symmetry/IntScalarset.tla", None, ("-interp",), (0,)),
    ("GeneratedEquivSymmetry", "check", "proofs/symmetry/PartialPointerTree.tla", None, ("-interp",), (0,)),
    (
        "GeneratedEquivSymmetry",
        "check",
        "proofs/symmetry/PartialPointerTree.tla",
        "CONSTANTS\n  Vals = {v1, v2, v3}\n  MaxNode = 3\n  KeyMax = 2\n  Nil = Nil\n"
        "INIT Init\nNEXT Next\nINVARIANTS\n  TypeOk\n  ChildKeysValid\nCONSTRAINT TypeOk\nCHECK_DEADLOCK FALSE\n",
        ("-interp",),
        (0,),
    ),
    ("GeneratedSubgroupSymmetry", "check", "proofs/symmetry/CoupledClientKey.tla", None, ("-interp",), (0,)),
    ("GeneratedSubgroupSymmetry", "check", "proofs/symmetry/CoupledIntKey.tla", None, ("-interp",), (0,)),
    (
        "GeneratedSubgroupSymmetry",
        "check",
        "proofs/symmetry/CoupledClientKey.tla",
        'CONSTANTS\n  Client = {"c1", "c2", "c3"}\n  Key = {"k1", "k2", "k3"}\n'
        '  c1 = "c1"\n  c2 = "c2"\n  c3 = "c3"\n  k1 = "k1"\n  k2 = "k2"\n  k3 = "k3"\n'
        "INIT Init\nNEXT Next\nINVARIANTS\n  TypeOK\n  PrimaryOwnership\n  MutualExclusion\nCHECK_DEADLOCK FALSE\n",
        ("-interp",),
        (0,),
    ),
    ("GeneratedSubgroupSymmetry", "check", "proofs/symmetry/RingAut.tla", None, ("-interp",), (0,)),
    ("GeneratedTemporalSymmetry", "check", "proofs/symmetry/TemporalKeyed.tla", None, ("-interp",), (0,)),
    ("GeneratedTemporalSubgroupSymmetry", "check", "proofs/symmetry/TemporalSubgroup.tla", None, ("-interp",), (0,)),
    ("GeneratedPartialTemporalSymmetry", "check", "proofs/symmetry/PartialTemporalKeyed.tla", None, ("-interp",), (0,)),
    ("GeneratedPartialTemporalSubgroupSymmetry", "check", "proofs/symmetry/PartialTemporalSubgroup.tla", None, ("-interp",), (0,)),
    ("GeneratedErasedTemporal", "check", "proofs/symmetry/ErasedTemporalScratch.tla", None, ("-interp", "-optimize", "-noautosymmetry"), (0,)),
    ("GeneratedErasedEquivSymmetry", "check", "proofs/symmetry/TupleView.tla", None, ("-interp",), (0,)),
    ("GeneratedErasedEquivSymmetry", "check", "proofs/symmetry/TupleViewErased.tla", None, ("-interp",), (0,)),
    ("GeneratedChooseSymmetry", "check", "proofs/symmetry/ChooseSym.tla", None, ("-interp",), (0,)),
    ("GeneratedKeyedChooseSymmetry", "check", "proofs/symmetry/KeyedFdChoose.tla", None, ("-compile",), (0,)),
    ("GeneratedFreshAllocSymmetry", "check", "proofs/symmetry/FreshAllocChoose.tla", None, ("-interp", "-optimize"), (0,)),
    ("GeneratedNested", "check", "proofs/ordered/Nested.tla", None, ("-interp", "-optimize", "-noautosymmetry"), (0,)),
    ("GeneratedLive", "check", "proofs/ordered/LiveVersions.tla", None, ("-interp", "-optimize", "-noautosymmetry"), (0,)),
    ("GeneratedErasedEquivSymmetry", "check", "proofs/symmetry/Erased.tla", None, ("-interp", "-optimize"), (0,)),
    ("GeneratedErasure", "check", "proofs/symmetry/Override.tla", None, ("-interp", "-optimize", "-noautosymmetry"), (0,)),
    (
        "GeneratedErasure",
        "check",
        "proofs/symmetry/Override.tla",
        "CONSTANTS Proc = {p1, p2, p3}\n          B <- Le\n          Ok <- Bound\n          Nat <- SmallNat\n"
        "INIT Init\nNEXT Next\nCONSTRAINT Inv\nCHECK_DEADLOCK FALSE\n",
        ("-interp", "-optimize", "-noautosymmetry"),
        (0,),
    ),
    ("GeneratedErasedEquivSymmetry", "check", "proofs/symmetry/ErasedMultiKey.tla", None, ("-interp", "-optimize"), (0,)),
    ("GeneratedErasedEquivSymmetry", "check", "proofs/symmetry/ErasedRecordFieldsSym.tla", None, ("-interp", "-optimize"), (0,)),
    ("GeneratedErasedEquivSymmetry", "check", "proofs/symmetry/ErasedNestedRecordFieldsSym.tla", None, ("-interp", "-optimize"), (0,)),
    (
        "GeneratedErasedEquivSymmetry",
        "check",
        "proofs/symmetry/ErasedNestedRecordFieldsSym.tla",
        "CONSTANT Server = {1, 2, 3}\nINIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n",
        ("-interp", "-optimize"),
        (0,),
    ),
    ("GeneratedErasedEquivSymmetry", "check", "proofs/symmetry/TupleViewEquiv.tla", None, ("-interp",), (0,)),
    ("GeneratedThresholdCounter", "check", "proofs/counter/ThresholdProtocol.tla", None, ("-interp", "-optimize", "-noautosymmetry"), (0,)),
    ("GeneratedConfluence", "check", "proofs/confluence/StagedPipeline.tla", None, ("-interp", "-optimize", "-noautosymmetry"), (0,)),
    (
        "GeneratedConfluence",
        "check",
        "proofs/confluence/ConstrainedSetClock.tla",
        "CONSTANTS\n  Proc = {p1, p2, p3}\n  MaxClock = 1\nINIT Init\nNEXT Next\nCONSTRAINT ClockConstraint\nACTION_CONSTRAINT StepConstraint\nINVARIANTS\n  TypeOK\n  ClockBounded\nCHECK_DEADLOCK FALSE\n",
        ("-interp", "-optimize", "-noautosymmetry"),
        (0,),
    ),
    ("GeneratedConfluenceSymmetry", "check", "proofs/confluence/StagedPipeline.tla", None, ("-interp", "-optimize"), (0,)),
    ("GeneratedConfluenceSymmetry", "check", "proofs/confluence/ConstrainedSetClock.tla", None, ("-interp", "-optimize"), (0,)),
    (
        "GeneratedConfluenceSymmetry",
        "check",
        "proofs/confluence/ConstrainedSetClock.tla",
        "CONSTANTS\n  Proc = {1, 2, 3}\n  MaxClock = 1\nINIT Init\nNEXT Next\nCONSTRAINT ClockConstraint\nACTION_CONSTRAINT StepConstraint\nINVARIANTS\n  TypeOK\n  ClockBounded\nCHECK_DEADLOCK FALSE\n",
        ("-interp", "-optimize"),
        (0,),
    ),
    ("GeneratedConfluenceSymmetry", "check", "proofs/symmetry/ConfluenceSubgroup.tla", None, ("-interp", "-optimize"), (0,)),
    ("GeneratedSweepLine", "check", "proofs/sweepline/MonotoneConsensus.tla", None, ("-interp", "-optimize", "-noautosymmetry"), (0,)),
    ("GeneratedSweepLine", "check", "proofs/sweepline/MonotoneConsensus.tla", None, ("-interp", "-optimize"), (0,)),
    (
        "GeneratedSweepLine",
        "check",
        "proofs/sweepline/MonotoneConsensus.tla",
        "CONSTANTS\n  Nodes = {n1, n2}\n  MaxTerm = 1\nINIT Init\nNEXT Next\nINVARIANTS\n  TypeOK\n  DurableLeVolatile\nCONSTRAINT TypeOK\nCHECK_DEADLOCK FALSE\n",
        ("-interp", "-optimize", "-noautosymmetry"),
        (0,),
    ),
    ("GeneratedSweepLine", "check", "proofs/sweepline/MonotoneBag.tla", None, ("-interp", "-optimize", "-noautosymmetry"), (0,)),
    ("GeneratedFieldSymmetry", "check", "proofs/field/ActionChecks.tla", None, ("-interp", "-optimize"), (0,)),
    (
        "GeneratedFieldSymmetry",
        "check",
        "proofs/field/ActionChecks.tla",
        "INIT Init\nNEXT Next\nINVARIANT Inv\nCONSTANT Actors = {a1, a2, a3}\nCONSTANT Rounds = 2\nCONSTANT Values = {0, 1}\nCHECK_DEADLOCK FALSE\n",
        ("-interp", "-optimize"),
        (0,),
    ),
    (
        "GeneratedThresholdSymmetry",
        "check",
        "proofs/counter/ThresholdProtocol.tla",
        "INIT Init\nNEXT Next\nCONSTANT Actor = {a1, a2, a3}\nINVARIANTS\n  TypeOK\n  EscalatedImpliesRetries\n  DegradedImpliesFailure\nCHECK_DEADLOCK TRUE\n",
        ("-interp", "-optimize"),
        (0,),
    ),
    (
        "GeneratedThresholdSymmetry",
        "check",
        "proofs/counter/ThresholdProtocol.tla",
        "INIT Init\nNEXT Next\nCONSTANT Actor = {a1, a2, a3}\nINVARIANTS\n  TypeOK\n  EscalatedImpliesRetries\n  DegradedImpliesFailure\nCONSTRAINT TypeOK\nCHECK_DEADLOCK TRUE\n",
        ("-interp", "-optimize"),
        (0,),
    ),
    (
        "GeneratedEquivSymmetry",
        "check",
        "proofs/symmetry/Keyed.tla",
        "CONSTANTS Proc = {\"p1\", \"p2\", \"p3\"}\n  Limit = 2\nINIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n",
        ("-interp",),
        (0,),
    ),
    (
        "GeneratedChooseSymmetry",
        "check",
        "proofs/symmetry/ChooseSym.tla",
        "CONSTANT Proc = {\"p1\", \"p2\", \"p3\"}\nINIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n",
        ("-interp",),
        (0,),
    ),
    (
        "GeneratedErasedEquivSymmetry",
        "check",
        "proofs/symmetry/Erased.tla",
        "CONSTANTS Proc = {\"p1\", \"p2\", \"p3\"}\n  Limit = 2\nINIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n",
        ("-interp", "-optimize"),
        (0,),
    ),
    (
        "GeneratedErasedEquivSymmetry",
        "check",
        "proofs/symmetry/ErasedMultiKey.tla",
        "CONSTANT Node = {\"n1\", \"n2\", \"n3\"}\nINIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n",
        ("-interp", "-optimize"),
        (0,),
    ),
    (
        "GeneratedFieldSymmetry",
        "check",
        "proofs/field/ActionChecks.tla",
        "INIT Init\nNEXT Next\nINVARIANT Inv\nCONSTANT Actors = {\"a1\", \"a2\", \"a3\"}\nCONSTANT Rounds = 2\nCONSTANT Values = {0, 1}\nCHECK_DEADLOCK FALSE\n",
        ("-interp", "-optimize"),
        (0,),
    ),
    (
        "GeneratedThresholdSymmetry",
        "check",
        "proofs/counter/ThresholdProtocol.tla",
        "INIT Init\nNEXT Next\nCONSTANT Actor = {\"a1\", \"a2\", \"a3\"}\nINVARIANTS\n  TypeOK\n  EscalatedImpliesRetries\n  DegradedImpliesFailure\nCONSTRAINT TypeOK\nCHECK_DEADLOCK TRUE\n",
        ("-interp", "-optimize"),
        (0,),
    ),
    (
        "GeneratedErasedEquivSymmetry",
        "check",
        "proofs/symmetry/Erased.tla",
        "CONSTANTS Proc = {1, 2, 3}\n  Limit = 2\nINIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n",
        ("-interp", "-optimize"),
        (0,),
    ),
    (
        "GeneratedFieldSymmetry",
        "check",
        "proofs/field/ActionChecks.tla",
        "INIT Init\nNEXT Next\nINVARIANT Inv\nCONSTANT Actors = {0, 1, 2}\nCONSTANT Rounds = 2\nCONSTANT Values = {5, 6}\nCHECK_DEADLOCK FALSE\n",
        ("-interp", "-optimize"),
        (0,),
    ),
    (
        "GeneratedThresholdSymmetry",
        "check",
        "proofs/counter/ThresholdProtocol.tla",
        "INIT Init\nNEXT Next\nCONSTANT Actor = {1, 2, 3}\nINVARIANTS\n  TypeOK\n  EscalatedImpliesRetries\n  DegradedImpliesFailure\nCONSTRAINT TypeOK\nCHECK_DEADLOCK TRUE\n",
        ("-interp", "-optimize"),
        (0,),
    ),
    ("GeneratedDerivedState", "check", "proofs/derived/CachedQuorum.tla", None, ("-interp", "-optimize", "-noautosymmetry"), (0,)),
    ("GeneratedSequentialProjection", "check", "proofs/derived/ZabComposed.tla", "CONSTANT Server = {s1, s2, s3}\nINIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n", ("-interp", "-optimize", "-noautosymmetry"), (0,)),
    ("GeneratedSequentialProjection", "check", "proofs/derived/ZabComposed.tla", "CONSTANT Server = {s1, s2, s3}\nINIT Init\nNEXT Next\nINVARIANT Inv\nCONSTRAINT Inv\nCHECK_DEADLOCK FALSE\n", ("-interp", "-optimize", "-noautosymmetry"), (0,)),
    ("GeneratedSequentialProjection", "check", "proofs/derived/DerivedNestedErasure.tla", None, ("-interp", "-optimize", "-noautosymmetry"), (0,)),
    ("GeneratedSequentialSymmetry", "check", "proofs/derived/ZabComposed.tla", None, ("-interp", "-optimize"), (0,)),
    ("GeneratedSequentialSymmetry", "check", "proofs/derived/ZabComposed.tla", "CONSTANT Server = {s1, s2, s3}\nINIT Init\nNEXT Next\nINVARIANT Inv\nCONSTRAINT Inv\nCHECK_DEADLOCK FALSE\n", ("-interp", "-optimize"), (0,)),
    ("GeneratedMessageCount", "check", "proofs/msg_count/BroadcastSafety.tla", None, ("-interp", "-optimize", "-noautosymmetry"), (0,)),
    ("GeneratedMessageCount", "check", "proofs/msg_count/BroadcastConstrained.tla", None, ("-interp", "-optimize", "-noautosymmetry"), (0,)),
    ("GeneratedMessageCount", "check", "proofs/msg_count/BroadcastLiveness.tla", None, ("-interp", "-optimize", "-noautosymmetry"), (0,)),
    ("GeneratedMessageCount", "check", "proofs/msg_count/FlatTupleBuffer.tla", None, ("-interp", "-optimize", "-noautosymmetry"), (0,)),
    ("GeneratedMessageCountSymmetry", "check", "proofs/msg_count/BroadcastSafety.tla", None, ("-interp", "-optimize"), (0,)),
    ("GeneratedMessageCountSymmetry", "check", "proofs/msg_count/BroadcastConstrained.tla", None, ("-interp", "-optimize"), (0,)),
    ("GeneratedMessageCountSymmetry", "check", "proofs/msg_count/TupleTwoTags.tla", None, ("-interp", "-optimize"), (0,)),
    ("GeneratedMessageCountTemporalSymmetry", "check", "proofs/msg_count/ConsensusLiveness.tla", None, ("-interp", "-optimize"), (0,)),
    ("GeneratedStubbornPor", "check", "proofs/por/DiskDiamond.tla", None, ("-interp", "-optimize", "-noautosymmetry"), (0,)),
    ("GeneratedStubbornPor", "check", "proofs/por/DiskDiamond.tla", None, ("-interp", "-optimize"), (0,)),
    (
        "GeneratedStubbornPor",
        "check",
        "proofs/por/DiskDiamond.tla",
        "CONSTANTS\n  Proc = {p1, p2}\n  Disk = {d1, d2}\nINIT Init\nNEXT Next\nINVARIANT Agreement\nCONSTRAINT Agreement\nCHECK_DEADLOCK FALSE\n",
        ("-interp", "-optimize", "-noautosymmetry"),
        (0,),
    ),
    ("GeneratedStubbornPor", "check", "proofs/por/MsgDiamond.tla", None, ("-interp", "-optimize", "-noautosymmetry"), (0,)),
)
THEOREMS = {
    "certificate", "optimization_correct", "specification_correct",
    "counterexample_lifts", "deadlock_preserved",
}
RECORD_ERASURE_THEOREMS = {
    "schema_well_formed",
    "live_origin_valid",
    "live_slot_complete",
    "slot_origin_valid",
    "whole_slot_valid",
    "dead_slot_complete",
    "init_shadowed_ok",
    "step_shadowed_ok",
    "schema_invariant",
    "project_reconstruct",
    "reconstruct_project_valid",
    "extract_reconstruct",
    "live_sibling_reads_original",
    "domain_preserved",
    "shadowed_init_defined",
    "shadowed_step_defined",
}
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def _sim_quotient_mutations(kind="quotient"):
    return (
        ("next a b := ∃ s t : S, sq.project s = a ∧ sq.system.toSystem.next s t ∧ sq.project t = b",
         "next a b := False ∧ ∃ s t : S, sq.project s = a ∧ sq.system.toSystem.next s t ∧ sq.project t = b",
         f"discarded {kind} successors"),
        ("initial a := ∃ s : S, sq.system.toSystem.initial s ∧ sq.project s = a",
         "initial a := False ∧ ∃ s : S, sq.system.toSystem.initial s ∧ sq.project s = a",
         f"discarded {kind} initialization"),
    )


KEY_RENAME_MUTATION = (
    ("| .key k => .key (p.toFun k)", "| .key k => .key k", "failed to rename keys"),
)
RAW_RENAME_MUTATIONS = KEY_RENAME_MUTATION + (
    ("| .seq xs => .seq (renameRawList p xs)", "| .seq xs => .seq xs", "failed to rename sequence elements"),
    ("| .set xs => .set (renameRawList p xs)", "| .set xs => .set xs", "failed to rename set elements"),
    ("| .fn ps => .fn (renameRawPairs p ps)", "| .fn ps => .fn ps", "failed to rename function entries"),
)
RAW_NO_KEY_MUTATION = (
    ("| .key _ => false", "| .key _ => true", "treated symmetric keys as key-free in rawHasNoKey"),
)
SUBGROUP_FIXES_CONSTS_MUTATION = (
    ("consts.all (fun c => rawEqb (renameRaw p c) c)", "consts.all (fun _ => true)", "bypassed fixesConsts stabilizer check"),
)
SUBGROUP_CONST_VAL_MUTATION = (
    ("| .inr i => ConstVal.toVal ops (consts[i])", "| .inr _ => Val.atom (ops.intAtom 0)", "dropped lifted constant values"),
)
SUBGROUP_FINPERM_MUTATION = (
    ("decide (fp.invFun g (fp.toFun g i) = i) && decide (fp.toFun g (fp.invFun g i) = i)", "true", "bypassed FinPerm bijection check"),
)
SUBGROUP_CORE_MUTATIONS = SUBGROUP_FIXES_CONSTS_MUTATION + SUBGROUP_CONST_VAL_MUTATION + SUBGROUP_FINPERM_MUTATION
FIELD_MUTATIONS = (
    ("if m.live (p k) f then v k f else m.missing f", "if m.live (p k) f then m.missing f else v k f", "erased live fields"),
    ("if m.observed (p k) f then v k f else m.missing f", "v k f", "dropped observation phase mask"),
    ("s = m.project (m.seed c b w)", "s = m.seed c b w", "omitted initial projection"),
    ("t = m.project (m.advance s t.1 b w)", "t = m.project s", "dropped reduced transfers"),
)
AGE_MUTATIONS = (
    ("min (n + delta) cap", "min (n + delta - delta) cap", "failed to advance capped ages"),
    ("| .reset, _ => some 0", "| .reset, _ => some cap", "reset to the wrong age"),
    ("| .erase, _ => none\n\ntheorem update_commutes", "| .erase, a => a\n\ntheorem update_commutes", "failed to erase a timestamp"),
    ("h k = some n ∧ d ≤ n", "h k = some n ∧ d < n", "changed deadline strictness"),
)
THRESHOLD_MUTATIONS = (
    ("| .le, t => t + 1", "| .le, t => t", "off-by-one cap on <= comparison"),
    ("| .add d => min (a i + d) (cap i)", "| .add d => min (a i) (cap i)", "dropped increment in reduced transfer"),
    ("(m.guard a.1 b.1 w).eval a.2", "(m.guard a.1 b.1 w).eval (fun _ => 0)", "discarded threshold guard feedback"),
)
TEMPORAL_COMMON_MUTATIONS = (
    ("(∀ j, ts.actionAtom j s t ↔ l.act j) ∧ (∀ k, ts.fairTaken k s t ↔ l.fair k)", "(∀ j, ts.actionAtom j s t ↔ l.act j) ∧ True", "dropped fairness taken label correspondence"),
    ("∃ a b : S, ts.oq.symProject a = q ∧ ts.admittedOrStutter a b ∧ ts.oq.symProject b = r ∧ ts.stepMatchesLabel a b l", "False ∧ ∃ a b : S, ts.oq.symProject a = q ∧ ts.admittedOrStutter a b ∧ ts.oq.symProject b = r ∧ ts.stepMatchesLabel a b l", "discarded labeled temporal quotient steps"),
    ("refine ⟨ts.oq.rename p b, ?_, (ts.oq.symProject_rename hp b).trans hb, ?_, ?_⟩", "refine ⟨b, ?_, hb, ?_, ?_⟩", "dropped group permutation when lifting quotient step"),
    ("fun n => if n < P then σ n else σ (P + (n - P) % L)", "fun n => if n < P then σ n else σ P", "collapsed periodic lasso cycle to constant state"),
)
CONFLUENCE_PRIO_MUTATION = (
    ("@_root_.ite Prop (∃ u, tauPrio s u) (Classical.propDecidable _) (tauPrio s t) (next s t)", "False ∧ next s t", "dropped prioritized reduction transition relation"),
)
EQUIV_SYMMETRY_MUTATIONS = RAW_RENAME_MUTATIONS + (
    ("| .set xs => some (dedupList (xs.map mkVal)).length", "| .set xs => some xs.length", "replaced set cardinality with non-extensional list length"),
    ("| .set xs => foldSetACList ops op base ((dedupList (xs.map mkVal)).map f)", "| .set xs => foldSetACList ops op base ((xs.map mkVal).map f)", "dropped key-set dedupList in AC fold"),
    ("| .set xs => foldSetACList ops op base ((dedupList (xs.map mkVal)).map f)", "| .set xs => foldSetACList ops op base (dedupList ((xs.map mkVal).map f))", "deduplicated mapped AC fold outputs instead of source set"),
    ("| .intMax => foldScalarAC (valInt ops) ops.intAtom max base vals", "| .intMax => foldScalarAC (valInt ops) ops.intAtom (fun a _ => a) base vals", "replaced intMax with order-sensitive left projection"),
    ("| .intMin => foldScalarAC (valInt ops) ops.intAtom min base vals", "| .intMin => foldScalarAC (valInt ops) ops.intAtom (fun _ b => b) base vals", "replaced intMin with order-sensitive right projection"),
    ("if right then items.foldr step base", "if right then items.foldl (fun acc x => step x acc) base", "swapped sequence foldRight direction to foldLeft"),
    ("Val.setFilter (Val.domain b1) (fun k =>\n        match Val.bagCountOpt ops b1 k, Val.bagCountOpt ops b2 k with\n        | some c1, some c2 => c1 - c2 > 0",
     "Val.setFilter (Val.domain b1) (fun k =>\n        match Val.bagCountOpt ops b1 k, Val.bagCountOpt ops b2 k with\n        | some c1, some c2 => c1 - c2 ≥ 0",
     "dropped positive-count filtering in bagDiff"),
    ("(Val.foldSetAC ops .intAdd (Val.domain b) (Val.atom (ops.intAtom 0)) (fun k => Val.apply b k))",
     "(Val.foldSetAC ops .intAdd (Val.domain b) (Val.atom (ops.intAtom 0)) (fun _ => Val.atom (ops.intAtom 1)))",
     "replaced bagCard count sum with domain size"),
    ("match (Val.fnLookup b k).bind (valInt ops) with\n          | some n => List.replicate n.toNat k",
     "match (Val.fnLookup b k).bind (valInt ops) with\n          | some _ => [k]",
     "dropped multiplicity replication in foldBag"),
) + RAW_NO_KEY_MUTATION + (
    ("| n + 1, acc => evalFixSet step n (Val.cup acc (step acc))", "| n + 1, acc => evalFixSet step n (step acc)", "dropped inflationary union in evalFixSet"),
    ("next a b := ∃ s t, project s = a ∧ m.concrete.next s t ∧ project t = b", "next a b := False ∧ ∃ s t, project s = a ∧ m.concrete.next s t ∧ project t = b", "discarded quotient successors"),
    ("initial a := ∃ s, m.concrete.initial s ∧ project s = a", "initial a := False ∧ ∃ s, m.concrete.initial s ∧ project s = a", "discarded quotient initialization"),
)

MSG_COUNT_MUTATIONS = (
    ("  | .invalid => false\n  | _ => mono", "  | .invalid => false\n  | _ => true", "dropped pool-monotonicity gate in stepOk"),
    ("| .subsetPool => ∀ i, subset (buf i) pool", "| .subsetPool => True", "dropped subsetPool initial containment"),
    ("pre ix k < src k ∧\n      post ix = incBucket (pre ix) k ∧", "True ∧\n      post ix = incBucket (pre ix) k ∧", "dropped insertFresh capacity guard in stepBufReducedRel"),
    ("| .resetIdx .subsetPool => false", "| .resetIdx .subsetPool => true", "accepted subsetPool reset in stepBufPreservesBufEq"),
)

ERASURE_MODEL_MUTATIONS = (
    ("next c d := ∃ w, m.step c d w", "next c d := False ∧ ∃ w, m.step c d w", "removed reduced successors"),
    ("s.2 = m.seed s.1 w", "False ∧ s.2 = m.seed s.1 w", "removed concrete hidden initialization"),
    ("t.2 = m.update s.1 t.1 w s.2", "False ∧ t.2 = m.update s.1 t.1 w s.2", "removed concrete hidden successors"),
)

# Declarative preamble mutation rules keyed by certificate family
# (`"GeneratedEquivSymmetry:partial"` selects the partial-evaluator variant).
MUTATION_RULES = {
    "GeneratedHistory": (
        ("fun i => s.2 i ∧ q i e", "fun i => q i e", "lost prefix verdict"),
        ("m.step s.1 t.1 w s.2", "m.step s.1 t.1 w (History.summary m.predicate History.empty)", "discarded guard feedback"),
        ("m.transfer s.1 t.1 w s.2", "m.transfer s.1 t.1 w (History.summary m.predicate History.empty)", "discarded transfer feedback"),
    ),
    "GeneratedOrdered": (
        ("(phase m.seed s.1.val, s.2)", "(false, s.2)", "forgot the initial anchor"),
        ("t.1 = (s.1 && decide (m.delta w = 0))", "t.1 = s.1", "failed to advance the reduced phase"),
    ),
    "GeneratedErasure": (
        ("if sc.hasLive then (vk, projectVal sc vc) :: projectFields srest vrest",
         "if sc.hasLive then projectFields srest vrest",
         "dropped live record fields in projectFields"),
        ("next k l := ∃ w, m.keyValid k ∧ m.keyValid l ∧ m.step k l (m.readLive k.projRecs) (m.readLive l.projRecs) w",
         "next k l := False ∧ ∃ w, m.keyValid k ∧ m.keyValid l ∧ m.step k l (m.readLive k.projRecs) (m.readLive l.projRecs) w",
         "removed reduced record-erasure successors"),
        ("s = m.mkRaw (m.projectRaw s) (m.seed (m.projectRaw s) (m.readLive s.recs) w)",
         "False ∧ s = m.mkRaw (m.projectRaw s) (m.seed (m.projectRaw s) (m.readLive s.recs) w)",
         "removed concrete hidden initialization"),
        ("t = m.mkRaw (m.projectRaw t) (m.update (m.projectRaw s) (m.projectRaw t) (m.readLive s.recs) (m.readLive t.recs) w (m.extractHidden s))",
         "False ∧ t = m.mkRaw (m.projectRaw t) (m.update (m.projectRaw s) (m.projectRaw t) (m.readLive s.recs) (m.readLive t.recs) w (m.extractHidden s))",
         "removed concrete hidden successors"),
    ),
    "GeneratedLength": (
        ("| .keep => n", "| .keep => 0", "discarded preserved length"),
        ("| .reset values => values.length", "| .reset values => 0", "discarded reset contents length"),
        ("previous.reduced n + 1", "previous.reduced n + 2", "appended the wrong length"),
        ("m.step s.1 t.1 w s.2", "m.step s.1 t.1 w (fun _ => 0)", "discarded length guard feedback"),
        ("m.transfer s.1 d w s.2 k", "m.transfer s.1 d w (fun _ => 0) k", "discarded length transfer feedback"),
    ),
    "GeneratedField": FIELD_MUTATIONS,
    "GeneratedEquivSymmetry:partial": RAW_RENAME_MUTATIONS + RAW_NO_KEY_MUTATION + (
        ("def stateErr (s : State V sizes A) : Prop :=\n  m.initErr s ∨ m.stepErr s ∨ m.obsErr s",
         "def stateErr (s : State V sizes A) : Prop :=\n  False ∧ (m.initErr s ∨ m.stepErr s ∨ m.obsErr s)",
         "dropped partial error obligations"),
        ("m.obsErr t ∨ m.actionObsErr s t ∨ m.constraintErr t ∨",
         "m.obsErr t ∨ m.actionObsErr s t ∨ (False ∧ m.constraintErr t) ∨",
         "dropped constrained state-constraint error obligation"),
        ("evalIterRecPStep cond step base n x'", "some (base x')", "dropped recursive step in evalIterRecPStep"),
    ) + _sim_quotient_mutations("partial orbit quotient"),
    "GeneratedEquivSymmetry": EQUIV_SYMMETRY_MUTATIONS,
    "GeneratedErasedEquivSymmetry": EQUIV_SYMMETRY_MUTATIONS + (
        ("if sc.hasLive then (vk, projectVal sc vc) :: projectFields srest vrest",
         "if sc.hasLive then projectFields srest vrest",
         "dropped live record fields in projectFields"),
        ("s = m.mkRaw (m.eraseRaw s) (m.projectRecs s.recs) (m.hiddenSeed b (m.eraseRaw s) ws)",
         "False ∧ s = m.mkRaw (m.eraseRaw s) (m.projectRecs s.recs) (m.hiddenSeed b (m.eraseRaw s) ws)",
         "removed concrete hidden initialization"),
        ("t = m.mkRaw (m.eraseRaw t) (m.projectRecs t.recs)\n        (m.hiddenUpdate b (m.eraseRaw s) (m.eraseRaw t) ws (m.extractHidden s))",
         "False ∧ t = m.mkRaw (m.eraseRaw t) (m.projectRecs t.recs)\n        (m.hiddenUpdate b (m.eraseRaw s) (m.eraseRaw t) ws (m.extractHidden s))",
         "removed concrete hidden successors"),
    ),
    "GeneratedSubgroupSymmetry": SUBGROUP_CORE_MUTATIONS + _sim_quotient_mutations("subgroup quotient"),
    "GeneratedChooseSymmetry": (
        ("fun i => p.toFun (keys i)", "fun i => keys i", "failed to rename bound keys"),
        ("fun m k => r m (p.invFun k)", "fun m k => r m k", "failed to permute map keys"),
        ("fun f k => fl f (p.invFun k)", "fun f k => fl f k", "failed to permute flag keys"),
        ("fun id k => ms id (p.invFun k)", "fun id k => ms id k", "failed to permute message-set keys"),
        ("!(mask y.1 && q.eval testFn fixedAtom st (push keys y) aux) || decide (y = k)",
         "!(mask y.1 && q.eval testFn fixedAtom st (push keys y) aux) || true",
         "dropped syntactic uniqueness guard in CHOOSE"),
        ("| .atMostOneFlag mask flag _ =>\n      inv.atMostOneFlags.any (fun item => decide (item.1 = flag) && maskImplies mask item.2)",
         "| .atMostOneFlag _ _ _ => true",
         "accepted unproved unique-flag choice"),
        ("| .msgUniform ms _ =>\n      inv.uniformValMsgs.any (fun m => decide (m = ms)) ||\n        inv.constValMsgs.any (fun item => decide (item.1 = ms))",
         "| .msgUniform _ _ => true",
         "accepted unproved projected-value choice"),
    ) + _sim_quotient_mutations(),
    "GeneratedKeyedChooseSymmetry": KEY_RENAME_MUTATION + _sim_quotient_mutations(),
    "GeneratedFreshAllocSymmetry": (),
    "GeneratedNested": (
        ("slots := fun i => ((transfers i).eval layout s).eval layout s", "slots := fun _ => 0", "discarded nested slot transfers"),
        ("(∀ i, sentinel (read layout s i) = sentinel (read layout t i))", "True", "forgot exact nonpositive sentinels"),
        ("next a b := ∃ s t, m.project s = a ∧ m.concrete.next s t ∧ m.project t = b", "next a b := False ∧ ∃ s t, m.project s = a ∧ m.concrete.next s t ∧ m.project t = b", "discarded quotient successors"),
        ("initial a := ∃ s, m.concrete.initial s ∧ m.project s = a", "initial a := False ∧ ∃ s, m.concrete.initial s ∧ m.project s = a", "discarded quotient initialization"),
    ),
    "GeneratedLive": (
        ("then some v else h.values k", "then some v else none", "discarded still-live old versions"),
        ("k = ((clock + 1 : Nat) : Int)", "k = ((clock + 2 : Nat) : Int)", "inserted at the wrong fresh key"),
        ("(s.core, m.numericKey refs s, m.retainedTable refs s)", "(s.core, m.numericKey refs s, fun (_ : Int) (_ : V) => False)", "discarded retained payloads from the key"),
    ),
    "GeneratedAge": AGE_MUTATIONS,
    "GeneratedAgeHistory": AGE_MUTATIONS + (
        ("fun i => s.2 i ∧ q i e", "fun i => q i e", "lost prefix verdict"),
        ("m.guard s.1.1 t.1.1 w (presence s.1.2) s.2", "m.guard s.1.1 t.1.1 w (presence s.1.2) (History.summary m.predicate History.empty)", "discarded guard feedback"),
        ("m.historyTransfer s.1.1 d w (presence s.1.2) s.2", "m.historyTransfer s.1.1 d w (presence s.1.2) (History.summary m.predicate History.empty)", "discarded transfer feedback"),
        ("(m.age.project s.1, History.summary m.predicate s.2)", "(m.age.project s.1, History.summary m.predicate History.empty)", "discarded observed history"),
    ),
    "GeneratedThresholdCounter": THRESHOLD_MUTATIONS,
    "GeneratedFieldSymmetry": (
        ("evalExpr m.ops emptyCoreState emptyCoreState emptyEnv (m.sentinelExpr f)", "keyElemToVal m.fixedAtom m.defaultKey", "non-equivariant dead-field sentinel"),
    ) + FIELD_MUTATIONS + KEY_RENAME_MUTATION + (
        ("| .inr ⟨k, hk⟩ => .inr ⟨p.toFun k, hk⟩", "| .inr ⟨k, hk⟩ => .inr ⟨k, hk⟩", "failed to rename field-map keys"),
    ) + _sim_quotient_mutations(),
    "GeneratedThresholdSymmetry": THRESHOLD_MUTATIONS + KEY_RENAME_MUTATION + (
        ("fun i => n (m.permSlot p.inverse i)", "fun i => n i", "failed to permute symmetric counter slots"),
    ) + _sim_quotient_mutations(),
    "GeneratedTemporalSymmetry": KEY_RENAME_MUTATION + _sim_quotient_mutations("temporal quotient") + TEMPORAL_COMMON_MUTATIONS,
    "GeneratedTemporalSubgroupSymmetry": (
        KEY_RENAME_MUTATION + SUBGROUP_CORE_MUTATIONS + _sim_quotient_mutations("temporal subgroup quotient") + TEMPORAL_COMMON_MUTATIONS
    ),
    "GeneratedPartialTemporalSymmetry": (
        RAW_RENAME_MUTATIONS
        + RAW_NO_KEY_MUTATION
        + _sim_quotient_mutations("partial temporal quotient")
        + TEMPORAL_COMMON_MUTATIONS
        + (
            ("def errorAt (s : S) : Prop :=\n  m.initErr s ∨ m.stepErr s ∨ m.obsErr s ∨ m.temporalErr s",
             "def errorAt (s : S) : Prop :=\n  False ∧ (m.initErr s ∨ m.stepErr s ∨ m.obsErr s ∨ m.temporalErr s)",
             "dropped partial temporal error obligations"),
            ("def temporalErr (s : S) : Prop :=\n  m.temporalStateErr s ∨ ∃ t : S, m.toTemporalSystem.admittedOrStutter s t ∧ m.temporalStepErr s t",
             "def temporalErr (s : S) : Prop :=\n  False ∧ (m.temporalStateErr s ∨ ∃ t : S, m.toTemporalSystem.admittedOrStutter s t ∧ m.temporalStepErr s t)",
             "dropped temporal atom/fairness evaluation error obligations"),
        )
    ),
    "GeneratedPartialTemporalSubgroupSymmetry": (
        RAW_RENAME_MUTATIONS
        + RAW_NO_KEY_MUTATION
        + SUBGROUP_CORE_MUTATIONS
        + _sim_quotient_mutations("partial temporal subgroup quotient")
        + TEMPORAL_COMMON_MUTATIONS
        + (
            ("def errorAt (s : S) : Prop :=\n  m.initErr s ∨ m.stepErr s ∨ m.obsErr s ∨ m.temporalErr s",
             "def errorAt (s : S) : Prop :=\n  False ∧ (m.initErr s ∨ m.stepErr s ∨ m.obsErr s ∨ m.temporalErr s)",
             "dropped partial temporal error obligations"),
            ("def temporalErr (s : S) : Prop :=\n  m.temporalStateErr s ∨ ∃ t : S, m.toTemporalSystem.admittedOrStutter s t ∧ m.temporalStepErr s t",
             "def temporalErr (s : S) : Prop :=\n  False ∧ (m.temporalStateErr s ∨ ∃ t : S, m.toTemporalSystem.admittedOrStutter s t ∧ m.temporalStepErr s t)",
             "dropped temporal atom/fairness evaluation error obligations"),
        )
    ),
    "GeneratedErasedTemporal": (
        ("fun i => match m.slotUpdate i b c d w with\n    | none => h i\n    | some v => v",
         "fun i => match m.slotUpdate i b c d w with\n    | none => h i\n    | some _ => h i",
         "dropped hidden slot overwrite in applyBranch"),
        ("step c d choice := m.branchStep choice.1 c d choice.2",
         "step c d choice := False ∧ m.branchStep choice.1 c d choice.2",
         "removed erased temporal reduced successors"),
        ("fun n => if n < P then σ n else σ (P + (n - P) % L)",
         "fun n => if n < P then σ n else σ P",
         "collapsed periodic lasso cycle to constant state"),
        ("∃ b, tp.rawOrStutterReduced a b ∧ tp.reducedFairTaken k a b",
         "∃ b, tp.admittedOrStutterReduced a b ∧ tp.reducedFairTaken k a b",
         "restricted reduced graph-step fairness enabledness to admitted steps only"),
    ),
    "GeneratedConfluence": CONFLUENCE_PRIO_MUTATION + (
        ("∃ t : Fin TauCount, m.tauStep t s u ∧ ∀ t' : Fin TauCount, t'.val < t.val → ¬ m.tauEnabled t' s", "∃ t : Fin TauCount, m.tauStep t s u", "dropped deterministic priority ordering on tauPrio"),
        ("next s t := ∃ a : Fin ActCount, m.actionStep a s t", "next s t := False ∧ ∃ a : Fin ActCount, m.actionStep a s t", "discarded concrete action transitions"),
        ("foldlAdd (fun i => m.phaseRank i (s.1 i)) (List.finRange PCount) +\n  foldlAdd (fun k => (m.natMeasureKind k).eval (s.2.2.1 k)) (List.finRange NCount)", "0", "dropped well-founded measure function"),
        ("| .union, .keep => !readsSet a l", "| .union, .keep => true", "dropped non-monotone set read exclusion under SetUnion"),
        ("!(antiMonoObsSet l && (setOp ta l == .other))", "!(antiMonoObsSet l && (setOp ta l == .union))", "dropped anti-monotone set invariant preservation under non-union write"),
        ("tau_constraint_iff : ∀ s u, tauAll s u → (m.constraint s ↔ m.constraint u)", "tau_constraint_iff : ∀ s u, tauAll s u → True", "allowed tau step to cross CONSTRAINT boundary"),
        ("tau_safe_bwd : ∀ s u, tauAll s u → m.safe u → m.safe s", "tau_safe_bwd : ∀ s u, tauAll s u → True", "allowed tau step to mask invariant failure on boundary successor"),
        ("def reducedConstrained {S : Type} (m : ConstrainedSystem S) (tauPrio : S → S → Prop) : ConstrainedSystem S where\n  toSystem := reduced m.toSystem tauPrio",
         "def reducedConstrained {S : Type} (m : ConstrainedSystem S) (tauPrio : S → S → Prop) : ConstrainedSystem S where\n  toSystem := { reduced m.toSystem tauPrio with safe := fun a => m.constraint a → m.safe a }",
         "relaxed reducedConstrained safety only outside CONSTRAINT while preserving admitted-state checks"),
    ),
    "GeneratedConfluenceSymmetry": (
        ("∃ a b, oq.symProject a = q ∧ tauAll a b ∧ oq.symProject b = r", "False ∧ ∃ a b, oq.symProject a = q ∧ tauAll a b ∧ oq.symProject b = r", "discarded quotient tauAll transitions"),
        ("∃ u, tauPrio (rep q) u ∧ oq.symProject u = r", "False ∧ ∃ u, tauPrio (rep q) u ∧ oq.symProject u = r", "discarded quotient tauPrio transitions"),
        ("| .union, .keep => !readsSet a l", "| .union, .keep => true", "dropped non-monotone set read exclusion under SetUnion"),
        ("tau_constraint_iff : ∀ s u, tauAll s u → (m.constraint s ↔ m.constraint u)", "tau_constraint_iff : ∀ s u, tauAll s u → True", "allowed tau step to cross CONSTRAINT boundary"),
    ) + SUBGROUP_FIXES_CONSTS_MUTATION + SUBGROUP_FINPERM_MUTATION + CONFLUENCE_PRIO_MUTATION + _sim_quotient_mutations("orbit quotient"),
    "GeneratedSweepLine": (
        ("| .addConst d => decide (0 ≤ d)", "| .addConst _ => true", "accepted negative integer delta in NatOp.isMonotone"),
        ("| .setDiff => false", "| .setDiff => true", "accepted set difference in SetOp.isMonotone"),
        ("| .domShrink => false", "| .domShrink => true", "accepted domain shrink in DomOp.isMonotone"),
        ("  | .assign => false\n\ninductive SetOp", "  | .assign => true\n\ninductive SetOp", "accepted arbitrary integer assignment in NatOp.isMonotone"),
    ),
    "GeneratedDerivedState": (
        ("| .recompute => post = m.deriveScalar i d", "| .recompute => True", "dropped scalar recomputation relation"),
        ("| .pointUpdate => post a = m.deriveMap j d a ∧ ∀ k : K, k ≠ a → post k = pre k", "| .pointUpdate => True ∧ ∀ k : K, k ≠ a → post k = pre k", "dropped point-update actor recomputation"),
        ("next c d := ∃ (sb : Fin StepCount) (w : W), m.stepGuard sb c d w ∧ m.coreFrame sb (m.actor sb w) c d", "next c d := False ∧ ∃ (sb : Fin StepCount) (w : W), m.stepGuard sb c d w ∧ m.coreFrame sb (m.actor sb w) c d", "removed reduced derived-state successors"),
    ),
    "GeneratedSequentialProjection": (),
    "GeneratedSequentialSymmetry": (),
    "GeneratedMessageCount": MSG_COUNT_MUTATIONS,
    "GeneratedMessageCountSymmetry": (
        MSG_COUNT_MUTATIONS + KEY_RENAME_MUTATION + _sim_quotient_mutations("message-count orbit quotient")
    ),
    "GeneratedMessageCountTemporalSymmetry": (
        MSG_COUNT_MUTATIONS
        + KEY_RENAME_MUTATION
        + _sim_quotient_mutations("temporal message-count orbit quotient")
        + TEMPORAL_COMMON_MUTATIONS
    ),
    "GeneratedStubbornPor": (
        ("!(writesPhase a i && writesPhase b i))", "true)", "accepted conflicting phase writers in slotDisjointIndep"),
        ("(sa.isUnion && sb.isUnion && !readsSet a l && !readsSet b l))", "(sa.isUnion && sb.isUnion))", "dropped non-read check for commutative SetUnion in slotDisjointIndep"),
        ("| .union (some ts) => ts.contains t", "| .union (some ts) => ts.contains (t + 1)", "shifted tagged SetUnion enabling tag check in guardCanEnable"),
        ("| .gt | .ge => decide (0 < hi)", "| .gt | .ge => decide (1 < hi)", "off-by-one positive delta enabling check in guardCanEnable"),
        ("finAll PCount (fun i => !(wPhase i && oPhase i))", "true", "dropped phase observation check in maskSlotPreserved"),
    ),
}


def decouple_first_lean_generator(gen_block, path, label, *, min_moved=0):
    """Replace one moved sort with the identity in the first generator moving >= `min_moved` sorts."""
    for gm in re.finditer(r"(?m)^(  FinPerm\.ofTables )(\[\[[^\n]+\]\]) (\[\[[^\n]+\]\])", gen_block):
        tables = json.loads(gm.group(2))
        moved = [i for i, row in enumerate(tables) if row != list(range(len(row)))]
        if len(moved) < min_moved:
            continue
        mut = [list(row) for row in tables]
        mut_idx = moved[0] if moved else 0
        mut[mut_idx] = list(range(len(mut[mut_idx])))
        inv = [[0] * len(row) for row in mut]
        for row, inv_row in zip(mut, inv):
            for s, d in enumerate(row):
                inv_row[d] = s
        new_entry = f"{gm.group(1)}{json.dumps(mut)} {json.dumps(inv)}"
        return replace_once_in(gen_block, gm.group(0), new_entry, path, label)
    return None


def build_receipt(path, namespace, theorem_audits, axioms, mutations):
    print(f"PASS: {path} ({theorem_audits} theorem audits, {len(mutations)} rejected mutations)")
    return {
        "file": str(path),
        "sha256": hashlib.sha256(path.read_bytes()).hexdigest(),
        "axioms": axioms,
        "rejected_mutations": mutations,
        "scope": ("Closed counter-pipeline IR; source lowering, TLA+ emission and runtime remain trusted."
                  if namespace == "GeneratedPipeline" else
                  f"Parametric {namespace} rule IR; lowering, totality and runtime remain trusted."),
    }


def _run_tlx(cmd, namespace, subcommand, ok_codes):
    result = subprocess.run(cmd, cwd=ROOT, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=120, check=False)
    if result.returncode not in ok_codes:
        raise RuntimeError(f"{namespace}: tlx {subcommand} failed ({result.returncode}):\n{result.stdout}")
    return result


def invoke(lean, path):
    return subprocess.run(
        [lean, "-t0", "-DwarningAsError=true", "-R", str(path.parent), str(path)],
        text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
        timeout=600, check=False,
    )


MIN_CACHE_PREFIX_BYTES = 40_000
MIN_KERNEL_PREFIX_BYTES = 10_000
REJECTION_ERROR_MARKERS = (
    "error: Tactic",
    "error: 'change' tactic failed",
    "error: Type mismatch",
    "error: type mismatch",
    "error: Application type mismatch",
    "error: unsolved goals",
    "error: omega could not prove the goal",
    "error: invalid `▸` notation",
)
GENERATED_META_RE = re.compile(
    r"(?m)^namespace TlxOptimization\.Generated\n.*?^end TlxOptimization\.Generated\n",
    flags=re.S,
)
BLOCK_OPEN_RE = re.compile(r"^(?:namespace\b|(?:noncomputable\s+)?section\b|mutual\b)")
BLOCK_CLOSE_RE = re.compile(r"^end\b")
MALFORMED_ERROR_MARKERS = (
    "error(lean.unknownIdentifier)",
    "error: unknown identifier",
    "error: Unknown identifier",
    "error: Invalid `end`",
    "error: Invalid 'end'",
    "error: unexpected token",
    "error(lean.parserError)",
)


def _strip_lean_comments_line(line, comment_depth):
    """Strip `-- ...` and nested `/- ... -/` comments from one Lean source line."""
    cleaned = []
    i = 0
    n = len(line)
    while i < n:
        if comment_depth == 0 and line[i:i + 2] == "--":
            break
        if line[i:i + 2] == "/-":
            comment_depth += 1
            i += 2
        elif comment_depth > 0 and line[i:i + 2] == "-/":
            comment_depth -= 1
            i += 2
        elif comment_depth == 0:
            cleaned.append(line[i])
            i += 1
        else:
            i += 1
    return "".join(cleaned).strip(), comment_depth


def _iter_lean_scope_lines(text):
    """Yield `(end_offset, stripped_line, is_close, depth_after, comment_depth)` tracking Lean block depth."""
    depth = 0
    comment_depth = 0
    offset = 0
    for raw_line in text.splitlines(keepends=True):
        s, comment_depth = _strip_lean_comments_line(raw_line, comment_depth)
        is_close = False
        if s:
            if BLOCK_OPEN_RE.match(s):
                depth += 1
            elif BLOCK_CLOSE_RE.match(s):
                depth -= 1
                is_close = True
        offset += len(raw_line)
        yield offset, s, is_close, depth, comment_depth


def preamble_directives(preamble):
    """Extract top-level (depth-0) `set_option` and `open` directives that are file-scoped in Lean 4."""
    seen = set()
    lines = []
    for _, s, is_close, depth, comment_depth in _iter_lean_scope_lines(preamble):
        if depth < 0:
            return ""
        if not s or is_close or comment_depth != 0 or depth != 0:
            continue
        if re.match(r"^(set_option|open)\b", s) and not re.search(r"\bin$", s):
            if s not in seen:
                seen.add(s)
                lines.append(s)
    return "\n".join(lines) + ("\n" if lines else "")


def split_cacheable_prefix(orig, mutated, min_bytes=MIN_CACHE_PREFIX_BYTES):
    """Split a mutated certificate into `(cacheable_prefix, body)` at the last unchanged top-level `end`.

    Moves the spec-specific `TlxOptimization.Generated` metadata block out of the cached
    prefix into `body` (when unreferenced by later static kernel blocks) so certificates
    sharing the same static Lean kernels reuse one `.olean` across both generated-decl
    and later-kernel mutations. Returns `(None, mutated)` when no large balanced prefix is shared.
    """
    n = min(len(orig), len(mutated))
    diff_pos = next((i for i in range(n) if orig[i] != mutated[i]), n)
    last_end_offset = 0
    for end_offset, _, is_close, depth, comment_depth in _iter_lean_scope_lines(orig[:diff_pos]):
        if depth < 0:
            return None, mutated
        if is_close and depth == 0 and comment_depth == 0:
            last_end_offset = end_offset
    if last_end_offset == 0:
        return None, mutated
    prefix = orig[:last_end_offset]
    suffix = mutated[last_end_offset:]
    m = GENERATED_META_RE.search(prefix)
    if m and "Generated." not in prefix[m.end():]:
        cache_prefix = prefix[:m.start()] + prefix[m.end():]
        body = m.group(0) + suffix
    else:
        cache_prefix = prefix
        body = suffix
    if len(cache_prefix) < min_bytes:
        return None, mutated
    return cache_prefix, body


def extract_mutated_kernel_prefix(orig, mutated, min_bytes=MIN_KERNEL_PREFIX_BYTES):
    """Return the shortest closed top-level prefix of `mutated` containing the entire mutation
    when followed by later top-level blocks (e.g. `PartialEval`, `Generated...`).

    By Lean 4's sequential top-to-bottom elaboration, if a closed prefix fails with a valid
    proof error (and no malformed scope/identifier error), any full certificate extending
    that prefix fails identically. Stripping unreferenced `TlxOptimization.Generated`
    metadata lets certificates sharing the same static kernel reuse one verified rejection.
    """
    common_suffix = 0
    max_s = min(len(orig), len(mutated))
    while common_suffix < max_s and orig[len(orig) - 1 - common_suffix] == mutated[len(mutated) - 1 - common_suffix]:
        common_suffix += 1
    diff_end = len(mutated) - common_suffix
    end_after_diff = None
    for end_offset, _, is_close, depth, comment_depth in _iter_lean_scope_lines(mutated):
        if depth < 0:
            return None
        if is_close and depth == 0 and comment_depth == 0 and end_offset >= diff_end:
            end_after_diff = end_offset
            break
    if end_after_diff is None or end_after_diff >= len(mutated):
        return None
    prefix = mutated[:end_after_diff]
    m = GENERATED_META_RE.search(prefix)
    if m and "Generated." not in prefix[:m.start()] and "Generated." not in prefix[m.end():]:
        prefix = prefix[:m.start()] + prefix[m.end():]
    if len(prefix) < min_bytes:
        return None
    return prefix


class PreambleCache:
    """Compile each repeated unchanged certificate prefix once into a temporary `.olean`,
    and cache verified proof rejections of repeated mutated closed kernel prefixes.

    Used ONLY for negative mutations. Positive certificate checks always invoke Lean on the
    exact standalone file with zero imports and zero truncation.
    """

    def __init__(self, lean, root_dir):
        self.lean = lean
        self.root_dir = Path(root_dir)
        self._lock = threading.Lock()
        self._key_locks = {}
        self._modules = {}
        self._directives = {}
        self._kernel_locks = {}
        self._kernel_rejections = {}

    def _key(self, preamble):
        return hashlib.sha256(preamble.encode("utf-8")).hexdigest()[:16]

    def _compile_one(self, key, preamble):
        with self._lock:
            if key in self._modules:
                return
            key_lock = self._key_locks.setdefault(key, threading.Lock())
        with key_lock:
            with self._lock:
                if key in self._modules:
                    return
            mod = f"Preamble_{key}"
            src = self.root_dir / f"{mod}.lean"
            olean = self.root_dir / f"{mod}.olean"
            src.write_text(preamble)
            res = subprocess.run(
                [self.lean, "-t0", "-DwarningAsError=true", "-R", str(self.root_dir), "-o", str(olean), str(src)],
                text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                timeout=600, check=False,
            )
            mod_ok = mod if (res.returncode == 0 and olean.is_file()) else None
            directives = preamble_directives(preamble) if mod_ok is not None else ""
            with self._lock:
                self._modules[key] = mod_ok
                self._directives[key] = directives

    def precompile(self, preambles, lean_pool=None, min_uses=2):
        counts = {}
        by_key = {}
        for p in preambles:
            if p is not None:
                k = self._key(p)
                counts[k] = counts.get(k, 0) + 1
                by_key.setdefault(k, p)
        with self._lock:
            items = [
                (k, by_key[k])
                for k, cnt in counts.items()
                if cnt >= min_uses and k not in self._modules
            ]
        if not items:
            return
        if lean_pool is not None:
            list(lean_pool.map(lambda it: self._compile_one(it[0], it[1]), items))
        else:
            for key, preamble in items:
                self._compile_one(key, preamble)

    def invoke_with_preamble(self, path, preamble, body):
        key = self._key(preamble)
        with self._lock:
            mod = self._modules.get(key)
            directives = self._directives.get(key, "")
        if mod is None:
            path.write_text(preamble + body)
            return invoke(self.lean, path)
        path.write_text(f"import {mod}\n{directives}{body}")
        env = os.environ.copy()
        existing = env.get("LEAN_PATH", "")
        env["LEAN_PATH"] = f"{self.root_dir}{os.pathsep}{existing}" if existing else str(self.root_dir)
        return subprocess.run(
            [self.lean, "-t0", "-DwarningAsError=true", "-R", str(path.parent), str(path)],
            env=env, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
            timeout=600, check=False,
        )

    def invoke_kernel_rejection(self, path, kernel_prefix, full_source):
        key = self._key(kernel_prefix)
        with self._lock:
            if key in self._kernel_rejections:
                cached = self._kernel_rejections[key]
                if cached is not None:
                    return cached
                cached_miss = True
            else:
                cached_miss = False
                klock = self._kernel_locks.setdefault(key, threading.Lock())
        if not cached_miss:
            with klock:
                with self._lock:
                    if key in self._kernel_rejections:
                        cached = self._kernel_rejections[key]
                        if cached is not None:
                            return cached
                        cached_miss = True
                if not cached_miss:
                    path.write_text(kernel_prefix)
                    res = invoke(self.lean, path)
                    is_malformed = any(m in res.stdout for m in MALFORMED_ERROR_MARKERS)
                    is_rejected = res.returncode != 0 and any(m in res.stdout for m in REJECTION_ERROR_MARKERS)
                    stored = res if (is_malformed or is_rejected) else None
                    with self._lock:
                        self._kernel_rejections[key] = stored
                    if stored is not None:
                        return stored
        path.write_text(full_source)
        return invoke(self.lean, path)


def has_decl_line(block, line):
    return re.search(rf"(?m)^{re.escape(line)}$", block) is not None


def has_preamble_decl(preamble, prefix):
    return re.search(rf"(?m)^{re.escape(prefix)}\b", preamble) is not None


def split_certificate(path, source):
    found = [
        name for name in SUPPORTED_NAMESPACES
        if re.search(rf"(?m)^namespace TlxOptimization\.{re.escape(name)}$", source)
    ]
    if len(found) != 1:
        raise RuntimeError(f"{path}: expected one supported generated certificate")
    namespace = found[0]
    open_matches = list(re.finditer(rf"(?m)^namespace TlxOptimization\.{re.escape(namespace)}\n", source))
    if len(open_matches) != 1:
        raise RuntimeError(f"{path}: malformed generated namespace {namespace}")
    open_match = open_matches[0]
    preamble = source[:open_match.start()]
    ns_open = open_match.group(0)
    rest = source[open_match.end():]
    close_matches = list(re.finditer(rf"(?m)^end TlxOptimization\.{re.escape(namespace)}(?=\n|$)", rest))
    if not close_matches:
        raise RuntimeError(f"{path}: malformed generated namespace {namespace}")
    close_match = close_matches[-1]
    gen_block = rest[:close_match.start()]
    ns_close = close_match.group(0)
    suffix = rest[close_match.end():]
    return namespace, preamble, ns_open, gen_block, ns_close, suffix


def replace_once_in(text, before, after, path, label):
    if text.count(before) != 1:
        raise RuntimeError(f"{path}: negative test no longer targets one expression: {label}")
    return text.replace(before, after, 1)


def replace_gen_regex(gen_block, pattern, repl, path, label):
    matches = list(re.finditer(pattern, gen_block, flags=re.MULTILINE))
    if len(matches) != 1:
        raise RuntimeError(f"{path}: negative test no longer targets one generated declaration: {label}")
    m = matches[0]
    return gen_block[:m.start()] + repl(m) + gen_block[m.end():]


def field_write_can_break_frame(lean, path, source, namespace="GeneratedField", lean_pool=None):
    """Whether clearing the write table can violate `frameLive`.
    `frameLive` needs `live (target b) f = true -> live (source b) f = true`; only a
    dead-to-live write (`live (target b) f` and not `live (source b) f`) makes
    clearing `writes` unsound. Instance-level frame mutations on a certificate
    without such a transition would be accepted by Lean, so scope them out.
    """
    if namespace == "GeneratedFieldSymmetry":
        binders = (
            "(b : Fin TlxOptimization.GeneratedFieldSymmetry.BranchCount)"
            " (f : Fin TlxOptimization.GeneratedFieldSymmetry.FieldCount)"
        )
    else:
        binders = (
            f"(b : TlxOptimization.{namespace}.BranchId)"
            f" (f : TlxOptimization.{namespace}.Field)"
        )
    probe = source + (
        f"\n#eval decide (∃ {binders},"
        f" TlxOptimization.{namespace}.live (TlxOptimization.{namespace}.target b) f = true ∧"
        f" TlxOptimization.{namespace}.live (TlxOptimization.{namespace}.source b) f = false)\n")
    with tempfile.TemporaryDirectory(prefix="tlx-frame-probe-") as tmp:
        probe_path = Path(tmp) / "Probe.lean"
        probe_path.write_text(probe)
        # Schedule through the shared Lean pool so the probe cannot exceed --jobs
        # while positive checks and mutations are already running.
        result = (lean_pool.submit(invoke, lean, probe_path).result()
                  if lean_pool is not None else invoke(lean, probe_path))
    if result.returncode:
        raise RuntimeError(f"{path}: frame probe failed:\n{result.stdout}")
    values = [line.strip() for line in result.stdout.splitlines() if line.strip() in {"true", "false"}]
    if len(values) != 1:
        raise RuntimeError(f"{path}: frame probe did not decide the finite-table condition:\n{result.stdout}")
    return values[0] == "true"


def parse_shard(spec):
    match = re.fullmatch(r"(\d+)/(\d+)", spec)
    if not match:
        raise argparse.ArgumentTypeError(f"invalid --shard {spec!r}: expected INDEX/TOTAL (e.g. 1/4)")
    index, total = int(match.group(1)), int(match.group(2))
    if total < 1 or not (1 <= index <= total):
        raise argparse.ArgumentTypeError(f"invalid --shard {spec!r}: require 1 <= INDEX <= TOTAL")
    return index, total


def check_positive(lean, path, namespace, theorems, lean_pool=None):
    # Check the exact standalone bytes without a checkout-specific import path.
    result = (lean_pool.submit(invoke, lean, path).result()
              if lean_pool is not None else invoke(lean, path))
    if result.returncode:
        raise RuntimeError(f"{path}: Lean failed:\n{result.stdout}")
    axioms = {}
    scope = rf"(?:{namespace}|AgeRule\.(?:Test|Decision))" if namespace in {"GeneratedAge", "GeneratedAgeHistory"} else namespace
    for name, values in re.findall(
        rf"'TlxOptimization\.{scope}\.(\w+)' depends on axioms: \[([^]]*)\]",
        result.stdout,
    ):
        actual = {v.strip() for v in values.split(",") if v.strip()}
        if actual - ALLOWED_AXIOMS:
            raise RuntimeError(f"{path}: unexpected axioms for {name}: {actual}")
        axioms[name] = sorted(actual)
    for name in re.findall(
        rf"'TlxOptimization\.{scope}\.(\w+)' does not depend on any axioms",
        result.stdout,
    ):
        axioms[name] = []
    if set(axioms) != theorems:
        raise RuntimeError(f"{path}: incomplete theorem audit:\n{result.stdout}")
    return axioms


def _add_record_erasure_gen_mutations(namespace, gen_block, preamble, ns_open, ns_close, suffix, path, add_mutation):
    pcount_m = re.search(r"(?m)^abbrev PartialCount : Nat := (\d+)$", gen_block)
    if pcount_m is None:
        raise RuntimeError(f"{path}: missing PartialCount in {namespace}")
    pcount = int(pcount_m[1])
    if pcount > 0:
        dead_tbl = re.search(r"(?m)^def deadSlot\b[\s\S]*?(?=\ntheorem |\ndef |\nend |\Z)", gen_block)
        live_tbl = re.search(r"(?m)^def liveOrigin\b[\s\S]*?(?=\ndef |\ntheorem |\nend |\Z)", gen_block)
        if dead_tbl is None or live_tbl is None:
            raise RuntimeError(f"{path}: missing deadSlot/liveOrigin for PartialCount={pcount}")
        dead_arms = list(re.finditer(
            r"(?m)^(  \| (\d+), (\[[^\n]+\]) => some ⟨(\d+), by decide⟩)$",
            dead_tbl[0],
        ))
        if not dead_arms:
            raise RuntimeError(f"{path}: empty deadSlot table for PartialCount={pcount}")
        first_dead_r, first_dead_path = dead_arms[0].group(2), dead_arms[0].group(3)
        live_arms = list(re.finditer(
            r"(?m)^(  \| \d+ => \(⟨(\d+), by decide⟩, )(\[[^\n]+\])(\))$",
            live_tbl[0],
        ))
        live_arm = next((m for m in live_arms if m.group(2) == first_dead_r), None)
        if live_arm is None:
            raise RuntimeError(f"{path}: no liveOrigin arm found for partial record {first_dead_r}")
        mutated_live = (
            live_tbl[0][:live_arm.start()]
            + f"{live_arm[1]}{first_dead_path}{live_arm[4]}"
            + live_tbl[0][live_arm.end():]
        )
        new_gen = replace_once_in(gen_block, live_tbl[0], mutated_live, path, "swapped live leaf path to dead sibling path")
        add_mutation(preamble + ns_open + new_gen + ns_close + suffix, "swapped live leaf path to dead sibling path")
        if len(dead_arms) >= 2:
            a0, a1 = dead_arms[0], dead_arms[1]
            swapped_dead = (
                dead_tbl[0][:a0.start()]
                + f"  | {a0[2]}, {a0[3]} => some ⟨{a1[4]}, by decide⟩"
                + dead_tbl[0][a0.end():a1.start()]
                + f"  | {a1[2]}, {a1[3]} => some ⟨{a0[4]}, by decide⟩"
                + dead_tbl[0][a1.end():]
            )
            new_gen = replace_once_in(gen_block, dead_tbl[0], swapped_dead, path, "swapped dead sibling slot paths")
            add_mutation(preamble + ns_open + new_gen + ns_close + suffix, "swapped dead sibling slot paths")
        if namespace == "GeneratedErasedEquivSymmetry":
            # Swap a live sibling leaf key with a dead sibling leaf key across
            # ALL record-schema and path tables simultaneously so every schema
            # bijection theorem still holds while `init_matches_schema` /
            # `step_matches_schema` must reject the mismatch against `initBranches`
            # / `stepBranches`.
            schema_region = re.search(r"(?m)^def partialSchema\b[\s\S]*?(?=\ndef partialVar\b)", gen_block)
            if schema_region is None:
                raise RuntimeError(f"{path}: missing partialSchema..partialVar region in {namespace}")
            all_anc = {k for m in live_arms + dead_arms for k in json.loads(m.group(3))[:-1]}
            sibling_pair = None
            for lm in live_arms:
                lpath = json.loads(lm.group(3))
                for dm in dead_arms:
                    if dm.group(2) != lm.group(2):
                        continue
                    dpath = json.loads(dm.group(3))
                    if lpath[:-1] == dpath[:-1] and lpath[-1] != dpath[-1]:
                        if lpath[-1] not in all_anc and dpath[-1] not in all_anc:
                            sibling_pair = (lpath[-1], dpath[-1])
                            break
                if sibling_pair is not None:
                    break
            if sibling_pair is not None:
                lk, dk = sibling_pair
                ql, qd = json.dumps(lk), json.dumps(dk)
                placeholder = '"__TLX_SWAP_SIBLING_KEY__"'
                swapped_region = schema_region[0].replace(ql, placeholder).replace(qd, ql).replace(placeholder, qd)
                new_gen = replace_once_in(
                    gen_block,
                    schema_region[0],
                    swapped_region,
                    path,
                    "swapped live/dead sibling keys across schema tables against EquivRule branches",
                )
                add_mutation(
                    preamble + ns_open + new_gen + ns_close + suffix,
                    "swapped live/dead sibling keys across schema tables against EquivRule branches",
                )
            else:
                ka_tbl = re.search(r"(?m)^def keyAtom\b[\s\S]*?(?=\ntheorem |\ndef |\nend |\Z)", gen_block)
                if ka_tbl is None:
                    raise RuntimeError(f"{path}: missing keyAtom in {namespace}")
                retained_keys = []
                for lm in live_arms:
                    for key in json.loads(lm.group(3)):
                        if key not in retained_keys:
                            retained_keys.append(key)
                ka_arm = None
                for key in retained_keys:
                    ka_arm = re.search(rf"(?m)^(  \| {re.escape(json.dumps(key))} => )(\d+)$", ka_tbl[0])
                    if ka_arm is not None:
                        break
                if ka_arm is None:
                    raise RuntimeError(
                        f"{path}: no keyAtom arm found for retained liveOrigin keys {retained_keys!r} in {namespace}"
                    )
                mut_ka = ka_tbl[0][:ka_arm.start()] + f"{ka_arm[1]}{int(ka_arm[2]) + 9999}" + ka_tbl[0][ka_arm.end():]
                new_gen = replace_once_in(gen_block, ka_tbl[0], mut_ka, path, "corrupted keyAtom binding against EquivRule branches")
                add_mutation(preamble + ns_open + new_gen + ns_close + suffix, "corrupted keyAtom binding against EquivRule branches")

    step_obl_tbl = re.search(r"(?m)^def stepBranchObls\b[\s\S]*?(?=\ntheorem |\ndef |\nend |\Z)", gen_block)
    init_obl_tbl = re.search(r"(?m)^def initBranchObls\b[\s\S]*?(?=\ntheorem |\ndef |\nend |\Z)", gen_block)
    val_step_decl = re.search(r"(?m)^def validatedStepShadowed : List ShadowedObl := \[[^\n]*\]$", gen_block)
    val_init_decl = re.search(r"(?m)^def validatedInitShadowed : List ShadowedObl := \[[^\n]*\]$", gen_block)
    if step_obl_tbl is None or init_obl_tbl is None or val_step_decl is None or val_init_decl is None:
        raise RuntimeError(f"{path}: missing validated shadowed obligation tables in {namespace}")
    obl_pat = r"(?m)^(  \| \d+ => \[)(⟨(\d+), (\d+), (\d+)⟩)(?:, )?([^\n]*\])$"
    step_obl = re.search(obl_pat, step_obl_tbl[0])
    init_obl = re.search(obl_pat, init_obl_tbl[0])
    if step_obl is not None or init_obl is not None:
        kind, obl_tbl, val_decl, obl_m = (
            ("step", step_obl_tbl[0], val_step_decl[0], step_obl)
            if step_obl is not None
            else ("init", init_obl_tbl[0], val_init_decl[0], init_obl)
        )
        # 1. Delete an expected validated obligation entry from the branch while
        #    leaving `validated*Shadowed` and every `some` wrapper intact.
        deleted_tbl = obl_tbl[:obl_m.start()] + f"{obl_m[1]}{obl_m[6]}" + obl_tbl[obl_m.end():]
        new_gen = replace_once_in(gen_block, obl_tbl, deleted_tbl, path, f"deleted expected shadowed {kind} obligation entry")
        add_mutation(preamble + ns_open + new_gen + ns_close + suffix, f"deleted expected shadowed {kind} obligation entry")
        # 2. Substitute a term from another guard across BOTH the branch table and
        #    the validated table simultaneously (keeping every `some` intact):
        #    must still fail because `o.guardId` disagrees with the actual branch guard.
        orig_obl = obl_m[2]
        foreign_obl = f"⟨{obl_m[3]}, {int(obl_m[4]) + 1}, {int(obl_m[5]) + 1}⟩"
        swapped_tbl = obl_tbl[:obl_m.start(2)] + foreign_obl + obl_tbl[obl_m.end(2):]
        swapped_val = replace_once_in(val_decl, orig_obl, foreign_obl, path, f"substituted shadowed {kind} obligation from another guard")
        new_gen = replace_once_in(gen_block, obl_tbl, swapped_tbl, path, f"substituted shadowed {kind} obligation from another guard")
        new_gen = replace_once_in(new_gen, val_decl, swapped_val, path, f"substituted shadowed {kind} obligation from another guard")
        add_mutation(preamble + ns_open + new_gen + ns_close + suffix, f"substituted shadowed {kind} obligation from another guard")
    else:
        empty_arm = re.search(r"(?m)^(  \| 0 => )\[\]$", step_obl_tbl[0])
        if empty_arm is None:
            raise RuntimeError(f"{path}: no stepBranchObls branch arm found in {namespace}")
        injected_tbl = step_obl_tbl[0][:empty_arm.start()] + f"{empty_arm[1]}[⟨0, 0, 9999⟩]" + step_obl_tbl[0][empty_arm.end():]
        new_gen = replace_once_in(gen_block, step_obl_tbl[0], injected_tbl, path, "injected unvalidated shadowed step obligation")
        add_mutation(preamble + ns_open + new_gen + ns_close + suffix, "injected unvalidated shadowed step obligation")
        omitted_val = val_step_decl[0].replace("[]", "[⟨0, 0, 9999⟩]", 1)
        new_gen = replace_once_in(gen_block, val_step_decl[0], omitted_val, path, "omitted validated shadowed step obligation from branch")
        add_mutation(preamble + ns_open + new_gen + ns_close + suffix, "omitted validated shadowed step obligation from branch")


def plan_certificate(lean, path, negative, lean_pool=None, run_positive=True):
    source = path.read_text()
    namespace, preamble, ns_open, gen_block, ns_close, suffix = split_certificate(path, source)
    has_select = has_preamble_decl(preamble, "def Test.select")
    has_bind = has_preamble_decl(preamble, "theorem Test.bind_concrete")
    has_commutes = has_preamble_decl(preamble, "theorem Decision.commutes")
    is_constrained = (
        has_decl_line(gen_block, "def constrainedAfter := (model sem).constrainedReduced")
        or (namespace in {"GeneratedSweepLine", "GeneratedStubbornPor"} and has_decl_line(gen_block, "def constrainedAfter := (model sem).constrainedConcrete"))
        or (namespace == "GeneratedConfluenceSymmetry" and has_decl_line(gen_block, "def constrainedBefore := (model sem).constrainedConcrete"))
        or (
            namespace in {
                "GeneratedDerivedState",
                "GeneratedSequentialProjection",
                "GeneratedSequentialSymmetry",
                "GeneratedMessageCount",
                "GeneratedMessageCountSymmetry",
                "GeneratedMessageCountTemporalSymmetry",
            }
            and re.search(r"(?m)^def constrainedAfter := ", gen_block) is not None
        )
    )
    is_partial = namespace == "GeneratedEquivSymmetry" and has_preamble_decl(preamble, "structure PartialModel")
    has_int_sorts = has_decl_line(gen_block, "def groupIsInt (g : Fin GroupCount) : Bool :=")
    has_erasure_constrained = has_decl_line(gen_block, "def constrainedIntermediate := (model sem).erased.constrainedConcrete")
    has_const_declared = has_decl_line(gen_block, "def constSubstDeclared (i : Fin ConstSubstCount) : String :=")
    has_const_expanded = has_decl_line(gen_block, "def constSubstExpanded (i : Fin ConstSubstCount) : String :=")
    if has_const_declared != has_const_expanded:
        raise RuntimeError(f"{path}: mismatched constSubstDeclared/constSubstExpanded declarations")
    has_def_declared = has_decl_line(gen_block, "def defSubstDeclared (i : Fin DefSubstCount) : String :=")
    has_def_canonical = has_decl_line(gen_block, "def defSubstAppliedCanonical (i : Fin DefSubstCount) : String :=")
    if has_def_declared != has_def_canonical:
        raise RuntimeError(f"{path}: mismatched defSubstDeclared/defSubstAppliedCanonical declarations")

    has_record_erasure = re.search(r"(?m)^abbrev PartialCount : Nat := \d+$", gen_block) is not None
    theorems = THEOREMS | ({"runtime_key_equivalent"} if namespace in {"GeneratedOrdered", "GeneratedNested", "GeneratedLive"} else set())
    if namespace == "GeneratedErasure":
        theorems |= RECORD_ERASURE_THEOREMS | {
            "raw_optimization_correct",
            "project_equivariant",
            "reduced_automorphism_of_concrete",
        }
    if namespace == "GeneratedSequentialProjection" and has_record_erasure:
        theorems |= RECORD_ERASURE_THEOREMS
    if namespace == "GeneratedDerivedState":
        theorems |= {"reconstruct_project_of_valid", "project_reconstruct"}
    if namespace in {
        "GeneratedEquivSymmetry",
        "GeneratedErasedEquivSymmetry", "GeneratedFieldSymmetry", "GeneratedThresholdSymmetry",
        "GeneratedTemporalSymmetry", "GeneratedPartialTemporalSymmetry",
        "GeneratedMessageCountSymmetry", "GeneratedMessageCountTemporalSymmetry",
    }:
        theorems |= {"orbit_key_equivalent"}
    if is_partial:
        theorems |= {"init_error_preserved", "error_preserved", "error_reachable_preserved"}
        if is_constrained:
            theorems |= {"constrained_error_reachable_preserved"}
    if namespace in {"GeneratedPartialTemporalSymmetry", "GeneratedPartialTemporalSubgroupSymmetry"}:
        theorems |= {
            "init_error_preserved",
            "error_preserved",
            "error_reachable_preserved",
            "temporal_error_reachable_preserved",
            "error_free_temporal_optimization_correct",
        }
        if is_constrained:
            theorems |= {"constrained_error_reachable_preserved"}
    if namespace in {"GeneratedChooseSymmetry", "GeneratedKeyedChooseSymmetry"}:
        theorems |= {"inductive_invariant", "orbit_key_equivalent"}
    if namespace == "GeneratedFreshAllocSymmetry":
        theorems |= {"generators_valid", "generated_subgroup_sound", "inductive_invariant", "orbit_key_equivalent"}
    if namespace in {"GeneratedSubgroupSymmetry", "GeneratedTemporalSubgroupSymmetry", "GeneratedPartialTemporalSubgroupSymmetry"}:
        theorems |= {"generators_valid", "generated_subgroup_sound", "orbit_key_equivalent"}
    if namespace == "GeneratedConfluenceSymmetry":
        theorems |= {
            "generators_valid",
            "generated_subgroup_sound",
            "symmetry_certificate",
            "quotient_confluence_certificate",
            "orbit_key_equivalent",
        }
    if namespace == "GeneratedSweepLine":
        theorems |= {
            "sweepline_certificate",
            "progress_monotone",
            "no_regress_reachable",
            "stratum_closed_unreachable",
            "progress_orbit_invariant",
        }
    if namespace == "GeneratedStubbornPor":
        theorems |= {
            "independent_diamond",
            "nes_sound",
            "orbit_equivariant",
            "sleep_sets_preserve_reachable_and_deadlock",
            "stubborn_gsea_preserves_safety_and_deadlock",
            "combined_stubborn_sleep_gsea_preserves_safety_and_deadlock",
        }
    if namespace in {
        "GeneratedTemporalSymmetry",
        "GeneratedTemporalSubgroupSymmetry",
        "GeneratedPartialTemporalSymmetry",
        "GeneratedPartialTemporalSubgroupSymmetry",
        "GeneratedMessageCountTemporalSymmetry",
    }:
        theorems |= {
            "trace_projects",
            "quotient_trace_lifts",
            "temporal_optimization_correct",
            "quotient_lasso_lifts",
            "orbit_finite",
        }
    if namespace == "GeneratedErasedTemporal":
        theorems |= {
            "hiddenWritesConsistent",
            "fairSubPreserved",
            "trace_projects",
            "reduced_trace_lifts",
            "temporal_optimization_correct",
            "reduced_lasso_lifts",
        }
    if namespace == "GeneratedMessageCount" and has_decl_line(
        gen_block,
        "def fairSubBuf (k : Fin FairCount) : MessageCountRule.BufSubKind (Fin IdxSize) :=",
    ):
        theorems |= {
            "trace_projects",
            "reduced_trace_lifts",
            "temporal_optimization_correct",
            "reduced_lasso_lifts",
        }
    if has_int_sorts:
        theorems |= {"sorts_valid"}
    if namespace == "GeneratedErasedEquivSymmetry":
        theorems |= RECORD_ERASURE_THEOREMS | {
            "partial_var_left",
            "partial_var_right",
            "init_matches_schema",
            "step_matches_schema",
            "erasure_certificate",
        }
    if namespace == "GeneratedFieldSymmetry":
        theorems |= {"field_certificate", "symmetry_certificate"}
    if namespace == "GeneratedThresholdSymmetry":
        theorems |= {"threshold_certificate", "symmetry_certificate"}
    if namespace in {"GeneratedMessageCountSymmetry", "GeneratedMessageCountTemporalSymmetry"}:
        theorems |= {"msg_count_certificate", "symmetry_certificate"}
    if namespace in {"GeneratedAge", "GeneratedAgeHistory"} and has_select:
        theorems |= {"select_concrete", "select_reduced"}
    if namespace in {"GeneratedAge", "GeneratedAgeHistory"} and has_bind:
        theorems |= {"bind_concrete", "bind_reduced"}
    if has_commutes:
        theorems |= {"commutes", "bindValue_concrete", "bindValue_reduced"}
    if is_constrained:
        theorems |= {
            "constrained_certificate",
            "constrained_optimization_correct",
            "constrained_init_counterexample_lifts",
            "constrained_step_counterexample_lifts",
            "admitted_deadlock_preserved",
        }
        if namespace == "GeneratedFieldSymmetry":
            theorems |= {"field_constrained_certificate", "symmetry_constrained_certificate"}
        if namespace == "GeneratedThresholdSymmetry":
            theorems |= {"threshold_constrained_certificate", "symmetry_constrained_certificate"}
        if namespace in {"GeneratedMessageCountSymmetry", "GeneratedMessageCountTemporalSymmetry"}:
            theorems |= {"msg_count_constrained_certificate", "symmetry_constrained_certificate"}
        if namespace == "GeneratedConfluenceSymmetry":
            theorems |= {"symmetry_constrained_certificate"}
        if namespace == "GeneratedSweepLine":
            theorems |= {"admitted_no_regress", "admitted_stratum_closed_unreachable"}
        if namespace == "GeneratedStubbornPor":
            theorems |= {
                "constrained_sleep_sets_preserve_reachable_and_deadlock",
                "constrained_stubborn_gsea_preserves_safety_and_deadlock",
                "constrained_combined_stubborn_sleep_gsea_preserves_safety_and_deadlock",
            }
    if has_erasure_constrained:
        theorems |= {"erasure_constrained_certificate"}
    if has_const_declared:
        theorems |= {"const_subst_bindings_match", "const_subst_sound"}
        if is_constrained:
            theorems |= {"const_subst_constrained_sound"}
    if has_def_declared:
        count = int(re.search(r"abbrev DefSubstCount : Nat := (\d+)", gen_block)[1])
        if count == 0:
            raise RuntimeError(f"{path}: empty override obligation")
        theorems |= {"def_subst_bindings_match", "def_subst_sound", "certificate_with_overrides"}
        if is_constrained:
            theorems |= {"def_subst_constrained_sound"}

    axioms = check_positive(lean, path, namespace, theorems, lean_pool) if run_positive else None
    mutated_sources = []
    if negative:

        def add_mutation(mutated_full, label):
            cache_prefix, body = split_cacheable_prefix(source, mutated_full)
            kernel_prefix = extract_mutated_kernel_prefix(source, mutated_full) if cache_prefix is None else None
            mutated_sources.append((body, label, cache_prefix, kernel_prefix))

        def add_preamble_mutation(before, after, label):
            new_preamble = replace_once_in(preamble, before, after, path, label)
            add_mutation(new_preamble + ns_open + gen_block + ns_close + suffix, label)

        def add_gen_decl_mutation(pattern, repl, label):
            new_gen = replace_gen_regex(gen_block, pattern, repl, path, label)
            add_mutation(preamble + ns_open + new_gen + ns_close + suffix, label)

        if namespace == "GeneratedPipeline":
            final = re.search(r"(?m)^def rawAfter := (M\d+)\.system$", gen_block)[1]
            block = gen_block.split(f"namespace {final}\n", 1)[1].split(f"end {final}\n", 1)[0]
            initial = re.search(r"def initial[^\n]*\n  \| 0 => (\d+)", block)
            prefix = f"namespace {final}\n" + block[:initial.end()]
            pipe_changes = [
                (prefix, prefix[:-len(initial[1])] + str(int(initial[1]) + 1), "changed final initial value"),
                (f"def rawAfter := {final}.system", f"def rawAfter := {{ {final}.system with safe := fun s => ¬ {final}.system.safe s }}", "negated exported observation"),
            ]
            saturated = re.search(r"def update\d+.*?\n(?:  \| [^\n]*\n)*?  \| \d+ => if s \d+ < (\d+) then s \d+ \+ 1 else (\d+)", block)
            if saturated:
                prefix = f"namespace {final}\n" + block[:saturated.end()]
                pipe_changes.append((prefix, prefix[:-len(saturated[2])] + str(int(saturated[2]) + 1), "incremented past the certified cap"))
            for step, rule in re.findall(r'namespace Step(\d+)\ndef rule : String := "([^"\n]+)"', gen_block):
                model = f"M{int(step) + 1}"
                target = gen_block.split(f"namespace {model}\n", 1)[1].split(f"end {model}\n", 1)[0]
                if rule == "constant-state-propagation/v1":
                    step_block = gen_block.split(f"namespace Step{step}\n", 1)[1].split(f"end Step{step}\n", 1)[0]
                    constraint = re.search(r"def valid[^\n]*?s \d+ = (\d+)", step_block)
                    if constraint:
                        prefix = f"namespace Step{step}\n" + step_block[:constraint.end()]
                        pipe_changes.append((prefix, prefix[:-len(constraint[1])] + str(int(constraint[1]) + 1), "assumed an incorrect inductive constant"))
                elif rule == "predicate-simplification/v1":
                    guard = re.search(r"def guard0 \(s : State\) : Prop := ([^\n]+)", target)
                    if guard:
                        prefix = f"namespace {model}\n" + target[:guard.end()]
                        pipe_changes.append((prefix, prefix[:-len(guard[1])] + f"(¬ {guard[1]})", "negated a simplified guard"))
                elif rule == "dead-action-elimination/v1":
                    prefix = f"namespace {model}\n" + target
                    # Alter Init as well when the result has no live action: an
                    # empty relation cannot lose another successor.
                    initial = re.search(r"def initial[^\n]*\n  \| 0 => (\d+)", target)
                    if "def guard0" in target:
                        changed = re.sub(r"next s t := ([^\n]+)", lambda m: f"next s t := False ∧ ({m[1]})", prefix)
                    else:
                        start = len(f"namespace {model}\n") + initial.start(1)
                        changed = prefix[:start] + str(int(initial[1]) + 1) + prefix[start + len(initial[1]):]
                    pipe_changes.append((prefix, changed, "changed the dead-action result"))
            for before, after, label in pipe_changes:
                new_gen = replace_once_in(gen_block, before, after, path, label)
                add_mutation(preamble + ns_open + new_gen + ns_close + suffix, label)
        else:
            rule_key = "GeneratedEquivSymmetry:partial" if is_partial else namespace
            preamble_changes = list(MUTATION_RULES[rule_key])
            if namespace in {"GeneratedAge", "GeneratedAgeHistory"} and has_select:
                preamble_changes.extend([
                    ("(b = true ↔ p.reduced h)", "(b = false ↔ p.reduced h)", "inverted filter decision"),
                    ("consume (if b then k :: selected else selected)", "consume (if b then selected else k :: selected)", "inverted selected key membership"),
                ])
            if namespace in {"GeneratedAge", "GeneratedAgeHistory"} and has_bind:
                preamble_changes.append(("(next b).reduced h", "(next (!b)).reduced h", "passed the wrong Boolean to the consumer"))
            if has_commutes:
                preamble_changes.extend([
                    ("(yes.reduced h) (no.reduced h)", "(no.reduced h) (yes.reduced h)", "swapped reduced update decision"),
                    (".branch p (yes.bindValue f) (no.bindValue f)", ".branch p (no.bindValue f) (yes.bindValue f)", "swapped value continuation branches"),
                ])
            if namespace == "GeneratedAgeHistory":
                preamble_changes.append((
                    "((m.historyTransfer s.1.1 d w (presence s.1.2) s.2).reduced s.1.2).reduced m.predicate s.2" if has_commutes else "(m.historyTransfer s.1.1 d w (presence s.1.2) s.2).reduced m.predicate s.2",
                    "(HistoryRule.Transfer.keep).reduced m.predicate s.2",
                    "dropped the shared branch history transfer",
                ))
            if namespace == "GeneratedAgeHistory" and has_commutes:
                preamble_changes.append(("m.change s.1.1 d w (presence s.1.2) s.2 k", "m.change s.1.1 d w (presence s.1.2) (History.summary m.predicate History.empty) k", "discarded timestamp history feedback"))
            if namespace in {"GeneratedSequentialProjection", "GeneratedSequentialSymmetry"}:
                erasure_rules = MUTATION_RULES["GeneratedErasure"] if has_record_erasure else ERASURE_MODEL_MUTATIONS
                for candidate_rule in (
                    MUTATION_RULES["GeneratedDerivedState"]
                    + erasure_rules
                    + FIELD_MUTATIONS
                    + (KEY_RENAME_MUTATION if namespace == "GeneratedSequentialSymmetry" else ())
                ):
                    if candidate_rule[0] in preamble:
                        preamble_changes.append(candidate_rule)
            for before, after, label in preamble_changes:
                add_preamble_mutation(before, after, label)

            if namespace in {"GeneratedErasure", "GeneratedErasedEquivSymmetry"} or (
                namespace == "GeneratedSequentialProjection" and has_record_erasure
            ):
                _add_record_erasure_gen_mutations(
                    namespace, gen_block, preamble, ns_open, ns_close, suffix, path, add_mutation
                )

            if namespace in {"GeneratedDerivedState", "GeneratedSequentialProjection", "GeneratedSequentialSymmetry"}:
                scount_m = re.search(r"(?m)^abbrev SCount : Nat := (\d+)$", gen_block)
                mcount_m = re.search(r"(?m)^abbrev MCount : Nat := (\d+)$", gen_block)
                has_derived_tables = namespace == "GeneratedDerivedState" or scount_m is not None or mcount_m is not None
                if has_derived_tables:
                    if scount_m is None or mcount_m is None:
                        raise RuntimeError(f"{path}: missing SCount/MCount in {namespace}")
                    scount = int(scount_m[1])
                    mcount = int(mcount_m[1])
                    if scount + mcount == 0:
                        raise RuntimeError(f"{path}: empty derived table (SCount=0, MCount=0) in {namespace}")
                    mutated_kinds = 0
                    if scount > 0:
                        tbls = list(re.finditer(r"(?m)^def stepScalarUpd\b[\s\S]*?(?=\ndef |\nend |\Z)", gen_block))
                        if len(tbls) != 1:
                            raise RuntimeError(f"{path}: expected unique active def stepScalarUpd for SCount={scount}, found {len(tbls)}")
                        if not re.search(r"(?m)^\s*stepScalarUpd := (?:\w+\.)*stepScalarUpd$", gen_block):
                            raise RuntimeError(f"{path}: derivedModel does not reference stepScalarUpd")
                        tbl = tbls[0]
                        row = re.search(r"(?m)^(  \| \d+, \d+ => )(?:\.|ScalarUpdate\.)(recompute|frame)\b", tbl[0])
                        if row is None:
                            raise RuntimeError(f"{path}: no active stepScalarUpd row matched for SCount={scount}")
                        mutated_tbl = tbl[0][:row.start()] + f"{row[1]}.stale" + tbl[0][row.end():]
                        new_gen = replace_once_in(gen_block, tbl[0], mutated_tbl, path, "forged stale scalar derived update")
                        add_mutation(preamble + ns_open + new_gen + ns_close + suffix, "forged stale scalar derived update")
                        mutated_kinds += 1
                    if mcount > 0:
                        tbls = list(re.finditer(r"(?m)^def stepMapUpd\b[\s\S]*?(?=\ndef |\nend |\Z)", gen_block))
                        if len(tbls) != 1:
                            raise RuntimeError(f"{path}: expected unique active def stepMapUpd for MCount={mcount}, found {len(tbls)}")
                        if not re.search(r"(?m)^\s*stepMapUpd := (?:\w+\.)*stepMapUpd$", gen_block):
                            raise RuntimeError(f"{path}: derivedModel does not reference stepMapUpd")
                        tbl = tbls[0]
                        row = re.search(r"(?m)^(  \| \d+, \d+ => )(?:\.|MapUpdate\.)(recomputeAll|frameAll|pointUpdate)\b", tbl[0])
                        if row is None:
                            raise RuntimeError(f"{path}: no active stepMapUpd row matched for MCount={mcount}")
                        mutated_tbl = tbl[0][:row.start()] + f"{row[1]}.stale" + tbl[0][row.end():]
                        new_gen = replace_once_in(gen_block, tbl[0], mutated_tbl, path, "forged stale map derived update")
                        add_mutation(preamble + ns_open + new_gen + ns_close + suffix, "forged stale map derived update")
                        mutated_kinds += 1
                    if mutated_kinds == 0:
                        raise RuntimeError(f"{path}: expected at least one derived stale-branch mutation")

            if namespace in {"GeneratedMessageCount", "GeneratedMessageCountSymmetry", "GeneratedMessageCountTemporalSymmetry"}:
                # 1. Forge `stepBuf` row 0 to `.invalid` -> breaks `stepValid := by decide`.
                sb_tbls = list(re.finditer(r"(?m)^def stepBuf\b[\s\S]*?(?=\ndef |\nend |\Z)", gen_block))
                if len(sb_tbls) != 1:
                    raise RuntimeError(f"{path}: expected unique def stepBuf in {namespace}")
                sb_tbl = sb_tbls[0][0]
                sb_row = re.search(r"(?m)^(  \| (\d+) => )(\.(?:frame|insertFresh|insertAny|insertSubset|resetIdx|resetAll)[^\n]*)$", sb_tbl)
                if sb_row is None:
                    raise RuntimeError(f"{path}: no active stepBuf row found in {namespace}")
                mutated_sb = sb_tbl[:sb_row.start()] + f"{sb_row[1]}.invalid" + sb_tbl[sb_row.end():]
                new_gen = replace_once_in(gen_block, sb_tbl, mutated_sb, path, "forged invalid stepBuf branch")
                add_mutation(preamble + ns_open + new_gen + ns_close + suffix, "forged invalid stepBuf branch")
                # 2. Forge `poolMono` to `false` on a non-`resetAll` branch -> breaks `stepValid := by decide`.
                non_reset_all = re.search(r"(?m)^  \| (\d+) => \.(?:frame|insertFresh|insertAny|insertSubset|resetIdx)\b", sb_tbl)
                if non_reset_all is not None:
                    nr_idx = non_reset_all.group(1)
                    pm_tbls = list(re.finditer(r"(?m)^def poolMono\b[\s\S]*?(?=\ndef |\nend |\Z)", gen_block))
                    if len(pm_tbls) != 1:
                        raise RuntimeError(f"{path}: expected unique def poolMono in {namespace}")
                    pm_tbl = pm_tbls[0][0]
                    pm_row = re.search(rf"(?m)^(  \| {nr_idx} => )true$", pm_tbl)
                    if pm_row is not None:
                        mutated_pm = pm_tbl[:pm_row.start()] + f"{pm_row[1]}false" + pm_tbl[pm_row.end():]
                        new_gen = replace_once_in(gen_block, pm_tbl, mutated_pm, path, "forged non-monotone poolMono on non-resetAll branch")
                        add_mutation(preamble + ns_open + new_gen + ns_close + suffix, "forged non-monotone poolMono on non-resetAll branch")
                # 3. For temporal certificates with an active bare-buffer subscript, forge a `.resetAll .subsetPool` branch -> satisfies `stepValid` yet breaks `fairBufEqOk`/`actionAtomBufEqOk`.
                has_bare_buf_sub = (
                    namespace == "GeneratedMessageCount"
                    and has_decl_line(gen_block, "def fairSubBuf (k : Fin FairCount) : MessageCountRule.BufSubKind (Fin IdxSize) :=")
                    and ("=> .whole" in gen_block or "=> .indices [" in gen_block)
                ) or (
                    namespace == "GeneratedMessageCountTemporalSymmetry"
                    and (".whole" in gen_block or ".fixedIndices [" in gen_block)
                )
                if has_bare_buf_sub:
                    mutated_sb_eq = sb_tbl[:sb_row.start()] + f"{sb_row[1]}.resetAll .subsetPool" + sb_tbl[sb_row.end():]
                    new_gen = replace_once_in(gen_block, sb_tbl, mutated_sb_eq, path, "forged subsetPool reset violating bare-buffer fairness subscript")
                    add_mutation(preamble + ns_open + new_gen + ns_close + suffix, "forged subsetPool reset violating bare-buffer fairness subscript")
                if namespace in {"GeneratedMessageCountSymmetry", "GeneratedMessageCountTemporalSymmetry"}:
                    add_gen_decl_mutation(
                        r"^def intermediate := (.+)$",
                        lambda m: f"def intermediate := {{ ({m.group(1)}) with next := fun _ _ => False }}",
                        "disconnected message-count intermediate model",
                    )
                    if is_constrained:
                        add_gen_decl_mutation(
                            r"^def constrainedIntermediate := (.+)$",
                            lambda m: f"def constrainedIntermediate := {{ ({m.group(1)}) with constraint := fun _ => True }}",
                            "disconnected constrained message-count intermediate model",
                        )

            if namespace in {"GeneratedField", "GeneratedFieldSymmetry"}:
                # A dead-to-live write is the frame obligation's sharpest case:
                # abandoning the write must break `advance_commutes`, not just
                # the read tables.
                add_preamble_mutation(
                    "fun k f => if k = a ∧ m.writes b f = true then m.value b s.1 d w s.2.1 input f else s.2.2 k f",
                    "fun k f => if k = a ∧ False then m.value b s.1 d w s.2.1 input f else s.2.2 k f",
                    "exposed a dead-to-live write to the concrete state",
                )
                add_gen_decl_mutation(
                    r"^  readsActor := readsActor$",
                    lambda _: "  readsActor := fun _ _ => true",
                    "read dead actor fields",
                )
                if field_write_can_break_frame(lean, path, preamble + ns_open + gen_block + ns_close + suffix, namespace, lean_pool):
                    add_gen_decl_mutation(
                        r"^  writes := writes$",
                        lambda _: "  writes := fun _ _ => false",
                        "exposed dead framed fields",
                    )
                add_gen_decl_mutation(
                    r"^  readsGlobal := readsGlobal$",
                    lambda _: "  readsGlobal := fun _ _ => true",
                    "read dead fields of another actor",
                )
                add_gen_decl_mutation(
                    r"^  observed := observed$",
                    lambda _: "  observed := fun _ _ => true",
                    "observed dead field in a dead phase",
                )

            if namespace in {"GeneratedConfluence", "GeneratedConfluenceSymmetry"}:
                # 1. Non-commuting actions: force every action to read every slot so
                #    disjointness fails on every non-mutex sibling pair.
                add_gen_decl_mutation(
                    r"^  readsPhase := readsPhase\n  writesPhase := writesPhase\n  readsData := readsData\n  writesData := writesData\n  readsNat := readsNat\n  writesNat := writesNat\n  readsSet := readsSet$",
                    lambda _: "  readsPhase := fun _ _ => true\n  writesPhase := writesPhase\n  readsData := fun _ _ => true\n  writesData := writesData\n  readsNat := fun _ _ => true\n  writesNat := writesNat\n  readsSet := fun _ _ => true",
                    "non-commuting slot reads across actions",
                )
                # 2. Cyclic / non-decreasing tau measure: flatten phase ranks and
                #    nat measure kinds so strict well-founded decrease fails.
                add_gen_decl_mutation(
                    r"^  phaseRank := phaseRank\n  natMeasureKind := natMeasureKind$",
                    lambda _: "  phaseRank := fun _ _ => 1\n  natMeasureKind := fun _ => .none",
                    "cyclic non-decreasing tau measure",
                )
                # 3. Invariant-hiding diamond: mark every slot fully observed so
                #    tau transitions violate observation preservation.
                add_gen_decl_mutation(
                    r"^  obsPhaseClass := obsPhaseClass\n  obsData := obsData\n  obsNat := obsNat\n  obsSet := obsSet$",
                    lambda _: "  obsPhaseClass := fun _ p => p.val\n  obsData := fun _ => true\n  obsNat := fun _ => true\n  obsSet := fun _ => true",
                    "invariant-hiding tau diamond",
                )
                # 4. Constrained boundary crossing: mark every slot observed by
                #    CONSTRAINT so tau transitions violate `allConsPreserved`.
                if is_constrained:
                    add_gen_decl_mutation(
                        r"^  consPhaseClass := consPhaseClass\n  consData := consData\n  consNat := consNat\n  consSet := consSet$",
                        lambda _: "  consPhaseClass := fun _ p => p.val\n  consData := fun _ => true\n  consNat := fun _ => true\n  consSet := fun _ => true",
                        "tau step crossing CONSTRAINT boundary",
                    )

            def add_decouple_first_gen_mutation(label="decoupled non-automorphic generator violating coupled constants", *, min_moved=0, required=True):
                new_gen = decouple_first_lean_generator(gen_block, path, label, min_moved=min_moved)
                if new_gen is None:
                    if required:
                        raise RuntimeError(f"{path}: generator mutation target not found: {label}")
                    return
                add_mutation(preamble + ns_open + new_gen + ns_close + suffix, label)

            def add_corrupt_finperm_inv_mutation():
                # Corrupt inverse table so FinPerm.isValid fails.
                def _corrupt_inv(m):
                    prefix, to_str, inv_str = m.group(1), m.group(2), m.group(3)
                    inv = json.loads(inv_str)
                    inv[0] = [0] * len(inv[0])
                    return f"{prefix}{to_str} {json.dumps(inv)}"

                add_gen_decl_mutation(
                    r"^(def generators : List \(FinPerm groupSizes\) := \[\n  FinPerm\.ofTables )(\[\[[^\n]+\]\]) (\[\[[^\n]+\]\])",
                    _corrupt_inv,
                    "corrupted FinPerm inverse table",
                )

            if namespace == "GeneratedConfluenceSymmetry":
                # Asymmetric tau guard family breaks `allGensEquiv`.
                add_gen_decl_mutation(
                    r"^def tauGuardId \(i : Fin TauCount\) : Nat :=[\s\S]*?(?=^def tauGuardForms)",
                    lambda _: "def tauGuardId (i : Fin TauCount) : Nat :=\n  i.val\n",
                    "asymmetric tau guard across symmetric actions",
                )
                add_corrupt_finperm_inv_mutation()
                cs_group_count = int(re.search(r"(?m)^abbrev GroupCount : Nat := (\d+)$", gen_block)[1])
                if cs_group_count >= 2 and "def consts : List (ConstVal groupSizes) := [\n" in gen_block:
                    add_decouple_first_gen_mutation()

            if has_int_sorts:
                int_group_match = re.search(
                    r"(?m)^  \| (\d+) => true$",
                    gen_block.split("def groupIsInt", 1)[1].split("def varSort", 1)[0],
                )
                if int_group_match is None:
                    raise RuntimeError(f"{path}: groupIsInt has no Int scalarset group")
                int_gi = int(int_group_match.group(1))
                is_threshold = namespace == "GeneratedThresholdSymmetry"
                obs_pat = (
                    r"^(def obsTest : SymTest GroupCount cap CoreVar := )([^\n]+)$"
                    if is_threshold
                    else r"^(def obsForm : Form GroupCount [^\n]+ := )([^\n]+)$"
                )
                def _wrap_bad_form(m, bad_form, threshold=is_threshold):
                    if threshold:
                        return f"{m.group(1)}(SymTest.conj (SymTest.pure ({bad_form})) ({m.group(2)}))"
                    return f"{m.group(1)}(Form.conj ({bad_form}) {m.group(2)})"
                add_gen_decl_mutation(
                    obs_pat,
                    lambda m, gi=int_gi: _wrap_bad_form(
                        m,
                        f"Form.all (SetPred.group (fun g => g.val == {gi})) (Form.eq (Expr.localVar 0) (Expr.atom 0))",
                    ),
                    "cross-sort equality between Int scalarset key and plain atom",
                )
                add_gen_decl_mutation(
                    obs_pat,
                    lambda m, gi=int_gi: _wrap_bad_form(
                        m,
                        f"Form.all (SetPred.group (fun g => g.val == {gi})) (Form.eq (Expr.atomOp 0 [(Expr.localVar 0), (Expr.atom 0)]) (Expr.atom 0))",
                    ),
                    "cross-sort arithmetic on Int scalarset key",
                )
                add_gen_decl_mutation(
                    obs_pat,
                    lambda m, gi=int_gi: _wrap_bad_form(
                        m,
                        f"Form.all (SetPred.group (fun g => g.val == {gi})) (Form.atomRel 0 [(Expr.localVar 0), (Expr.atom 0)])",
                    ),
                    "cross-sort order comparison on Int scalarset key",
                )
                add_gen_decl_mutation(
                    obs_pat,
                    lambda m, gi=int_gi: _wrap_bad_form(
                        m,
                        f"Form.all (SetPred.group (fun g => g.val == {gi})) (Form.isABag (Expr.recLit [(0, (Expr.localVar 0))]))",
                    ),
                    "Bags!IsABag inspecting Int scalarset key in range",
                )
                var_sort_block = gen_block.split("def varSort", 1)[1].split("\n\n", 1)[0]
                if "SortTy.key" in var_sort_block:
                    def _corrupt_var_sort(m):
                        body = m.group(2)
                        corrupted, count = re.subn(
                            r"(?m)^(  \| \d+ => )[^\n]*SortTy\.key[^\n]*$",
                            r"\1SortTy.anyKeyFree",
                            body,
                            count=1,
                        )
                        if count != 1:
                            raise RuntimeError(f"{path}: varSort has no IntKey-bearing variable to corrupt")
                        return m.group(1) + corrupted
                    add_gen_decl_mutation(
                        r"^(def varSort \(v : VarId\) : SortTy GroupCount :=\n  match v\.val with\n)((?:  \| [^\n]+\n)+)",
                        _corrupt_var_sort,
                        "corrupted varSort hiding an IntKey variable as anyKeyFree",
                    )

            if namespace == "GeneratedErasedTemporal":
                # 1. Mutate the source guard/update witness in `branchStep` while keeping `branchWritesHidden = true` -> breaks `fairSubPreserved`.
                bstep_sec = gen_block.split("def branchStep", 1)[1].split("def slotUpdate", 1)[0]
                if re.search(r"some \(n \+ \(-?\d+\)\)", bstep_sec):
                    def _zero_shift(m):
                        body = m.group(2)
                        mutated, count = re.subn(r"some \(n \+ \(-?\d+\)\)", "some (n + (0))", body, count=1)
                        if count != 1:
                            raise RuntimeError(f"{path}: branchStep has no arithmetic shift witness to zero")
                        return m.group(1) + mutated
                    add_gen_decl_mutation(
                        r"^(def branchStep [^\n]+\n  match b\.val with\n)((?:  \| [^\n]+\n)+)",
                        _zero_shift,
                        "mutated source arithmetic shift to zero while keeping hidden write",
                    )
                if re.search(r"sem\.asInt \([^)]+\) = some \((-?\d+)\) ∧ sem\.asInt \([^)]+\) = some \((-?\d+)\)", bstep_sec):
                    def _same_lit(m):
                        body = m.group(2)
                        mutated, count = re.subn(
                            r"(sem\.asInt \([^)]+\) = some \((-?\d+)\) ∧ sem\.asInt \([^)]+\) = )some \((-?\d+)\)",
                            r"\1some (\2)",
                            body,
                            count=1,
                        )
                        if count != 1:
                            raise RuntimeError(f"{path}: branchStep has no distinct-int-lit witness to collapse")
                        return m.group(1) + mutated
                    add_gen_decl_mutation(
                        r"^(def branchStep [^\n]+\n  match b\.val with\n)((?:  \| [^\n]+\n)+)",
                        _same_lit,
                        "mutated source post-value to equal pre-value while keeping hidden write",
                    )
                if "some (!bv)" in bstep_sec:
                    def _noop_toggle(m):
                        body = m.group(2)
                        mutated, count = re.subn(r"some \(!bv\)", "some bv", body, count=1)
                        if count != 1:
                            raise RuntimeError(f"{path}: branchStep has no bool toggle witness to collapse")
                        return m.group(1) + mutated
                    add_gen_decl_mutation(
                        r"^(def branchStep [^\n]+\n  match b\.val with\n)((?:  \| [^\n]+\n)+)",
                        _noop_toggle,
                        "mutated source boolean toggle to no-op while keeping hidden write",
                    )
                # 2. Flip a `branchWritesHidden` true entry to false -> breaks `hiddenWritesConsistent` / `fairSubPreserved`.
                bwh_sec = gen_block.split("def branchWritesHidden", 1)[1].split("def branchStep", 1)[0]
                if re.search(r"(?m)^  \| \d+ => true$", bwh_sec):
                    def _flip_writes_hidden(m):
                        body = m.group(2)
                        flipped, count = re.subn(r"(?m)^(  \| \d+ => )true$", r"\1false", body, count=1)
                        if count != 1:
                            raise RuntimeError(f"{path}: branchWritesHidden has no true branch to flip")
                        return m.group(1) + flipped
                    add_gen_decl_mutation(
                        r"^(def branchWritesHidden \(b : Fin BranchCount\) : Bool :=\n  match b\.val with\n)((?:  \| [^\n]+\n)+)",
                        _flip_writes_hidden,
                        "claimed hidden-writing branch does not write hidden state",
                    )
                # 3. Mutate a `none` entry in `slotUpdate` on a non-writing branch -> breaks `hiddenWritesConsistent`.
                nowrite_m = re.search(r"(?m)^  \| (\d+) => false$", bwh_sec)
                if nowrite_m is not None:
                    nw_idx = nowrite_m.group(1)
                    add_gen_decl_mutation(
                        rf"^(def slotUpdate [^\n]+\n  let w := choice\.2\n  match b\.val with\n(?:[\s\S]*?))(  \| {nw_idx} => )none$",
                        lambda m: f"{m.group(1)}{m.group(2)}some (sem.boolean false)",
                        "wrote hidden slot on branch declared non-writing",
                    )

            if namespace in {
                "GeneratedSubgroupSymmetry",
                "GeneratedTemporalSubgroupSymmetry",
                "GeneratedPartialTemporalSubgroupSymmetry",
            }:
                group_count = int(re.search(r"(?m)^abbrev GroupCount : Nat := (\d+)$", gen_block)[1])
                sizes = [int(sz) for _, sz in re.findall(r"(?m)^  \| (\d+) => (\d+)$", gen_block.split("def groupSizes", 1)[1].split("abbrev VarId", 1)[0])]
                if group_count >= 2:
                    add_decouple_first_gen_mutation()
                elif sizes and sizes[0] >= 3:
                    # Single-sort non-full subgroup (e.g. Z_N or D_N): an adjacent swap
                    # `[1, 0, 2, ...]` breaks directed/undirected ring adjacency.
                    swap = list(range(sizes[0]))
                    swap[0], swap[1] = swap[1], swap[0]
                    add_gen_decl_mutation(
                        r"^(def generators : List \(FinPerm groupSizes\) := \[\n  FinPerm\.ofTables )(\[\[[^\n]+\]\]) \[\[[^\n]+\]\]",
                        lambda m, sw=swap: f"{m.group(1)}{json.dumps([sw])} {json.dumps([sw])}",
                        "non-automorphic adjacent swap violating ring constants",
                    )
                add_corrupt_finperm_inv_mutation()

            if namespace == "GeneratedThresholdSymmetry":
                sym_slot_match = re.search(r"(?m)^  \| (\d+) => some \(", gen_block)
                if sym_slot_match is not None:
                    slot_idx = sym_slot_match.group(1)
                    add_gen_decl_mutation(
                        rf"^(def cap \(k : Fin SlotCount\) : Nat :=\n  match k\.val with\n(?:  \| [^\n]*\n)*?  \| {slot_idx} => )(\d+)$",
                        lambda m: f"{m.group(1)}{int(m.group(2)) + 1}",
                        "asymmetric per-key counter cap",
                    )

            if namespace in {"GeneratedFieldSymmetry", "GeneratedThresholdSymmetry"}:
                add_gen_decl_mutation(
                    r"^def intermediate := \(model sem\)\.intermediate$",
                    lambda _: "def intermediate := { (model sem).intermediate with next := fun _ _ => False }",
                    "disconnected intermediate model",
                )
                if is_constrained:
                    add_gen_decl_mutation(
                        r"^def constrainedIntermediate := \(model sem\)\.constrainedIntermediate$",
                        lambda _: "def constrainedIntermediate := { (model sem).constrainedIntermediate with constraint := fun _ => True }",
                        "disconnected constrained intermediate model",
                    )

            if namespace == "GeneratedKeyedChooseSymmetry":
                # 1. Drop a `guardKeyAbsent` proof obligation on a source sender.
                if "StepItem.guardKeyAbsent " in gen_block:
                    add_gen_decl_mutation(
                        r"StepItem\.guardKeyAbsent ⟨\d+, by decide⟩ \d+ \d+ \[[^\]]*\] \[[^\]]*\]",
                        lambda _: "StepItem.guard (Form.truth true)",
                        "dropped guardKeyAbsent on keyed-FD source sender",
                    )
                # 2. Remove a sentinel `condExpr` guard on a derived `KeyedChooseSite`.
                if "condExpr := some (" in gen_block:
                    add_gen_decl_mutation(
                        r"condExpr := some \([^,]+, \d+\)",
                        lambda _: "condExpr := none",
                        "removed sentinel condExpr on keyed-FD CHOOSE site",
                    )
                # 3. Mutate `projField` on a `KeyedChooseSite` away from `valField`.
                if "projField := " in gen_block:
                    add_gen_decl_mutation(
                        r"projField := (\d+)",
                        lambda m: f"projField := {int(m.group(1)) + 999}",
                        "mismatched projField on keyed-FD CHOOSE site",
                    )

            if namespace == "GeneratedFreshAllocSymmetry":
                add_corrupt_finperm_inv_mutation()
                add_decouple_first_gen_mutation("decoupled coupled generator in fresh-alloc cert", min_moved=2, required=False)
                # Drop witnessSources when tblVar is omitted from VIEW.
                if "witnessSources := [(" in gen_block:
                    add_gen_decl_mutation(
                        r"^  witnessSources := \[[^\n]+\]$",
                        lambda _: "  witnessSources := []",
                        "dropped witnessSources on omitted allocator table",
                    )
                # Corrupt emptyAtom sentinel so spec_valid fails.
                add_gen_decl_mutation(
                    r"^  emptyAtom := (\d+)$",
                    lambda m: f"  emptyAtom := {int(m.group(1)) + 999}",
                    "corrupted emptyAtom allocator sentinel",
                )

            if namespace == "GeneratedSweepLine":
                # 1. Negative delta (`+ d` -> `- 1`) breaks `natMonoOk`.
                if re.search(r"\.addConst \(\d+\)", gen_block):
                    def _neg_delta(m):
                        body = m.group(2)
                        mutated, count = re.subn(r"\.addConst \(\d+\)", ".addConst (-1)", body, count=1)
                        if count != 1:
                            raise RuntimeError(f"{path}: actNatOp has no positive addConst to negate")
                        return m.group(1) + mutated
                    add_gen_decl_mutation(
                        r"^(def actNatOp [^\n]+\n  match a\.val, k\.val with\n)((?:  \| [^\n]+\n)+)",
                        _neg_delta,
                        "regressing integer delta (.addConst (-1)) in actNatOp",
                    )
                # 2. Set shrink (`.setUnion` -> `.setDiff`) breaks `setMonoOk`.
                if ".setUnion" in gen_block:
                    def _set_diff(m):
                        body = m.group(2)
                        mutated, count = re.subn(r"\.setUnion", ".setDiff", body, count=1)
                        if count != 1:
                            raise RuntimeError(f"{path}: actSetOp has no .setUnion to mutate")
                        return m.group(1) + mutated
                    add_gen_decl_mutation(
                        r"^(def actSetOp [^\n]+\n  match a\.val, j\.val with\n)((?:  \| [^\n]+\n)+)",
                        _set_diff,
                        "shrinking set operation (.setDiff) in actSetOp",
                    )
                # 3. Domain shrink (`.domGrow` -> `.domShrink`) breaks `domMonoOk`.
                if ".domGrow" in gen_block:
                    def _dom_shrink(m):
                        body = m.group(2)
                        mutated, count = re.subn(r"\.domGrow", ".domShrink", body, count=1)
                        if count != 1:
                            raise RuntimeError(f"{path}: actDomOp has no .domGrow to mutate")
                        return m.group(1) + mutated
                    add_gen_decl_mutation(
                        r"^(def actDomOp [^\n]+\n  match a\.val, f\.val with\n)((?:  \| [^\n]+\n)+)",
                        _dom_shrink,
                        "shrinking function domain (.domShrink) in actDomOp",
                    )
                # 4. Unproved initial non-negativity (`true` -> `false`) breaks `initNonNegOk`.
                if re.search(r"^def initNatNonNeg [^\n]+\n  match k\.val with\n  \| 0 => true$", gen_block, flags=re.MULTILINE):
                    add_gen_decl_mutation(
                        r"^(def initNatNonNeg [^\n]+\n  match k\.val with\n  \| 0 => )true$",
                        lambda m: f"{m.group(1)}false",
                        "unproved initial non-negativity in initNatNonNeg",
                    )
                # 5. Forward and inverse permutation corruption (when GCount > 0 and natPerm moves a slot).
                moved_nat = re.search(r"(?m)^def natPerm [^\n]+\n  match g\.val, i\.val with\n  \| \d+, (\d+) => ⟨(\d+), by decide⟩$", gen_block)
                if moved_nat is not None:
                    slot_idx = moved_nat.group(1)
                    add_gen_decl_mutation(
                        r"^(def natPerm [^\n]+\n  match g\.val, i\.val with\n  \| \d+, \d+ => )⟨\d+, by decide⟩$",
                        lambda m, idx=slot_idx: f"{m.group(1)}⟨{idx}, by decide⟩",
                        "corrupted non-bijective natPerm forward permutation",
                    )
                    add_gen_decl_mutation(
                        r"^(def natPermInv [^\n]+\n  match g\.val, i\.val with\n  \| \d+, (\d+) => )⟨\d+, by decide⟩$",
                        lambda m: f"{m.group(1)}⟨{m.group(2)}, by decide⟩",
                        "corrupted natPermInv bijection inverse",
                    )

            if namespace == "GeneratedStubbornPor":
                def _eval_nat_dispatch(expr: str, var: str, count: int) -> list[int]:
                    tokens = re.findall(r"\(|\)|if|then|else|<|[A-Za-z_][A-Za-z0-9_.]*|0x[0-9a-fA-F]+|\d+", expr)
                    pos = 0

                    def parse_node():
                        nonlocal pos
                        if pos >= len(tokens):
                            raise RuntimeError(f"{path}: unexpected end of dispatch expression: {expr}")
                        if tokens[pos] == "(":
                            pos += 1
                            val = parse_node()
                            if pos >= len(tokens) or tokens[pos] != ")":
                                raise RuntimeError(f"{path}: missing ')' in dispatch expression: {expr}")
                            pos += 1
                            return val
                        if tokens[pos] == "if":
                            pos += 1
                            if pos + 2 >= len(tokens) or tokens[pos] != f"{var}.val" or tokens[pos + 1] != "<":
                                raise RuntimeError(f"{path}: unexpected if-condition in dispatch expression: {expr}")
                            mid = int(tokens[pos + 2], 0)
                            pos += 3
                            if pos >= len(tokens) or tokens[pos] != "then":
                                raise RuntimeError(f"{path}: missing 'then' in dispatch expression: {expr}")
                            pos += 1
                            lo_fn = parse_node()
                            if pos >= len(tokens) or tokens[pos] != "else":
                                raise RuntimeError(f"{path}: missing 'else' in dispatch expression: {expr}")
                            pos += 1
                            hi_fn = parse_node()
                            return lambda i, m=mid, lf=lo_fn, hf=hi_fn: lf(i) if i < m else hf(i)
                        lit = int(tokens[pos], 0)
                        pos += 1
                        return lambda _i, v=lit: v

                    fn = parse_node()
                    if pos != len(tokens):
                        raise RuntimeError(f"{path}: trailing tokens in dispatch expression: {expr}")
                    return [fn(i) for i in range(count)]

                act_count_m = re.search(r"(?m)^abbrev ActCount : Nat := (\d+)$", gen_block)
                inv_m = re.search(r"(?m)^(def invisibleMask : Nat := )([^\n]+)$", gen_block)
                nes_m = re.search(r"(?m)^(def nesMask [^\n]+\n  )([^\n]+)$", gen_block)
                indep_m = re.search(r"(?m)^(def independentMask \()_?(a : Fin ActCount\) : Nat :=\n  )([^\n]+)$", gen_block)
                int_m = re.search(r"(?m)^(def interferenceMask [^\n]+\n  )([^\n]+)$", gen_block)
                if act_count_m is None or inv_m is None:
                    raise RuntimeError(f"{path}: missing ActCount or invisibleMask in GeneratedStubbornPor")
                if nes_m is None:
                    raise RuntimeError(f"{path}: missing def nesMask in GeneratedStubbornPor")
                if indep_m is None:
                    raise RuntimeError(f"{path}: missing def independentMask in GeneratedStubbornPor")
                if int_m is None or "0x" not in int_m.group(2):
                    raise RuntimeError(f"{path}: missing non-empty interferenceMask in GeneratedStubbornPor")

                act_count = int(act_count_m.group(1))
                all_acts_mask = (1 << act_count) - 1

                # 1. Drop a true enabler from `nesMask` -> `nesSound` must fail
                #    (inapplicable when all NES masks are legitimately zero, e.g. guard-free
                #    or upper-bound-only monotonic-counter plans).
                if "0x" in nes_m.group(2):
                    def _drop_nes_enabler(m):
                        body = m.group(2)
                        mutated, count = re.subn(r"0x[0-9a-f]+", "0", body, count=1)
                        if count != 1:
                            raise RuntimeError(f"{path}: failed to zero a non-empty nesMask entry")
                        return m.group(1) + mutated
                    add_gen_decl_mutation(
                        r"^(def nesMask [^\n]+\n  )([^\n]+)$",
                        _drop_nes_enabler,
                        "dropped true enabler from nesMask",
                    )

                # 2. Corrupt `independentMask`: mark conflicting writers independent when at least
                #    one distinct pair is dependent (`indepSound` must fail); when every distinct
                #    pair is already independent, mark self-actions independent (`indepIrrefl` must fail).
                indep_vals = _eval_nat_dispatch(indep_m.group(3), "a", act_count)
                has_dependent_pair = any(indep_vals[i] != (all_acts_mask ^ (1 << i)) for i in range(act_count))
                if has_dependent_pair:
                    add_gen_decl_mutation(
                        r"^(def independentMask \()_?(a : Fin ActCount\) : Nat :=\n  )([^\n]+)$",
                        lambda m: f"{m.group(1)}{m.group(2)}(2 ^ ActCount - 1) ^^^ (1 <<< a.val)",
                        "marked conflicting writers independent",
                    )
                else:
                    add_gen_decl_mutation(
                        r"^(def independentMask \()_?(a : Fin ActCount\) : Nat :=\n  )([^\n]+)$",
                        lambda m, full=all_acts_mask: f"{m.group(1)}_{m.group(2)}0x{full:x}",
                        "marked self-action independent",
                    )

                # 3. Mark visible actions invisible -> `invisibleSound` must fail
                #    (inapplicable when all actions are already invisible).
                if int(inv_m.group(2), 0) != all_acts_mask:
                    add_gen_decl_mutation(
                        r"^(def invisibleMask : Nat := )([^\n]+)$",
                        lambda m, full=all_acts_mask: f"{m.group(1)}0x{full:x}",
                        "marked visible action invisible",
                    )

                # 4. Drop a dependent action from `interferenceMask` -> `interferenceSound` must fail
                #    (always applicable because every action interferes with itself).
                def _drop_interference(m):
                    body = m.group(2)
                    mutated, count = re.subn(r"0x[0-9a-f]+", "0", body, count=1)
                    if count != 1:
                        raise RuntimeError(f"{path}: failed to clear an interferenceMask entry")
                    return m.group(1) + mutated
                add_gen_decl_mutation(
                    r"^(def interferenceMask [^\n]+\n  )([^\n]+)$",
                    _drop_interference,
                    "dropped dependent action from interferenceMask",
                )

                # 5. Corrupt `actPerm` when symmetry generators permute actions -> bijection/equivariance must fail.
                ap_m = re.search(r"(?m)^(def actPerm [^\n]+\n  )([^\n]+)$", gen_block)
                if ap_m is not None and "by decide" in ap_m.group(2):
                    def _corrupt_act_perm(m):
                        body = m.group(2)
                        mutated, count = re.subn(r"⟨\d+, by decide⟩", "a", body, count=1)
                        if count != 1:
                            raise RuntimeError(f"{path}: failed to corrupt moved actPerm entry")
                        return m.group(1) + mutated
                    add_gen_decl_mutation(
                        r"^(def actPerm [^\n]+\n  )([^\n]+)$",
                        _corrupt_act_perm,
                        "corrupted non-bijective actPerm action permutation",
                    )

            after_pat = (
                r"^def after := reduced \(before sem\) \(tauPrio sem\)$"
                if namespace == "GeneratedConfluence"
                else (
                    r"^def after := \(model sem\)\.concrete$"
                    if namespace in {"GeneratedSweepLine", "GeneratedStubbornPor"}
                    else r"^def after := \(model sem\)\.reduced$"
                )
            )
            after_base = (
                "reduced (before sem) (tauPrio sem)"
                if namespace == "GeneratedConfluence"
                else ("(model sem).concrete" if namespace in {"GeneratedSweepLine", "GeneratedStubbornPor"} else "(model sem).reduced")
            )
            if namespace in {"GeneratedLive", "GeneratedFreshAllocSymmetry"} or is_partial:
                add_gen_decl_mutation(
                    after_pat,
                    lambda _: "def after := { (model sem).reduced with next := fun _ _ => False }",
                    "discarded quotient successors",
                )
                add_gen_decl_mutation(
                    after_pat,
                    lambda _: "def after := { (model sem).reduced with initial := fun _ => False }",
                    "discarded quotient initialization",
                )
            if namespace in {
                "GeneratedDerivedState",
                "GeneratedSequentialProjection",
                "GeneratedSequentialSymmetry",
                "GeneratedMessageCount",
                "GeneratedMessageCountSymmetry",
                "GeneratedMessageCountTemporalSymmetry",
            }:
                if not is_constrained:
                    add_gen_decl_mutation(
                        r"^def after := (.+)$",
                        lambda m: f"def after := {{ ({m.group(1)}) with safe := fun _ => True }}",
                        "changed reduced observation",
                    )
            elif namespace == "GeneratedConfluenceSymmetry":
                if not is_constrained:
                    add_gen_decl_mutation(
                        r"^(def after \(rep : Quotient \(model sem\)\.orbitQuotient\.setoid → SlotState groupSizes A PCount PhaseCount DCount NCount SCount\) :=\n)  \(model sem\)\.reduced rep$",
                        lambda m: f"{m.group(1)}  {{ (model sem).reduced rep with safe := fun _ => True }}",
                        "changed reduced observation",
                    )
            elif not is_constrained:
                # A constrained certificate's obligations run through
                # `constrainedAfter`; the uncoupled `after` record may be unused
                # there, so the mutation would be inert rather than rejected.
                add_gen_decl_mutation(
                    after_pat,
                    lambda _, base=after_base: f"def after := {{ {base} with safe := fun _ => True }}",
                    "changed reduced observation",
                )
            if is_constrained:
                if namespace in {
                    "GeneratedDerivedState",
                    "GeneratedSequentialProjection",
                    "GeneratedSequentialSymmetry",
                    "GeneratedMessageCount",
                    "GeneratedMessageCountSymmetry",
                    "GeneratedMessageCountTemporalSymmetry",
                }:
                    for field_name, args_sig, label in (
                        ("constraint", "a", "negated reduced state constraint"),
                        ("initSafe", "a", "negated reduced initSafe"),
                        ("actionSafe", "a b", "negated reduced actionSafe"),
                        ("actionConstraint", "a b", "negated reduced actionConstraint"),
                    ):
                        add_gen_decl_mutation(
                            r"^def constrainedAfter := (.+)$",
                            lambda m, fn=field_name, sig=args_sig: f"def constrainedAfter := {{ ({m.group(1)}) with {fn} := fun {sig} => ¬ ({m.group(1)}).{fn} {sig} }}",
                            label,
                        )
                elif namespace == "GeneratedConfluenceSymmetry":
                    cs_pat = r"^(def constrainedAfter \(rep : Quotient \(model sem\)\.orbitQuotient\.setoid → SlotState groupSizes A PCount PhaseCount DCount NCount SCount\) :=\n)  \(model sem\)\.constrainedReduced rep$"
                    for field_expr, label in (
                        ("constraint := fun a => ¬ ((model sem).constrainedReduced rep).constraint a", "negated reduced state constraint"),
                        ("initSafe := fun a => ¬ ((model sem).constrainedReduced rep).initSafe a", "negated reduced initSafe"),
                        ("actionSafe := fun a b => ¬ ((model sem).constrainedReduced rep).actionSafe a b", "negated reduced actionSafe"),
                        ("actionConstraint := fun a b => ¬ ((model sem).constrainedReduced rep).actionConstraint a b", "negated reduced actionConstraint"),
                        ("toSystem := { ((model sem).constrainedReduced rep).toSystem with safe := fun a => ((model sem).constrainedReduced rep).constraint a → ((model sem).constrainedReduced rep).safe a }", "relaxed reduced safety outside CONSTRAINT while preserving admitted-state checks"),
                    ):
                        add_gen_decl_mutation(
                            cs_pat,
                            lambda m, fe=field_expr: f"{m.group(1)}  {{ (model sem).constrainedReduced rep with {fe} }}",
                            label,
                        )
                else:
                    constrained_base = (
                        "(model sem).constrainedConcrete"
                        if namespace in {"GeneratedSweepLine", "GeneratedStubbornPor"}
                        else "(model sem).constrainedReduced"
                    )
                    constrained_pat = (
                        r"^def constrainedAfter := \(model sem\)\.constrainedConcrete$"
                        if namespace in {"GeneratedSweepLine", "GeneratedStubbornPor"}
                        else r"^def constrainedAfter := \(model sem\)\.constrainedReduced$"
                    )
                    constrained_fields = [
                        (f"constraint := fun a => ¬ {constrained_base}.constraint a", "negated reduced state constraint"),
                        (f"initSafe := fun a => ¬ {constrained_base}.initSafe a", "negated reduced initSafe"),
                        (f"actionSafe := fun a b => ¬ {constrained_base}.actionSafe a b", "negated reduced actionSafe"),
                        (f"actionConstraint := fun a b => ¬ {constrained_base}.actionConstraint a b", "negated reduced actionConstraint"),
                    ]
                    if namespace == "GeneratedConfluence":
                        constrained_fields.append((
                            f"toSystem := {{ {constrained_base}.toSystem with safe := fun a => {constrained_base}.constraint a → {constrained_base}.safe a }}",
                            "relaxed reduced safety outside CONSTRAINT while preserving admitted-state checks",
                        ))
                    for field_expr, label in constrained_fields:
                        add_gen_decl_mutation(
                            constrained_pat,
                            lambda _, fe=field_expr, base=constrained_base: f"def constrainedAfter := {{ {base} with {fe} }}",
                            label,
                        )
            if has_const_expanded:
                add_gen_decl_mutation(
                    r'^(def constSubstExpanded \(i : Fin ConstSubstCount\) : String :=\n(?:  .*\n)*?  *if i\.val = 0 then )"((?:[^"\\]|\\.)*)"( else "")$',
                    lambda m: f'{m.group(1)}"{m.group(2)}_mismatch"{m.group(3)}',
                    "mismatched constant substitution expansion",
                )
                add_gen_decl_mutation(
                    r"^  \(hModel : sys \(fun i => eval \(constSubstExpanded i\)\) = before sem\) :$",
                    lambda _: '  (hModel : sys (fun _ => eval "") = before sem) :',
                    "disconnected constant substitution model expansion",
                )
            if has_def_declared:
                for fn, label in (
                    ("defSubstDeclared", "mismatched declared override expansion"),
                    ("defSubstAppliedCanonical", "mismatched canonical applied expansion"),
                ):
                    add_gen_decl_mutation(
                        rf'^(def {fn} \(i : Fin DefSubstCount\) : String :=\n(?:  .*\n)*?  *if i\.val = 0 then )"((?:[^"\\]|\\.)*)"( else "")$',
                        lambda m: f'{m.group(1)}"{m.group(2)}_mismatch"{m.group(3)}',
                        label,
                    )
                add_gen_decl_mutation(
                    r"^  \(hModel : sys \(fun i => eval \(defSubstAppliedCanonical i\)\) = before sem\) :$",
                    lambda _: '  (hModel : sys (fun _ => eval "") = before sem) :',
                    "disconnected definition override model expansion",
                )

    return namespace, theorems, axioms, mutated_sources


def check_mutation(lean, path, item, preamble_cache=None):
    mutated, label, unchanged_preamble, *rest = item
    kernel_prefix = rest[0] if rest else None
    with tempfile.TemporaryDirectory(prefix="tlx-generated-proof-") as tmp:
        bad = Path(tmp) / "Broken.lean"
        if unchanged_preamble is not None and preamble_cache is not None:
            rejected = preamble_cache.invoke_with_preamble(bad, unchanged_preamble, mutated)
        elif kernel_prefix is not None and preamble_cache is not None:
            rejected = preamble_cache.invoke_kernel_rejection(bad, kernel_prefix, mutated)
        else:
            bad.write_text((unchanged_preamble or "") + mutated)
            rejected = invoke(lean, bad)
    if any(marker in rejected.stdout for marker in MALFORMED_ERROR_MARKERS):
        raise RuntimeError(f"{path}: mutation produced malformed Lean error (bad split or scope): {label}\n{rejected.stdout}")
    if rejected.returncode == 0 or not any(marker in rejected.stdout for marker in REJECTION_ERROR_MARKERS):
        raise RuntimeError(f"{path}: mutation was not rejected: {label}\n{rejected.stdout}")
    return {"change": label, "diagnostic": rejected.stdout}


def verify(lean, path, negative, lean_pool=None, preamble_cache=None):
    namespace, theorems, axioms, mutated_sources = plan_certificate(lean, path, negative, lean_pool, run_positive=True)
    mutations = []
    if negative:
        if preamble_cache is not None:
            preamble_cache.precompile([item[2] for item in mutated_sources], lean_pool=lean_pool)
        if lean_pool is not None:
            mutations = list(lean_pool.map(lambda item: check_mutation(lean, path, item, preamble_cache), mutated_sources))
        else:
            mutations = [check_mutation(lean, path, item, preamble_cache) for item in mutated_sources]

    return build_receipt(path, namespace, len(theorems), axioms, mutations)


def partition_sharded_tasks(spec_sizes, tasks, shard_total):
    """Deterministically partition positive and negative checks across `shard_total` shards.

    Balances positive checks largest-first so heavy standalone certificates do not
    cluster onto one shard, co-locates mutations sharing the same cacheable prefix
    so each `.olean` compiles once across all shards, then balances remaining
    standalone mutations largest-first. Orders each shard heaviest-first to reduce
    worker-pool tail latency.
    """
    pos = []
    cached_groups = {}
    kernel_groups = {}
    standalone_neg = []
    for task in tasks:
        kind, cert_idx, payload = task
        if kind == "pos":
            pos.append((spec_sizes[cert_idx], cert_idx, task))
        else:
            body, label, pre, *rest = payload
            kpre = rest[0] if rest else None
            if pre is not None:
                key = hashlib.sha256(pre.encode("utf-8")).hexdigest()[:16]
                cached_groups.setdefault(key, []).append(task)
            elif kpre is not None:
                key = hashlib.sha256(kpre.encode("utf-8")).hexdigest()[:16]
                kernel_groups.setdefault(key, []).append(task)
            else:
                standalone_neg.append((len(body), cert_idx, label, task))

    buckets = [[] for _ in range(shard_total)]
    loads = [0] * shard_total

    for sz, _, task in sorted(pos, key=lambda x: (-x[0], x[1])):
        shard = min(range(shard_total), key=lambda i: (loads[i], i))
        buckets[shard].append((sz, 0, task[1], "", task))
        loads[shard] += sz

    chunks = []
    for key, items in sorted(cached_groups.items()):
        pre_sz = len(items[0][2][2])
        if len(items) == 1:
            t = items[0]
            standalone_neg.append((len(t[2][0]) + pre_sz, t[1], t[2][1], t))
            continue
        weight = pre_sz + sum(len(t[2][0]) for t in items)
        chunks.append((weight, f"p:{key}", items, False))
    for key, items in sorted(kernel_groups.items()):
        kpre_sz = len(items[0][2][3])
        chunks.append((kpre_sz, f"k:{key}", items, True))
    for weight, _, items, is_kernel in sorted(chunks, key=lambda x: (-x[0], x[1])):
        shard = min(range(shard_total), key=lambda i: (loads[i], i))
        for idx, t in enumerate(items):
            item_sz = (len(t[2][3]) if idx == 0 else 0) if is_kernel else len(t[2][0])
            buckets[shard].append((item_sz, 1, t[1], t[2][1], t))
        loads[shard] += weight

    for sz, cert_idx, label, task in sorted(standalone_neg, key=lambda x: (-x[0], x[1], x[2])):
        shard = min(range(shard_total), key=lambda i: (loads[i], i))
        buckets[shard].append((sz, 1, cert_idx, label, task))
        loads[shard] += sz

    return [[item[4] for item in sorted(b, key=lambda x: (-x[0], x[1], x[2], x[3]))] for b in buckets]


def verify_sharded(lean, paths, negative, workers, shard_index, shard_total, preamble_cache=None):
    """Run a deterministic load-balanced, prefix-aware shard of all positive and negative Lean checks.

    Sharding at the individual-check level balances heavy certificates and
    co-locates shared cached prefixes while ensuring that shards 1/N..N/N
    together run the exact same checks as an unsharded run.
    """
    specs = []
    spec_sizes = []
    tasks = []
    for cert_idx, path in enumerate(paths):
        namespace, theorems, _, mutated_sources = plan_certificate(lean, path, negative, lean_pool=None, run_positive=False)
        specs.append((path, namespace, theorems))
        spec_sizes.append(path.stat().st_size)
        tasks.append(("pos", cert_idx, None))
        for item in mutated_sources:
            tasks.append(("neg", cert_idx, item))

    selected = partition_sharded_tasks(spec_sizes, tasks, shard_total)[shard_index - 1]

    def run_task(task):
        kind, cert_idx, payload = task
        path, namespace, theorems = specs[cert_idx]
        if kind == "pos":
            return ("pos", cert_idx, check_positive(lean, path, namespace, theorems))
        return ("neg", cert_idx, check_mutation(lean, path, payload, preamble_cache))

    selected_preambles = [payload[2] for kind, _, payload in selected if kind == "neg" and payload[2] is not None]
    if workers == 1:
        if preamble_cache is not None:
            preamble_cache.precompile(selected_preambles)
        outcomes = [run_task(t) for t in selected]
    else:
        with ThreadPoolExecutor(max_workers=workers) as lean_pool:
            if preamble_cache is not None:
                preamble_cache.precompile(selected_preambles, lean_pool=lean_pool)
            outcomes = list(lean_pool.map(run_task, selected))

    by_cert = {i: {"axioms": None, "mutations": []} for i in range(len(specs))}
    pos_count = neg_count = 0
    for kind, cert_idx, value in outcomes:
        if kind == "pos":
            by_cert[cert_idx]["axioms"] = value
            pos_count += 1
        else:
            by_cert[cert_idx]["mutations"].append(value)
            neg_count += 1

    results = []
    for cert_idx, (path, namespace, theorems) in enumerate(specs):
        entry = by_cert[cert_idx]
        if entry["axioms"] is None and not entry["mutations"]:
            continue
        audits = len(theorems) if entry["axioms"] is not None else 0
        results.append(build_receipt(path, namespace, audits, entry["axioms"] or {}, entry["mutations"]))
    print(f"Shard {shard_index}/{shard_total}: {pos_count} positive, {neg_count} negative checks passed")
    return results


def find_lean(requested):
    lean = shutil.which(requested)
    if lean is None and requested == "lean":
        candidate = Path.home() / ".elan" / "bin" / "lean"
        if candidate.is_file() and os.access(candidate, os.X_OK):
            lean = str(candidate)
    if lean is None:
        return None
    return os.path.abspath(lean)  # Preserve an elan dispatcher's invoked name.


def find_tlx(requested):
    if requested:
        path = Path(requested)
        if path.is_file() and os.access(path, os.X_OK):
            return str(path.resolve())
        found = shutil.which(requested)
        return os.path.abspath(found) if found else None
    for rel in ("target/test-release/tlx", "target/release/tlx", "target/debug/tlx"):
        candidate = ROOT / rel
        if candidate.is_file() and os.access(candidate, os.X_OK):
            return str(candidate)
    found = shutil.which("tlx")
    return os.path.abspath(found) if found else None


def generate_default_certificates(tlx, workdir):
    generated = []
    covered = set()
    for index, (namespace, subcommand, spec_rel, inline_cfg, extra_args, ok_codes) in enumerate(DEFAULT_CASES):
        spec = ROOT / spec_rel
        # One output directory per case: several cases share a namespace, and
        # each run must produce exactly one certificate for the assertion below.
        case_dir = workdir / namespace / f"{index:02d}-{Path(spec_rel).stem}"
        case_dir.mkdir(parents=True, exist_ok=True)
        if subcommand == "optimize":
            out_dir = case_dir / "out"
            cmd = [tlx, "optimize", str(spec), "-output", str(out_dir), *extra_args]
            _run_tlx(cmd, namespace, "optimize", ok_codes)
            cert = out_dir / "Optimization.lean"
        else:
            proof_dir = case_dir / "proofs"
            cmd = [tlx, "check", str(spec)]
            if inline_cfg is not None:
                cfg_path = case_dir / "Model.cfg"
                cfg_path.write_text(inline_cfg)
                cmd.extend(["-config", str(cfg_path)])
            cmd.extend(["-proofdir", str(proof_dir), *extra_args])
            result = _run_tlx(cmd, namespace, "check", ok_codes)
            all_certs = sorted(proof_dir.glob("*/*.lean"))
            certs = [c for c in all_certs if re.search(rf"(?m)^namespace TlxOptimization\.{re.escape(namespace)}$", c.read_text())]
            if len(certs) != 1:
                raise RuntimeError(
                    f"{namespace}: expected 1 generated certificate with namespace TlxOptimization.{namespace} under {proof_dir}, "
                    f"found {len(certs)} (all: {all_certs})\n{result.stdout}"
                )
            cert = certs[0]
        if not re.search(rf"(?m)^namespace TlxOptimization\.{re.escape(namespace)}$", cert.read_text()):
            raise RuntimeError(f"{namespace}: generated {cert} does not contain expected namespace TlxOptimization.{namespace}")
        covered.add(namespace)
        generated.append(cert)
    missing = set(SUPPORTED_NAMESPACES) - covered
    if missing:
        raise RuntimeError(f"default certificate suite does not cover namespaces: {sorted(missing)}")
    if not any("def defSubstAppliedCanonical" in cert.read_text() for cert in generated):
        raise RuntimeError("default certificate suite does not exercise a .cfg override obligation")
    return generated


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("files", type=Path, nargs="*", help="generated Optimization.lean files (omit to generate and verify all supported certificate families)")
    parser.add_argument("--lean", default="lean")
    parser.add_argument("--tlx", default="", help="tlx binary used to generate certificates when no files are given")
    parser.add_argument("--jobs", type=int, default=min(os.cpu_count() or 1, 4), help="parallel Lean verifications (default: min(cpus, 4))")
    parser.add_argument("--shard", type=parse_shard, default=None, metavar="INDEX/TOTAL", help="run only deterministic 1-based shard INDEX of TOTAL across all checks")
    parser.add_argument("--negative", action="store_true", help="also require deliberately broken proofs to fail")
    parser.add_argument("--report", type=Path, help="write a JSON receipt after all checks pass")
    args = parser.parse_args()
    lean = find_lean(args.lean)
    if lean is None:
        parser.error(f"Lean executable not found: {args.lean}")
    try:
        version = subprocess.run([lean, "--version"], capture_output=True, text=True, timeout=30, check=True).stdout.strip()
        with tempfile.TemporaryDirectory(prefix="tlx-generated-suite-") as tmp:
            if args.files:
                paths = [p.resolve() for p in args.files]
            else:
                tlx = find_tlx(args.tlx)
                if tlx is None:
                    raise RuntimeError("tlx binary not found; build with `cargo build --profile test-release -p tlx` or pass --tlx")
                paths = generate_default_certificates(tlx, Path(tmp))
            workers = max(1, args.jobs)
            preamble_cache = None
            if args.negative:
                cache_dir = Path(tmp) / "preambles"
                cache_dir.mkdir(parents=True, exist_ok=True)
                preamble_cache = PreambleCache(lean, cache_dir)
            if args.shard is not None and args.shard[1] > 1:
                results = verify_sharded(lean, paths, args.negative, workers, args.shard[0], args.shard[1], preamble_cache=preamble_cache)
            elif workers == 1:
                results = [verify(lean, p, args.negative, preamble_cache=preamble_cache) for p in paths]
            else:
                with ThreadPoolExecutor(max_workers=min(workers, len(paths))) as outer_pool, \
                     ThreadPoolExecutor(max_workers=workers) as lean_pool:
                    results = list(outer_pool.map(lambda p: verify(lean, p, args.negative, lean_pool, preamble_cache=preamble_cache), paths))
        if args.report:
            args.report.write_text(json.dumps({"lean": version, "trust_level": 0, "results": results}, indent=2) + "\n")
    except (OSError, RuntimeError, subprocess.SubprocessError) as error:
        parser.exit(1, f"{error}\n")


if __name__ == "__main__":
    main()
