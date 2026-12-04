---- MODULE ConstrainedDrain ----
EXTENDS Naturals, FiniteSets

CONSTANTS Workers, Items, MaxShared

VARIABLES pc, pending, shared

Limit == MaxShared
MCLimit == MaxShared

Init ==
  /\ pc = [w \in Workers |-> "prep"]
  /\ pending = [w \in Workers |-> Items]
  /\ shared = 0

\* Tier-0 strict decrease (`prep -> drain`), refilling the lower-tier `pending[w]`
\* set while keeping `shared` unchanged.
Advance(w) ==
  /\ pc[w] = "prep"
  /\ pc' = [pc EXCEPT ![w] = "drain"]
  /\ pending' = [pending EXCEPT ![w] = Items]
  /\ UNCHANGED shared

\* Tier-1 strict decrease (`|pending[w]|` drops by 1) while holding `pc[w]` fixed.
Drain(w) ==
  /\ pc[w] = "drain"
  /\ pending[w] /= {}
  /\ LET x == CHOOSE y \in pending[w] : TRUE
     IN pending' = [pending EXCEPT ![w] = pending[w] \ {x}]
  /\ UNCHANGED <<pc, shared>>

\* Shared state commit: reads and writes `shared`, so it is NOT a tau action.
Commit(w) ==
  /\ pc[w] = "drain"
  /\ pending[w] = {}
  /\ shared < Limit
  /\ shared' = shared + 1
  /\ pc' = [pc EXCEPT ![w] = "prep"]
  /\ UNCHANGED pending

Next ==
  \E w \in Workers : Advance(w) \/ Drain(w) \/ Commit(w)

TypeOK ==
  /\ pc \in [Workers -> {"prep", "drain"}]
  /\ pending \in [Workers -> SUBSET Items]
  /\ shared \in 0..Limit

Safety == shared <= Limit

InitProp == shared = 0

StateCon == shared <= Limit /\ (\A w \in Workers : Cardinality(pending[w]) <= Cardinality(Items))

MonotoneShared == [][shared' >= shared]_shared
====
