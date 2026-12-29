---- MODULE MonotoneConsensus ----
EXTENDS Naturals, FiniteSets

CONSTANTS Nodes, MaxTerm
VARIABLES durableState, volatileTerm, msgs, reconfigCount

Init ==
  /\ durableState = [i \in Nodes |-> [currentTerm |-> 0]]
  /\ volatileTerm = [i \in Nodes |-> 0]
  /\ msgs = {}
  /\ reconfigCount = 0

BumpTerm(i) ==
  /\ durableState[i].currentTerm < MaxTerm
  /\ durableState' = [durableState EXCEPT ![i].currentTerm = @ + 1]
  /\ volatileTerm' = [volatileTerm EXCEPT ![i] = durableState[i].currentTerm + 1]
  /\ msgs' = msgs \cup {[src |-> i, mterm |-> durableState[i].currentTerm + 1]}
  /\ UNCHANGED reconfigCount

UpdateTerm(i) ==
  /\ \E m \in msgs :
       /\ m.mterm > durableState[i].currentTerm
       /\ durableState' = [durableState EXCEPT ![i].currentTerm = m.mterm]
       /\ volatileTerm' = [volatileTerm EXCEPT ![i] = m.mterm]
  /\ UNCHANGED <<msgs, reconfigCount>>

Speculate(i) ==
  /\ volatileTerm[i] < MaxTerm + 1
  /\ volatileTerm' = [volatileTerm EXCEPT ![i] = @ + 1]
  /\ UNCHANGED <<durableState, msgs, reconfigCount>>

Restart(i) ==
  /\ volatileTerm[i] > durableState[i].currentTerm
  /\ volatileTerm' = [volatileTerm EXCEPT ![i] = durableState[i].currentTerm]
  /\ UNCHANGED <<durableState, msgs, reconfigCount>>

Reconfig ==
  /\ reconfigCount < 1
  /\ reconfigCount' = reconfigCount + 1
  /\ UNCHANGED <<durableState, volatileTerm, msgs>>

Next ==
  \/ \E i \in Nodes : BumpTerm(i) \/ UpdateTerm(i) \/ Speculate(i) \/ Restart(i)
  \/ Reconfig

TypeOK ==
  /\ \A i \in Nodes : durableState[i].currentTerm \in 0..MaxTerm
  /\ \A i \in Nodes : volatileTerm[i] \in 0..(MaxTerm + 1)
  /\ reconfigCount \in 0..1

DurableLeVolatile ==
  \A i \in Nodes : durableState[i].currentTerm <= volatileTerm[i]
====
