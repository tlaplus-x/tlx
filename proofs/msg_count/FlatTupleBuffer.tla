---- MODULE FlatTupleBuffer ----
EXTENDS Naturals, FiniteSets

VARIABLES pool, rcvd

Msg == {1, 2} \X {1, 2} \X {0}

Init ==
  /\ pool = Msg
  /\ rcvd = {}

Next ==
  (\E m \in pool : m \notin rcvd /\ rcvd' = rcvd \cup {m} /\ UNCHANGED pool)
  \/ UNCHANGED <<pool, rcvd>>

TypeOK ==
  /\ rcvd \in SUBSET Msg
  /\ rcvd \subseteq pool

TagCountBound ==
  /\ Cardinality({m \in rcvd : m[1] = 1 /\ m[3] = 0}) <= 2
  /\ Cardinality({m \in rcvd : m[1] = 2 /\ m[3] = 0}) <= 2
====
