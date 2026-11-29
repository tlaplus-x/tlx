---- MODULE IntScalarset ----
EXTENDS Naturals, FiniteSets

CONSTANTS Key, Limit

VARIABLES owner, count, ts

Init ==
  /\ owner = [k \in Key |-> k]
  /\ count = [k \in Key |-> 0]
  /\ ts = 0

Bump(k) ==
  /\ ts < Limit
  /\ count[k] < Limit
  /\ ts' = ts + 1
  /\ count' = [count EXCEPT ![k] = @ + 1]
  /\ UNCHANGED owner

Transfer(k1, k2) ==
  /\ k1 # k2
  /\ owner[k1] = k1
  /\ owner' = [owner EXCEPT ![k1] = k2]
  /\ UNCHANGED <<count, ts>>

Next ==
  \/ \E k \in Key : Bump(k)
  \/ \E k1, k2 \in Key : Transfer(k1, k2)

TypeOK ==
  /\ owner \in [Key -> Key]
  /\ count \in [Key -> 0..Limit]
  /\ ts \in 0..Limit

Inv ==
  /\ TypeOK
  /\ \A k \in Key : count[k] <= ts
====
