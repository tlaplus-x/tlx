---- MODULE CoupledIntKey ----
EXTENDS TLC, Naturals

CONSTANTS Client, Key, c1, c2, Limit

VARIABLES next_ts, client_ts, locks

ClientPrimary == c1 :> 1 @@ c2 :> 2

Init ==
  /\ next_ts = 0
  /\ client_ts = [c \in Client |-> 0]
  /\ locks = [k \in Key |-> {}]

Acquire(c) ==
  /\ next_ts < Limit
  /\ locks[ClientPrimary[c]] = {}
  /\ next_ts' = next_ts + 1
  /\ client_ts' = [client_ts EXCEPT ![c] = next_ts']
  /\ locks' = [locks EXCEPT ![ClientPrimary[c]] = @ \cup {[primary |-> ClientPrimary[c], ts |-> next_ts']}]

Release(c) ==
  /\ locks[ClientPrimary[c]] # {}
  /\ locks' = [locks EXCEPT ![ClientPrimary[c]] = {}]
  /\ UNCHANGED <<next_ts, client_ts>>

Next ==
  \/ \E c \in Client : Acquire(c)
  \/ \E c \in Client : Release(c)

TypeOK ==
  /\ next_ts \in 0..Limit
  /\ client_ts \in [Client -> 0..Limit]
  /\ locks \in [Key -> SUBSET [primary : Key, ts : 0..Limit]]

LockBound ==
  \A k \in Key : \A l \in locks[k] : l.ts <= next_ts
====
