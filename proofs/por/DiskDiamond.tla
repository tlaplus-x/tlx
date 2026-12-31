---- MODULE DiskDiamond ----
EXTENDS Naturals
CONSTANTS Proc, Disk
VARIABLES pc, disk, output

\* Two-dimensional per-(disk, proc) slot diamond protocol: distinct processes
\* write and verify their own `disk[d][p]` slots independently before deciding
\* `output[p]`. For each process `p`, `WriteDisk(p, d1)` and `WriteDisk(p, d2)`
\* contend on `pc[p]` (so `tau-confluence` does not apply), while actions of
\* distinct processes touch disjoint `disk[d][p]` and `pc[p]` slots and stay
\* invisible to `Agreement`, enabling certified guard-based stubborn-set and
\* BFS sleep-set partial-order reduction (`StubbornPorCertificate.lean`).

Init ==
  /\ pc = [p \in Proc |-> "idle"]
  /\ disk = [d \in Disk |-> [p \in Proc |-> 0]]
  /\ output = [p \in Proc |-> 0]

WriteDisk(p, d) ==
  /\ pc[p] = "idle"
  /\ disk' = [disk EXCEPT ![d][p] = 1]
  /\ pc' = [pc EXCEPT ![p] = "wrote"]
  /\ UNCHANGED output

ReadDisk(p, d) ==
  /\ pc[p] = "wrote"
  /\ disk[d][p] = 1
  /\ pc' = [pc EXCEPT ![p] = "ready"]
  /\ UNCHANGED <<disk, output>>

Decide(p) ==
  /\ pc[p] = "ready"
  /\ pc' = [pc EXCEPT ![p] = "done"]
  /\ output' = [output EXCEPT ![p] = 1]
  /\ UNCHANGED disk

Next ==
  \E p \in Proc :
    (\E d \in Disk : WriteDisk(p, d) \/ ReadDisk(p, d)) \/ Decide(p)

Agreement ==
  \A p, q \in Proc : (output[p] /= 0 /\ output[q] /= 0) => output[p] = output[q]
====
