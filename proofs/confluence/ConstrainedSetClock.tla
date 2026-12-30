---- MODULE ConstrainedSetClock ----
EXTENDS Naturals, FiniteSets, TLC

CONSTANTS Proc, MaxClock
VARIABLES pc, clock, ack, chan

Perms == Permutations(Proc)
vars == <<pc, clock, ack, chan>>

Init ==
  /\ pc = [p \in Proc |-> "idle"]
  /\ clock = [p \in Proc |-> 0]
  /\ ack = [p \in Proc |-> {}]
  /\ chan = [p \in Proc |-> [q \in Proc |-> "empty"]]

\* Broadcasts a request to every peer channel and advances the local Lamport clock
\* (bounded by CONSTRAINT `ClockConstraint`).
Request(p) ==
  /\ pc[p] = "idle"
  /\ clock[p] <= MaxClock
  /\ \A q \in Proc : chan[p][q] = "empty"
  /\ clock' = [clock EXCEPT ![p] = @ + 1]
  /\ pc' = [pc EXCEPT ![p] = "waiting"]
  /\ chan' = [chan EXCEPT ![p] = [q \in Proc |-> "sent"]]
  /\ UNCHANGED ack

\* Deterministic 2D right-mover: delivers channel `chan[p][q]` and unions `q` into
\* `ack[p]` without touching `clock` (preserving `ClockConstraint`) or any non-monotone
\* invariant observation (only anti-monotone `ack \in [Proc -> SUBSET Proc]`).
DeliverAck(p, q) ==
  /\ chan[p][q] = "sent"
  /\ chan' = [chan EXCEPT ![p][q] = "delivered"]
  /\ ack' = [ack EXCEPT ![p] = @ \cup {q}]
  /\ UNCHANGED <<pc, clock>>

\* Upward-monotone `MonoGuard` reader (`Proc \subseteq ack[p]`): right-commutes
\* one-sidedly with `DeliverAck(p, q)`'s `SetUnion` write on `ack[p]`.
Enter(p) ==
  /\ pc[p] = "waiting"
  /\ Proc \subseteq ack[p]
  /\ pc' = [pc EXCEPT ![p] = "crit"]
  /\ UNCHANGED <<clock, ack, chan>>

Exit(p) ==
  /\ pc[p] = "crit"
  /\ \A q \in Proc : chan[p][q] = "delivered"
  /\ pc' = [pc EXCEPT ![p] = "idle"]
  /\ ack' = [ack EXCEPT ![p] = {}]
  /\ chan' = [chan EXCEPT ![p] = [q \in Proc |-> "empty"]]
  /\ UNCHANGED clock

Next ==
  \E p \in Proc :
    \/ Request(p)
    \/ (\E q \in Proc : DeliverAck(p, q))
    \/ Enter(p)
    \/ Exit(p)

ClockConstraint == \A p \in Proc : clock[p] <= MaxClock
StepConstraint == clock' = clock \/ \A p \in Proc : clock'[p] >= clock[p]
StepProp == [][\A p \in Proc : clock'[p] >= clock[p]]_clock

TypeOK ==
  /\ pc \in [Proc -> {"idle", "waiting", "crit"}]
  /\ clock \in [Proc -> Nat]
  /\ ack \in [Proc -> SUBSET Proc]
  /\ chan \in [Proc -> [Proc -> {"empty", "sent", "delivered"}]]

ClockBounded == \A p \in Proc : clock[p] <= MaxClock + 1
====
