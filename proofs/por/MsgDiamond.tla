---- MODULE MsgDiamond ----
EXTENDS Naturals
CONSTANTS Proc
VARIABLES pc, msgs, decided

\* Append-only message-set diamond protocol exercising local stubborn-set
\* pruning (`Prepare(p)` / `Skip(p)` contend on `pc[p]` at `"init"`, and
\* `Send1a(p)` / `Send2a(p)` contend on `pc[p]` at `"prep"`, so `tau-confluence`
\* declines while distinct processes stay disjoint), algebraic `SetUnion`
\* commutativity (`msgs' = msgs \cup {...}` across `Send1a` and `Send2a`), and
\* tagged `SetHasTag` NES precision (`\E m \in msgs : m.type = "2a"`).

Init ==
  /\ pc = [p \in Proc |-> "init"]
  /\ msgs = {}
  /\ decided = FALSE

Prepare(p) ==
  /\ pc[p] = "init"
  /\ pc' = [pc EXCEPT ![p] = "prep"]
  /\ UNCHANGED <<msgs, decided>>

Skip(p) ==
  /\ pc[p] = "init"
  /\ pc' = [pc EXCEPT ![p] = "sent"]
  /\ UNCHANGED <<msgs, decided>>

Send1a(p) ==
  /\ pc[p] = "prep"
  /\ pc' = [pc EXCEPT ![p] = "sent"]
  /\ msgs' = msgs \cup {[type |-> "1a", src |-> p]}
  /\ UNCHANGED decided

Send2a(p) ==
  /\ pc[p] = "prep"
  /\ pc' = [pc EXCEPT ![p] = "sent"]
  /\ msgs' = msgs \cup {[type |-> "2a", src |-> p]}
  /\ UNCHANGED decided

Recv2a(p) ==
  /\ pc[p] = "sent"
  /\ \E m \in msgs : m.type = "2a"
  /\ pc' = [pc EXCEPT ![p] = "done"]
  /\ decided' = TRUE
  /\ UNCHANGED msgs

Next ==
  \E p \in Proc : Prepare(p) \/ Skip(p) \/ Send1a(p) \/ Send2a(p) \/ Recv2a(p)

Safe == decided \in BOOLEAN
====
