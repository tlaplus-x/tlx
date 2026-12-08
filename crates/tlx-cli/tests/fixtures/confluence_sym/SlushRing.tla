---- MODULE SlushRing ----
EXTENDS Naturals, TLC

CONSTANTS Node, Slot, Color, n1, n2, n3, s1, s2, s3

VARIABLES pc, color, buf, round

NextNode == n1 :> n2 @@ n2 :> n3 @@ n3 :> n1
SlotOf == n1 :> s1 @@ n2 :> s2 @@ n3 :> s3

Init ==
  /\ pc = [n \in Node |-> "prep"]
  /\ \E c0 \in Color : color = [n \in Node |-> c0] /\ buf = [s \in Slot |-> c0]
  /\ round = 0

Prep(n) ==
  /\ pc[n] = "prep"
  /\ pc' = [pc EXCEPT ![n] = "ready"]
  /\ buf' = [buf EXCEPT ![SlotOf[n]] = color[n]]
  /\ UNCHANGED <<color, round>>

Step(n, c) ==
  /\ pc[n] = "ready"
  /\ pc' = [pc EXCEPT ![n] = "prep"]
  /\ color' = [color EXCEPT ![n] = IF color[NextNode[n]] = c THEN c ELSE buf[SlotOf[n]]]
  /\ round' = (round + 1) % 2
  /\ UNCHANGED buf

Next ==
  \E n \in Node : Prep(n) \/ (\E c \in Color : Step(n, c))

Inv ==
  /\ \A n \in Node : color[n] \in Color
  /\ round \in 0..1
====
