---- MODULE CoupledClientKey ----
EXTENDS TLC, Naturals
CONSTANTS Client, Key, c1, c2, c3, k1, k2, k3
VARIABLES held, pending

ClientPrimary == c1 :> k1 @@ c2 :> k2 @@ c3 :> k3

Init ==
  /\ held = [c \in Client |-> {}]
  /\ pending = {}

RequestPrimary(c) ==
  /\ ClientPrimary[c] \notin held[c]
  /\ <<c, ClientPrimary[c]>> \notin pending
  /\ pending' = pending \cup {<<c, ClientPrimary[c]>>}
  /\ UNCHANGED held

Grant(c, k) ==
  /\ <<c, k>> \in pending
  /\ \A other \in Client : k \notin held[other]
  /\ held' = [held EXCEPT ![c] = @ \cup {k}]
  /\ pending' = pending \ {<<c, k>>}

Release(c, k) ==
  /\ k \in held[c]
  /\ held' = [held EXCEPT ![c] = @ \ {k}]
  /\ UNCHANGED pending

Next ==
  \/ \E c \in Client : RequestPrimary(c)
  \/ \E c \in Client, k \in Key : Grant(c, k)
  \/ \E c \in Client, k \in Key : Release(c, k)

TypeOK ==
  /\ held \in [Client -> SUBSET Key]
  /\ pending \subseteq (Client \X Key)

PrimaryOwnership ==
  \A c \in Client : held[c] \subseteq {ClientPrimary[c]}

MutualExclusion ==
  \A a, b \in Client : a # b => held[a] \cap held[b] = {}
====
