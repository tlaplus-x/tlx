---- MODULE ErasedNestedRecordFieldsSym ----
EXTENDS Naturals, TLC

CONSTANT Server

VARIABLES active, meta

Init ==
    /\ active = {}
    /\ meta = [cfg |-> [seen |-> {}, tag |-> "init"], note |-> 0]

Add(s) ==
    /\ active' = active \union {s}
    /\ meta' = [meta EXCEPT !.cfg = ("tag" :> "add" @@ "tag" :> "shadowed") @@ [@ EXCEPT !.seen = @ \union {s}], !.note = 1]

Reset ==
    /\ active' = {}
    /\ meta' = [cfg |-> [seen |-> {}, tag |-> "reset"], note |-> 0]

Next == (\E s \in Server : Add(s)) \/ Reset

Inv ==
    /\ active \subseteq Server
    /\ "seen" \in DOMAIN meta.cfg
    /\ meta.cfg.seen \subseteq Server
====
