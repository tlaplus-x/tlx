---- MODULE ErasedRecordFieldsSym ----
EXTENDS Naturals, FiniteSets, TLC

CONSTANT Server

VARIABLES msgs, meta

Init ==
    /\ msgs = {}
    /\ meta = [owners |-> {}, pc |-> "init", step |-> 0]

Send(s) ==
    /\ Cardinality(msgs) < 2
    /\ msgs' = msgs \union {[from |-> s, tag |-> "m"]}
    /\ meta' = ("pc" :> "send" @@ "step" :> 1) @@ [meta EXCEPT !.owners = @ \union {s}]

Drop(s) ==
    /\ \E m \in msgs : m.from = s /\ msgs' = msgs \ {m}
    /\ meta' = [meta EXCEPT !.pc = "drop", !.step = 2]

Reset ==
    /\ msgs' = {}
    /\ meta' = [owners |-> {}, pc |-> "reset", step |-> 0]

Next == (\E s \in Server : Send(s) \/ Drop(s)) \/ Reset

Inv ==
    /\ Cardinality(msgs) <= 2
    /\ "owners" \in DOMAIN meta
    /\ meta.owners \subseteq Server
====
