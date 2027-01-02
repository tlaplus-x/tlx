---- MODULE DerivedNestedErasure ----
EXTENDS Naturals, TLC

VARIABLES x, rec

Init ==
    /\ x = 0
    /\ rec = [nTimeout |-> 0, cfg |-> [live |-> 0, trace |-> "init"], note |-> 0]

Step ==
    /\ x < 2
    /\ x' = x + 1
    /\ rec' = [rec EXCEPT !.cfg = ("trace" :> "step" @@ "trace" :> "shadowed") @@ [@ EXCEPT !.live = x'], !.note = rec.nTimeout]

Reset ==
    /\ x = 2
    /\ x' = 0
    /\ rec' = [nTimeout |-> 0, cfg |-> [live |-> 0, trace |-> "reset"], note |-> 0]

Next == Step \/ Reset

Inv ==
    /\ x \in 0..2
    /\ rec.nTimeout = 0
    /\ "live" \in DOMAIN rec.cfg
    /\ rec.cfg.live \in 0..2
====
