---- MODULE ErasedNestedRecordFields ----
EXTENDS Naturals, TLC

VARIABLES x, rec

Init ==
    /\ x = 0
    /\ rec = [cfg |-> [live |-> 0, trace |-> "init", dbg |-> [ok |-> TRUE, tag |-> "boot"]], note |-> 0]

StepMultiExcept ==
    /\ x < 2
    /\ x' = x + 1
    /\ rec' = [rec EXCEPT !.cfg.live = @ + 1, !.cfg.trace = "multi", !.cfg.dbg.tag = "step"]

StepNestedAt ==
    /\ rec.cfg.live < 2
    /\ x' = x
    /\ rec' = [rec EXCEPT
                 !.cfg = [@ EXCEPT
                     !.trace = "nested",
                     !.dbg = [@ EXCEPT !.ok = ~@, !.tag = "flip"]],
                 !.note = x + 1]

StepShadowedMerge ==
    /\ x' = x
    /\ rec' =
        IF x = 0
        THEN ("note" :> 1 @@ "note" :> 99) @@
             [rec EXCEPT !.cfg = ("trace" :> "merge" @@ "trace" :> "shadowed") @@ @]
        ELSE CASE x = 1 ->
                    [cfg |-> [live |-> rec.cfg.live, trace |-> "one", dbg |-> [ok |-> rec.cfg.dbg.ok, tag |-> "c1"]], note |-> 2]
               [] OTHER ->
                    [rec EXCEPT !.cfg.trace = "other", !.cfg.dbg.tag = "c2", !.note = 3]

Next == StepMultiExcept \/ StepNestedAt \/ StepShadowedMerge

Inv ==
    /\ x \in 0..2
    /\ "cfg" \in DOMAIN rec
    /\ "live" \in DOMAIN rec.cfg
    /\ "ok" \in DOMAIN rec.cfg.dbg
    /\ rec.cfg.live \in 0..2
    /\ rec.cfg.dbg.ok \in BOOLEAN
====
