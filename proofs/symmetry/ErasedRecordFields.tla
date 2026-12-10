---- MODULE ErasedRecordFields ----
EXTENDS Naturals, TLC

VARIABLES x, rec

RECURSIVE RecSum(_)
RecSum(n) == IF n = 0 THEN 0 ELSE n + RecSum(n - 1)

Init ==
    /\ x = 0
    /\ rec = [cnt |-> 0, pc |-> "init", trace |-> 0]

StepMerge ==
    /\ x < 2
    /\ x' = x + 1
    /\ rec' = ("pc" :> "merge" @@ "trace" :> x) @@ rec

StepExcept ==
    /\ rec.cnt < 2
    /\ RecSum(x) <= 3
    /\ x' = x
    /\ rec' = [rec EXCEPT !.cnt = @ + 1, !.pc = "except", !.trace = x + 1]

StepBranch ==
    /\ x' = x
    /\ rec' =
        IF x = 0
        THEN [cnt |-> rec.cnt, pc |-> "zero", trace |-> 1]
        ELSE CASE x = 1 -> ("trace" :> 2 @@ "pc" :> "one") @@ rec
               [] OTHER -> [rec EXCEPT !.pc = "other", !.trace = 3]

Next == StepMerge \/ StepExcept \/ StepBranch

Inv ==
    /\ x \in 0..2
    /\ "cnt" \in DOMAIN rec
    /\ rec.cnt \in 0..2
    /\ RecSum(rec.cnt) <= 3
====
