---- MODULE LayoutMissDisjoint ----
\* A slot the shape pre-run saw only as model values later receives a
\* tuple. The conversion of the tuple into the slot's encoding has no
\* common value, so the compiled code fails natively (a layout miss) and
\* the run widens the slot and continues; with TLX_PRERUN=1 the pre-run
\* sees only the initial state.
EXTENDS Naturals
CONSTANTS G, None
VARIABLES rsv, step
Init == rsv = [g \in G |-> None] /\ step = 0
Next == /\ step < 4
        /\ step' = step + 1
        /\ \E g \in G : IF step = 2 THEN rsv' = [rsv EXCEPT ![g] = <<g, 1>>] ELSE UNCHANGED rsv
Inv == \A g \in G : rsv[g] = None \/ rsv[g][2] = 1
====
