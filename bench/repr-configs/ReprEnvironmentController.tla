---- MODULE ReprEnvironmentController ----
EXTENDS EnvironmentController

\* The upstream configuration never bounds the age of a message addressed to a
\* crashed process (the corresponding DELTAConstraint clause is commented out
\* upstream), while every time-like component otherwise ranges up to maxAge.
\* The bounded representative configuration caps the ages, the per-peer
\* time-out intervals and the counters of unheard messages at a small bound so
\* the specification stays finite and checkable on one machine.
ClockBound == 2

AgeBound == /\ \A box \in inTransit : box.age <= ClockBound
            /\ \A i, j \in Proc : fromLastHeard[i][j] <= ClockBound
            /\ \A i, j \in Proc : delta[i][j] <= ClockBound
====
