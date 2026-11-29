---- MODULE ReprC1CS ----
EXTENDS c1cs

\* A process needs at most N - T PROPOSED messages to decide through Core_T1.
\* With a single proposed value the DECISION-message path (T2) is redundant, so
\* the bounded representative configuration caps each process's received set at
\* N - T and keeps only PROPOSED messages in it; the algorithm and its
\* Termination property are otherwise unchanged.
MessageBound == /\ \A i \in Proc : Cardinality(rcvdMsg[i]) <= N - T
                /\ \A i \in Proc : \A msg \in rcvdMsg[i] : msg.type = "Proposed"
====
