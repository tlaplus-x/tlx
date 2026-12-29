---- MODULE ZabComposed ----
EXTENDS Naturals, TLC

CONSTANT Server
VARIABLES state, learners, recorder

Sym == Permutations(Server)

Init ==
    /\ state = [s \in Server |-> "ELECTION"]
    /\ learners = [s \in Server |-> {}]
    /\ recorder = [pc |-> "init", maxEpoch |-> 0, nTimeout |-> 0]

Elect(s) ==
    /\ state[s] = "ELECTION"
    /\ state' = [state EXCEPT ![s] = "LEADING"]
    /\ learners' = [learners EXCEPT ![s] = {s}]
    /\ recorder' = [recorder EXCEPT !.pc = "elect", !.maxEpoch = 1]

AddLearner(s, p) ==
    /\ state[s] = "LEADING"
    /\ state' = state
    /\ learners' = [learners EXCEPT ![s] = learners[s] \cup {p}]
    /\ recorder' = [recorder EXCEPT !.pc = "add"]

StepDown(s) ==
    /\ state[s] = "LEADING"
    /\ state' = [state EXCEPT ![s] = "ELECTION"]
    /\ UNCHANGED learners
    /\ recorder' = [recorder EXCEPT !.pc = "down"]

Next ==
    \/ \E s \in Server : Elect(s)
    \/ \E s \in Server, p \in Server : AddLearner(s, p)
    \/ \E s \in Server : StepDown(s)

Inv ==
    /\ recorder.nTimeout = 0
    /\ \A s \in Server : state[s] = "LEADING" => s \in learners[s]
====
