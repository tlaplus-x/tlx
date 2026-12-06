---- MODULE KeyedFdChoose ----
EXTENDS Integers, FiniteSets

CONSTANTS RM, Acceptor, Majority, Ballot

VARIABLES aState, msgs

Maximum(S) ==
    LET Max[T \in SUBSET S] ==
        IF T = {} THEN -1
        ELSE LET n == CHOOSE x \in T : TRUE
                 rmax == Max[T \ {n}]
             IN IF n >= rmax THEN n ELSE rmax
    IN Max[S]

Message ==
    [type : {"phase1a"}, ins : RM, bal : Ballot]
    \cup [type : {"phase1b"}, ins : RM, mbal : Ballot, bal : Ballot \cup {-1}, val : {"prepared", "aborted", "none"}, acc : Acceptor]
    \cup [type : {"phase2a"}, ins : RM, bal : Ballot, val : {"prepared", "aborted"}]

TypeOK ==
    /\ aState \in [RM -> [Acceptor -> [mbal : Ballot \cup {-1}, bal : Ballot \cup {-1}, val : {"prepared", "aborted", "none"}]]]
    /\ msgs \subseteq Message

Init ==
    /\ aState = [ins \in RM |-> [acc \in Acceptor |-> [mbal |-> -1, bal |-> -1, val |-> "none"]]]
    /\ msgs = {}

Send(m) == msgs' = msgs \cup {m}

Phase1a(bal, rm) ==
    /\ ~\E m \in msgs : (m.type = "phase1a") /\ (m.bal = bal) /\ (m.ins = rm)
    /\ Send([type |-> "phase1a", ins |-> rm, bal |-> bal])
    /\ UNCHANGED aState

Phase1b(acc) ==
    \E m \in msgs :
        /\ m.type = "phase1a"
        /\ aState[m.ins][acc].mbal < m.bal
        /\ aState' = [aState EXCEPT ![m.ins][acc].mbal = m.bal]
        /\ Send([type |-> "phase1b", ins |-> m.ins, mbal |-> m.bal,
                 bal |-> aState[m.ins][acc].bal, val |-> aState[m.ins][acc].val, acc |-> acc])

Phase2a(bal, rm) ==
    /\ ~\E m \in msgs : (m.type = "phase2a") /\ (m.bal = bal) /\ (m.ins = rm)
    /\ \E MS \in Majority :
        LET mset == {m \in msgs : /\ m.type = "phase1b"
                                  /\ m.ins = rm
                                  /\ m.mbal = bal
                                  /\ m.acc \in MS}
            maxbal == Maximum({m.bal : m \in mset})
            val == IF maxbal = -1
                   THEN "aborted"
                   ELSE (CHOOSE m \in mset : m.bal = maxbal).val
        IN /\ \A ac \in MS : \E m \in mset : m.acc = ac
           /\ Send([type |-> "phase2a", ins |-> rm, bal |-> bal, val |-> val])
    /\ UNCHANGED aState

Phase2b(acc) ==
    \E m \in msgs :
        /\ m.type = "phase2a"
        /\ aState[m.ins][acc].mbal <= m.bal
        /\ aState' = [aState EXCEPT ![m.ins][acc].mbal = m.bal,
                                    ![m.ins][acc].bal = m.bal,
                                    ![m.ins][acc].val = m.val]
        /\ UNCHANGED msgs

Next ==
    \/ \E bal \in Ballot, rm \in RM : Phase1a(bal, rm) \/ Phase2a(bal, rm)
    \/ \E acc \in Acceptor : Phase1b(acc) \/ Phase2b(acc)

Consistent ==
    \A m1, m2 \in msgs :
        (m1.type = "phase2a" /\ m2.type = "phase2a" /\ m1.ins = m2.ins /\ m1.bal = m2.bal) => m1.val = m2.val
====
