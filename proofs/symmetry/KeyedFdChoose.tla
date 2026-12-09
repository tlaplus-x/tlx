---- MODULE KeyedFdChoose ----
EXTENDS Integers, FiniteSets

CONSTANTS RM, Acceptor

Ballot == {0, 1}
Majority == {Q \in SUBSET Acceptor : Cardinality(Q) * 2 > Cardinality(Acceptor)}

RECURSIVE Maximum(_)
Maximum(S) ==
  IF S = {} THEN -1
  ELSE LET x == CHOOSE y \in S : TRUE
           m == Maximum(S \ {x})
       IN IF x >= m THEN x ELSE m

VARIABLES rmState, aState, msgs

Send(m) == msgs' = msgs \cup {m}

Init ==
  /\ rmState = [rm \in RM |-> "working"]
  /\ aState = [rm \in RM |-> [acc \in Acceptor |-> [mbal |-> -1, mval |-> "none", bal |-> -1]]]
  /\ msgs = {}

RMPrepare(rm) ==
  /\ rmState[rm] = "working"
  /\ rmState' = [rmState EXCEPT ![rm] = "prepared"]
  /\ Send([type |-> "phase2a", ins |-> rm, bal |-> 0, val |-> "prepared"])
  /\ UNCHANGED aState

RMChooseToAbort(rm) ==
  /\ rmState[rm] = "working"
  /\ rmState' = [rmState EXCEPT ![rm] = "aborted"]
  /\ UNCHANGED <<aState, msgs>>

RMRcvCommitMsg(rm) ==
  /\ [type |-> "Commit"] \in msgs
  /\ rmState' = [rmState EXCEPT ![rm] = "committed"]
  /\ UNCHANGED <<aState, msgs>>

RMRcvAbortMsg(rm) ==
  /\ [type |-> "Abort"] \in msgs
  /\ rmState' = [rmState EXCEPT ![rm] = "aborted"]
  /\ UNCHANGED <<aState, msgs>>

Phase1a(rm, bal) ==
  /\ Send([type |-> "phase1a", ins |-> rm, bal |-> bal])
  /\ UNCHANGED <<rmState, aState>>

Phase1b(acc) ==
  \E m \in msgs :
    /\ m.type = "phase1a"
    /\ aState[m.ins][acc].bal < m.bal
    /\ aState' = [aState EXCEPT ![m.ins][acc].bal = m.bal]
    /\ Send([type |-> "phase1b",
             ins  |-> m.ins,
             bal  |-> m.bal,
             mbal |-> aState[m.ins][acc].mbal,
             mval |-> aState[m.ins][acc].mval,
             acc  |-> acc])
    /\ UNCHANGED rmState

Phase2a(rm, bal) ==
  /\ ~ \E m \in msgs : m.type = "phase2a" /\ m.ins = rm /\ m.bal = bal
  /\ \E Q \in Majority :
       LET mset == {m \in msgs : m.type = "phase1b" /\ m.ins = rm /\ m.bal = bal /\ m.acc \in Q}
           maxbal == Maximum({m.mbal : m \in mset})
           val == IF maxbal = -1 THEN "aborted" ELSE (CHOOSE m \in mset : m.mbal = maxbal).mval
       IN /\ \A acc \in Q : \E m \in mset : m.acc = acc
          /\ Send([type |-> "phase2a", ins |-> rm, bal |-> bal, val |-> val])
  /\ UNCHANGED <<rmState, aState>>

Phase2b(acc) ==
  \E m \in msgs :
    /\ m.type = "phase2a"
    /\ aState[m.ins][acc].bal <= m.bal
    /\ aState' = [aState EXCEPT ![m.ins][acc].mbal = m.bal,
                                ![m.ins][acc].mval = m.val,
                                ![m.ins][acc].bal  = m.bal]
    /\ Send([type |-> "phase2b",
             ins  |-> m.ins,
             bal  |-> m.bal,
             val  |-> m.val,
             acc  |-> acc])
    /\ UNCHANGED rmState

Decide ==
  \/ /\ \A rm \in RM :
          \E bal \in Ballot, Q \in Majority :
            \A acc \in Q :
              [type |-> "phase2b", ins |-> rm, bal |-> bal, val |-> "prepared", acc |-> acc] \in msgs
     /\ Send([type |-> "Commit"])
     /\ UNCHANGED <<rmState, aState>>
  \/ /\ \E rm \in RM, bal \in Ballot, Q \in Majority :
          \A acc \in Q :
            [type |-> "phase2b", ins |-> rm, bal |-> bal, val |-> "aborted", acc |-> acc] \in msgs
     /\ Send([type |-> "Abort"])
     /\ UNCHANGED <<rmState, aState>>

Next ==
  \/ \E rm \in RM : RMPrepare(rm) \/ RMChooseToAbort(rm) \/ RMRcvCommitMsg(rm) \/ RMRcvAbortMsg(rm)
  \/ \E rm \in RM, bal \in Ballot \ {0} : Phase1a(rm, bal) \/ Phase2a(rm, bal)
  \/ \E acc \in Acceptor : Phase1b(acc) \/ Phase2b(acc)
  \/ Decide

TCConsistent ==
  \A r1, r2 \in RM : ~(rmState[r1] = "committed" /\ rmState[r2] = "aborted")
====
