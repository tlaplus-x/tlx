---- MODULE PartialPointerTree ----
EXTENDS Naturals, Sequences, FiniteSets

CONSTANTS Vals, MaxNode, KeyMax, Nil

VARIABLES keysOf, valOf, childOf, lastOf, root, op, args, toSplit

vars == <<keysOf, valOf, childOf, lastOf, root, op, args, toSplit>>

Nodes == 1..MaxNode
Keys == 1..KeyMax
NoVal == Nil

IsLeaf(n) == lastOf[n] = Nil

RECURSIVE FindLeaf(_, _)
FindLeaf(n, k) ==
  IF IsLeaf(n) THEN n
  ELSE
    LET next ==
      IF \E c \in keysOf[n] : k <= c /\ childOf[n][c] # Nil
      THEN childOf[n][CHOOSE c \in keysOf[n] : k <= c /\ childOf[n][c] # Nil]
      ELSE lastOf[n]
    IN FindLeaf(next, k)

ChooseFreeNode ==
  CHOOSE n \in Nodes : n # root /\ keysOf[n] = {} /\ lastOf[n] = Nil

ParentOf(n) ==
  CHOOSE p \in Nodes :
    lastOf[p] = n \/ \E k \in keysOf[p] : childOf[p][k] = n

PivotKey(n) ==
  CHOOSE k \in keysOf[n] : \A j \in keysOf[n] : k <= j

Init ==
  /\ keysOf = [n \in Nodes |-> {}]
  /\ valOf = [n \in Nodes |-> [k \in Keys |-> NoVal]]
  /\ childOf = [n \in Nodes |-> [k \in Keys |-> Nil]]
  /\ lastOf = [n \in Nodes |-> Nil]
  /\ root = 1
  /\ op = "ready"
  /\ args = <<>>
  /\ toSplit = <<>>

StartAdd ==
  /\ op = "ready"
  /\ \E k \in Keys, v \in Vals :
       /\ op' = "add"
       /\ args' = <<k, v>>
       /\ UNCHANGED <<keysOf, valOf, childOf, lastOf, root, toSplit>>

DoAdd ==
  /\ op = "add"
  /\ LET k == args[1]
         v == args[2]
         leaf == FindLeaf(root, k)
     IN /\ keysOf' = [keysOf EXCEPT ![leaf] = @ \cup {k}]
        /\ valOf' = [valOf EXCEPT ![leaf][k] = v]
        /\ op' = CASE Cardinality(keysOf'[leaf]) >= KeyMax -> "split"
                   [] OTHER -> "ready"
        /\ args' = CASE Cardinality(keysOf'[leaf]) >= KeyMax -> <<leaf>>
                     [] OTHER -> <<>>
        /\ toSplit' = CASE Cardinality(keysOf'[leaf]) >= KeyMax -> <<leaf>>
                        [] OTHER -> <<>>
        /\ UNCHANGED <<childOf, lastOf, root>>

DoSplit ==
  /\ op = "split"
  /\ Len(toSplit) > 0
  /\ LET n == Head(toSplit)
         p == PivotKey(n)
         hasFree == \E f \in Nodes : f # root /\ keysOf[f] = {} /\ lastOf[f] = Nil
     IN IF ~hasFree THEN
          /\ op' = "ready"
          /\ args' = <<>>
          /\ toSplit' = <<>>
          /\ UNCHANGED <<keysOf, valOf, childOf, lastOf, root>>
        ELSE
          LET right == ChooseFreeNode
              parent == IF n = root THEN Nil ELSE ParentOf(n)
          IN /\ keysOf' = [keysOf EXCEPT ![n] = @ \ {p}, ![right] = {p}]
             /\ valOf' = [valOf EXCEPT ![right][p] = valOf[n][p], ![n][p] = NoVal]
             /\ childOf' = CASE parent = Nil -> childOf
                             [] OTHER -> [childOf EXCEPT ![parent][p] = n]
             /\ lastOf' = CASE parent = Nil -> [lastOf EXCEPT ![n] = right]
                            [] OTHER -> lastOf
             /\ op' = "ready"
             /\ args' = <<>>
             /\ toSplit' = Tail(toSplit)
             /\ UNCHANGED root

StartFind ==
  /\ op = "ready"
  /\ \E k \in Keys :
       /\ op' = "find"
       /\ args' = <<k>>
       /\ UNCHANGED <<keysOf, valOf, childOf, lastOf, root, toSplit>>

FinishFind ==
  /\ op = "find"
  /\ LET k == args[1]
         leaf == FindLeaf(root, k)
     IN /\ leaf \in Nodes
        /\ op' = "ready"
        /\ args' = <<>>
        /\ UNCHANGED <<keysOf, valOf, childOf, lastOf, root, toSplit>>

Next ==
  \/ StartAdd
  \/ DoAdd
  \/ DoSplit
  \/ StartFind
  \/ FinishFind

TypeOk ==
  /\ keysOf \in [Nodes -> SUBSET Keys]
  /\ valOf \in [Nodes -> [Keys -> Vals \cup {NoVal}]]
  /\ childOf \in [Nodes -> [Keys -> Nodes \cup {Nil}]]
  /\ lastOf \in [Nodes -> Nodes \cup {Nil}]
  /\ root \in Nodes
  /\ op \in {"ready", "add", "split", "find"}

ChildKeysValid ==
  \A n \in Nodes : \A k \in keysOf[n] :
    childOf[n][k] # Nil => keysOf[childOf[n][k]] \subseteq Keys

====
