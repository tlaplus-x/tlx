--------------------------- MODULE FreshAllocChoose ---------------------------
\* Standalone fixture for injective-memo fresh-slot allocator CHOOSE orbit
\* symmetry (`Permutations(Hash) x Aut(Node, PrivKey, PubKey)`) with an
\* inductively reconstructible omitting tuple `VIEW <<ledger, received>>`.

EXTENDS TLC

CONSTANTS Hash, Node, PrivKey, PubKey, NoBlock, NoHash,
          n1, n2, sk1, sk2, pk1, pk2

VARIABLES hashFunction, lastHash, ledger, received

PrivKeyOf == n1 :> sk1 @@ n2 :> sk2
PubKeyOf == n1 :> pk1 @@ n2 :> pk2

HashOf(b) ==
  IF \E h \in Hash : hashFunction[h] = b
  THEN CHOOSE h \in Hash : hashFunction[h] = b
  ELSE CHOOSE h \in Hash : hashFunction[h] = NoBlock

Init ==
  /\ hashFunction = [h \in Hash |-> NoBlock]
  /\ lastHash = NoHash
  /\ ledger = [n \in Node |-> [h \in Hash |-> NoBlock]]
  /\ received = [n \in Node |-> {}]

CreateGenesis ==
  \E n \in Node :
    /\ lastHash = NoHash
    /\ \E h \in Hash : hashFunction[h] = NoBlock
    /\ LET b == [kind |-> "genesis", author |-> n, pub |-> PubKeyOf[n]]
           h == HashOf(b)
       IN /\ hashFunction' = [hashFunction EXCEPT ![h] = b]
          /\ lastHash' = h
          /\ ledger' = ledger
          /\ received' = [m \in Node |-> received[m] \cup {[block |-> b, sig |-> [data |-> h, key |-> PrivKeyOf[n]]]}]

ProcessBlock ==
  \E n \in Node :
    \E sb \in received[n] :
      /\ lastHash /= NoHash
      /\ sb.block.kind \in {"genesis", "tx"}
      /\ LET h == HashOf(sb.block)
         IN /\ sb.sig.data = h
            /\ hashFunction' = [hashFunction EXCEPT ![h] = sb.block]
            /\ lastHash' = h
            /\ ledger' = [ledger EXCEPT ![n][h] = [block |-> sb.block, owner |-> n]]
            /\ received' = [received EXCEPT ![n] = @ \ {sb}]

CreateTx ==
  \E n \in Node :
    \E prev \in Hash :
      /\ lastHash /= NoHash
      /\ ledger[n][prev] /= NoBlock
      /\ \E h \in Hash : hashFunction[h] = NoBlock
      /\ LET b == [kind |-> "tx", author |-> n, parent |-> prev]
             h == HashOf(b)
         IN /\ hashFunction' = [hashFunction EXCEPT ![h] = b]
            /\ lastHash' = h
            /\ ledger' = ledger
            /\ received' = [m \in Node |-> received[m] \cup {[block |-> b, sig |-> [data |-> h, key |-> PrivKeyOf[n]]]}]

Next == CreateGenesis \/ ProcessBlock \/ CreateTx

Safety ==
  /\ lastHash \in Hash \cup {NoHash}
  /\ \A n \in Node : \A h \in Hash : ledger[n][h] /= NoBlock => ledger[n][h].owner = n

View == <<ledger, received>>

=============================================================================
