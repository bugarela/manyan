---- MODULE UseTopBad ----
\* open: Safety_12
\* UseTop, x stepping to any M: Inv is not inductive, so <1>2 stays open.
EXTENDS TLAPS
CONSTANT N, M, S
VARIABLE x
ASSUME NAssumption == N \in S
Low == x = N
Inv == x \in S
Init == x = N
Next == x' = x \/ x' = M
Spec == Init /\ [][Next]_x
USE NAssumption DEF Inv, Low
HIDE DEF Low
THEOREM Safety == Spec => []Inv
<1>1. Init => Inv
  BY DEF Init
<1>2. Inv /\ [Next]_x => Inv'
  BY DEF Next
<1>3. Inv => Inv
  OBVIOUS
<1> QED
  BY <1>1, <1>2, <1>3, PTL DEF Spec
====
