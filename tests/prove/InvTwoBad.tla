---- MODULE InvTwoBad ----
\* open: Stays_12
\* InvTwo with a step to 2: `I /\ [Next]_x => I'` is false.
EXTENDS Naturals, TLAPS
VARIABLE x
Init == x = 0
Next == x' = 0 \/ x' = 2
Spec == Init /\ [][Next]_x
Small == x \in {0, 1}
THEOREM Stays == Spec => []Small
<1>1. Init => Small
  BY DEF Init, Small
<1>2. Small /\ [Next]_x => Small'
  BY DEF Small, Next
<1> QED
  BY <1>1, <1>2, PTL DEF Spec
====
