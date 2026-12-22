---- MODULE InvTwo ----
\* open:
\* The invariant proved is the property: two steps, `Init => I` and
\* `I /\ [Next]_x => I'`, with no third `I => P`.
EXTENDS Naturals, TLAPS
VARIABLE x
Init == x = 0
Next == x' = 0 \/ x' = 1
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
