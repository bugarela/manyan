---- MODULE WitnessBad ----
\* open: Member_12 Body_11_qed
\* A witness not in the set leaves its WITNESS step open; a wrong one, its
\* QED. Both theorems are false.
EXTENDS Naturals, TLAPS
THEOREM Member == \E m \in {1, 2} : m = 3
<1>2. WITNESS 3
  OBVIOUS
<1> QED
  OBVIOUS
THEOREM Body == \E m \in {1, 2} : m = 3
<1>1. WITNESS 1
  OBVIOUS
<1> QED
  OBVIOUS
====
