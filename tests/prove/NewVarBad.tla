---- MODULE NewVarBad ----
\* open: Same_qed
\* A variable's next value is any: x' need not be in S.
EXTENDS TLAPS
THEOREM Same == ASSUME NEW VARIABLE x, NEW S, x \in S PROVE x' \in S
<1> QED
  OBVIOUS
====
