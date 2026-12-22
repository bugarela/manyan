---- MODULE NewVar ----
\* open:
\* ASSUME NEW VARIABLE x: a claim of every state.
EXTENDS TLAPS
THEOREM Same == ASSUME NEW VARIABLE x, NEW S, x \in S PROVE x' = x => x' \in S
<1> QED
  OBVIOUS
====
