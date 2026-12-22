---- MODULE UnnumberedBad ----
\* open: Two_1_u2
\* The second of the steps labelled `<1>` alone is false: it alone is left open.
EXTENDS TLAPS

THEOREM Two == ASSUME NEW S, NEW x \in S PROVE x \in S
<1> x \in S
  OBVIOUS
<1> x \notin S
  OBVIOUS
<1> QED
  OBVIOUS
====
