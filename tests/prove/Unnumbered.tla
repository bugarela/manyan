---- MODULE Unnumbered ----
\* open:
\* Steps labelled `<1>` alone, one after another: each a goal of its own name.
EXTENDS TLAPS

THEOREM Two == ASSUME NEW S, NEW x \in S PROVE x \in S
<1> x \in S
  OBVIOUS
<1> x = x
  OBVIOUS
<1> QED
  OBVIOUS

THEOREM Wit == ASSUME NEW S, NEW x \in S PROVE \E y \in S : y = x
<1> SUFFICES \E y \in S : y = x
  OBVIOUS
<1> WITNESS x \in S
<1> QED
  OBVIOUS
====
