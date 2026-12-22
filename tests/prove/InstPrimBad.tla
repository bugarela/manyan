---- MODULE InstPrimBad ----
\* open: Same
\* A false claim of InstPrim's instance stays open.
EXTENDS FiniteSets, Naturals, TLAPS
S == {1, 2}
C == INSTANCE InstPrimC
THEOREM Same == C!Size = Cardinality(S) + 1
  BY DEF C!Size, S
====
