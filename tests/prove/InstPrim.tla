---- MODULE InstPrim ----
\* open:
\* An instance's operator constant taken by an operator of the prelude, as
\* Voting's instance of Consensus takes Cardinality(_).
EXTENDS FiniteSets, Naturals, TLAPS
S == {1, 2}
C == INSTANCE InstPrimC
THEOREM Same == C!Size = Cardinality(S)
  BY DEF C!Size, S
====
