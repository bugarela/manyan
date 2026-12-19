---- MODULE brace_in_precedence_tlc ----
\* As TLC without -strict.
EXTENDS Naturals, TLC
Op(y) == {y \in {1} /\ y = 3}
ASSUME PrintT(Op(1))
====
