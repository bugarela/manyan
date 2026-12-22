\* options: -minimize
\* semantics: -minimize prints a shortest counterexample, not TLC's
\* Under SYMMETRY the counterexample is TLC's, and Manyan says so.
---- MODULE symmetry ----
EXTENDS TLC
CONSTANT S
VARIABLE who
Init == who \in S
Next == who' \in S
Spec == Init /\ [][Next]_who
P == <>(who # who)
Sym == Permutations(S)
====
SPECIFICATION Spec
CONSTANT S = {p1, p2}
SYMMETRY Sym
PROPERTY P
CHECK_DEADLOCK FALSE
