\* options: -minimize
\* semantics: -minimize prints a shortest counterexample, not TLC's
\* A conjunct taken in the loop, and one never enabled in it.
---- MODULE fairness ----
EXTENDS Naturals
VARIABLES x, y
vars == <<x, y>>
Init == x = 0 /\ y = 0
A == x' = (x + 1) % 4 /\ UNCHANGED y
B == x = 2 /\ x' = 0 /\ UNCHANGED y
C(p) == y < p /\ y' = y + 1 /\ UNCHANGED x
Next == A \/ B \/ \E p \in {1} : C(p)
Spec == Init /\ [][Next]_vars /\ WF_vars(A) /\ \A p \in {1} : SF_vars(C(p))
P == <>[](x = 0)
====
SPECIFICATION Spec
PROPERTY P
CHECK_DEADLOCK FALSE
