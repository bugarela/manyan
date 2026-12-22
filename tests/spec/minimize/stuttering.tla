\* options: -minimize
\* semantics: -minimize prints a shortest counterexample, not TLC's
\* No fairness: the shortest is the initial state, stuttering.
---- MODULE stuttering ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x < 2 /\ x' = x + 1
Spec == Init /\ [][Next]_x
P == <>(x = 2)
====
SPECIFICATION Spec
PROPERTY P
CHECK_DEADLOCK FALSE
