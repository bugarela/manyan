\* options: -minimize
\* semantics: -minimize prints a shortest counterexample, not TLC's
\* Fairness written as neither WF nor SF is kept, and said to be.
---- MODULE other_fairness ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x' = (x + 1) % 3
Spec == Init /\ [][Next]_x /\ []<><<Next>>_x
P == <>[](x = 0)
====
SPECIFICATION Spec
PROPERTY P
CHECK_DEADLOCK FALSE
