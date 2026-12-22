\* options: -minimize
\* semantics: -minimize prints a shortest counterexample, not TLC's
\* Over all properties.
---- MODULE two_properties ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x' = (x + 1) % 5
Spec == Init /\ [][Next]_x /\ WF_x(Next)
P == <>[](x < 4)
Q == <>[](x = 0)
====
SPECIFICATION Spec
PROPERTY P Q
CHECK_DEADLOCK FALSE
