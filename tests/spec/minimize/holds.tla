\* options: -minimize
\* A property that holds is TLC's.
---- MODULE holds ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x' = (x + 1) % 3
Spec == Init /\ [][Next]_x /\ WF_x(Next)
P == []<>(x = 0)
====
SPECIFICATION Spec
PROPERTY P
CHECK_DEADLOCK FALSE
