---- MODULE spec_let_operator ----
\* A specification's operator defined in a LET, the whole of it.
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x < 6 /\ x' = x + 1
Spec == LET J(k) == Init /\ [][Next]_x /\ x < k IN J(1)
Inv == x < 6
====
SPECIFICATION Spec
INVARIANT Inv
CHECK_DEADLOCK FALSE
