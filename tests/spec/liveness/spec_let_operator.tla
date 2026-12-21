---- MODULE spec_let_operator ----
\* A specification's operator defined in a LET, its fairness; and a property.
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x < 6 /\ x' = x + 1
Spec == Init /\ [][Next]_x /\ LET Fair(v) == WF_v(Next) IN Fair(x)
Live == <>(x = 6)
====
SPECIFICATION Spec
PROPERTY Live
CHECK_DEADLOCK FALSE
