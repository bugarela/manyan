---- MODULE spec_let_operator_violated ----
\* A specification's operator defined in a LET, calling another of it through a second LET, an action passed.
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x < 6 /\ x' = x + 1
Spec == Init /\ [][Next]_x /\ LET Fair(v, A) == SF_v(A) IN LET Both(v) == Fair(v, Next) /\ Fair(v, FALSE) IN Both(x)
Live == <>(x = 7)
====
SPECIFICATION Spec
PROPERTY Live
CHECK_DEADLOCK FALSE
