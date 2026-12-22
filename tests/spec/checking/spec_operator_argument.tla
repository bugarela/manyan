---- MODULE spec_operator_argument ----
\* [][Next]_x reaches the specification as an operator's argument, and
\* WF_x(Next) as another's: each is followed to it, as TLC (Specular
\* D-17: no next-state relation, it said).
EXTENDS Integers
VARIABLE x
Init == x = 0
Next == x < 6 /\ x' = x + 1
Q(P) == P /\ TRUE
Both(P, F) == P /\ F
Spec == Init /\ Both(Q([][Next]_x), WF_x(Next))
Live == <>(x = 6)
Inv == x < 3
====
SPECIFICATION Spec
PROPERTY Live
INVARIANT Inv
CHECK_DEADLOCK FALSE
