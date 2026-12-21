---- MODULE spec_next_in_operator ----
\* As TLC, a specification's operator applied to arguments is followed
\* into: R(x)'s [][Next]_x is the next-state relation.
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x' = x + 1
R(v) == [][Next]_v
Spec == Init /\ R(x)
Inv == x < 2
====
SPECIFICATION Spec
INVARIANT Inv
