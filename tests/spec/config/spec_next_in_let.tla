---- MODULE spec_next_in_let ----
\* As TLC, a specification's LET is followed into, its definitions
\* bound: [][N]_x is the next-state relation.
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x' = x + 1
Spec == Init /\ LET N == Next IN [][N]_x
Inv == x < 2
====
SPECIFICATION Spec
INVARIANT Inv
