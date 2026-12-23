---- MODULE spec_constant_instance ----
\* (manyan-038) A specification's conjunct through an instance's definition
\* that is a constant FALSE.
EXTENDS Integers
VARIABLE x
Init == x = 0
Next == x < 2 /\ x' = x + 1
Spec == Init /\ [][Next]_x
I == INSTANCE Above
S2 == I!P /\ Spec
====
SPECIFICATION S2
