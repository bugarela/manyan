\* options: -strict
\* [A]_v holds of a step that leaves v as it is, though A fails there: F[2 * x] where x is 2.
---- MODULE strict_stuttering_action ----
EXTENDS Integers
VARIABLE x
F == [n \in 1..3 |-> n]
Init == x = 1
Next == x' = 3 - x
Spec == Init /\ [][Next]_x /\ WF_x(Next)
P == [][F[x + x'] > 2]_x
====
SPECIFICATION Spec
PROPERTY P
CHECK_DEADLOCK FALSE
