---- MODULE recursive_temporal_argument ----
\* A RECURSIVE operator's argument is at most an action, as SANY: R([]TRUE)
\* is a level error (#144). R(x'), R(ENABLED (x' = 1)) and R(x = 0) are not.
VARIABLE x
RECURSIVE R(_)
R(a) == a
Init == x = 0
Next == x' = x /\ R(x' = x) /\ R(ENABLED (x' = 1))
Spec == Init /\ [][Next]_x /\ R([]TRUE)
====
INIT Init
NEXT Next
