---- MODULE call_cannot_handle_nested ----
\* Through two calls, the outer one's.
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x' = (x + 1) % 2
Spec == Init /\ [][Next]_x
P2 == [](CASE FALSE -> TRUE)
P3 == P2 \/ <>(x = 1)
L == TRUE => P3
====
SPECIFICATION Spec
PROPERTY L
