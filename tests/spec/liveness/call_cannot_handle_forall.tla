---- MODULE call_cannot_handle_forall ----
\* \A's own error within a call is the call's, without \A's reason.
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x' = (x + 1) % 2
Spec == Init /\ [][Next]_x
P2 == \A i \in {1, "a"} : <>(x = i + 1)
L == TRUE => P2
====
SPECIFICATION Spec
PROPERTY L
