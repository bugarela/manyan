---- MODULE call_cannot_handle_case ----
\* A constant's error within a call's expansion is the call's: TLC cannot
\* handle P2, not the CASE.
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x' = (x + 1) % 2
Spec == Init /\ [][Next]_x
P2 == [](CASE FALSE -> TRUE)
L == []<>(x = 1) => P2
====
SPECIFICATION Spec
PROPERTY L
