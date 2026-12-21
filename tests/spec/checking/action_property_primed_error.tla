\* An action property reads a definition in the current state and, primed,
\* in the next: an error, not a violation (Specular MC-5).
---- MODULE action_property_primed_error ----
EXTENDS Integers, TLC
VARIABLE x
D == x < 1
Init == x = 0
Next == x < 2 /\ x' = x + 1
P == [][x = 0 => [n \in 1..3 |-> D][1] /\ (D \/ <<1>>[x + 1] = 1)']_x
====
INIT Init
NEXT Next
PROPERTY P
CHECK_DEADLOCK FALSE
