\* An action constraint reads a definition in the current state and,
\* primed, in the next; its error there is reported, with its call stack,
\* as TLC's (Specular MC-5).
---- MODULE action_constraint_primed_error ----
EXTENDS Integers, TLC
VARIABLE x
D == x < 1
Init == x = 0
Next == x < 2 /\ x' = x + 1
AC == x = 0 => [n \in 1..3 |-> D][1] /\ (D \/ <<1>>[x + 1] = 1)'
====
INIT Init
NEXT Next
ACTION_CONSTRAINT AC
CHECK_DEADLOCK FALSE
