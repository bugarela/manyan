---- MODULE invariant_error_with_property ----
\* options: -deadlock
\* An invariant that fails to evaluate on a successor, with a temporal
\* property to check: the error, and the behavior to the successor, as
\* TLC (ttla-001 of model-checker-hardening; a build of 0.30.1 crashed).
EXTENDS Integers
VARIABLE x
Init == x = TRUE
Next == x' = FALSE
Spec == Init /\ [][Next]_x
Inv == (CHOOSE b \in {1, 2} : x) = 1
Prop == <>~x
====
SPECIFICATION Spec
INVARIANT Inv
PROPERTY Prop
