\* An action and an initial predicate the configuration makes FALSE are never taken.
---- MODULE value_of_action ----
EXTENDS Naturals
VARIABLE x
Bad == x = 5
Init == x = 0 \/ Bad
Inc == x < 3 /\ x' = x + 1
Crash == x' = 99
Next == Inc \/ Crash
Inv == x < 5
====
CONSTANTS Crash = FALSE Bad = FALSE
INIT Init
NEXT Next
INVARIANT Inv
CHECK_DEADLOCK FALSE
